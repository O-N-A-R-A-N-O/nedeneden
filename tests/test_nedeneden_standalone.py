"""Self-contained offline pytest suite for standalone NEDENEDEN v0.3.0 OSS distribution."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

from nedeneden_v0_3_0 import __version__, assert_no_floats
from nedeneden_v0_3_0.cli import main as cli_main
from nedeneden_v0_3_0.cli import run_audit_all
from nedeneden_v0_3_0.departures import audit_total_function_hazards, validate_departures_document
from nedeneden_v0_3_0.doc_measure import audit_documents, scan_text_for_stale_metrics
from nedeneden_v0_3_0.metrics_lock import sha256_file, verify_metrics_lock
from nedeneden_v0_3_0.nonvacuity import audit_nonvacuity, detect_vacuous_hypotheses_in_signature
from nedeneden_v0_3_0.sandbox_runner import (
    assert_not_archive_path,
    build_sandbox_command,
    discover_lean_workspace,
    execute_in_sandbox,
    sandbox_preflight,
)
from nedeneden_v0_3_0.semantic_scope import audit_semantic_scope


def _build_synthetic_repo(tmp_path: Path) -> Path:
    root = tmp_path / "sample_lean_repo"
    (root / "ispat" / "Kulliyat").mkdir(parents=True)
    (root / "kayit" / "iddialar").mkdir(parents=True)
    (root / "kayit" / "negatif").mkdir(parents=True)
    (root / "uretilen").mkdir(parents=True)
    (root / "hafiza_ve_analiz").mkdir(parents=True)
    (root / "makale" / "anthropic_v1_3_bundle").mkdir(parents=True)

    (root / "ispat" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (root / "ispat" / "lakefile.toml").write_text(
        'name = "sample"\n[leanOptions]\nautoImplicit = false\n',
        encoding="utf-8",
    )
    (root / "ispat" / "Kulliyat" / "Pierpont.lean").write_text(
        "namespace Kulliyat\n"
        "theorem pierpont_pos (n : Nat) (hn : 3 <= n) : 3 * 2 ^ n + 1 > 0 := by omega\n"
        "theorem p_order (p : Nat) (hp : p > 2) : orderOf (2 : ZMod p) >= 0 := by omega\n"
        "end Kulliyat\n",
        encoding="utf-8",
    )
    (root / "ispat" / "Kulliyat" / "Kristal.lean").write_text(
        "namespace Kulliyat\n"
        "theorem kristal_unit : 1 = 1 := by decide\n"
        "end Kulliyat\n",
        encoding="utf-8",
    )
    (root / "kayit" / "iddialar" / "K-0001.yaml").write_text(
        "kimlik: K-0001\nsinif: A\nifade: p > 2 orderOf bound\n"
        "kanit:\n  dosya: ispat/Kulliyat/Pierpont.lean\n  teorem: Kulliyat.p_order\n",
        encoding="utf-8",
    )
    (root / "kayit" / "negatif" / "N-0001.yaml").write_text("kimlik: N-0001\ndurum: YANLISLANDI\n", encoding="utf-8")

    kapi_payload = {
        "toplam_pozitif": 1,
        "sinif_dagilimi": {"A": 1, "B": 0, "C": 0, "D": 0},
        "toplam_negatif": 1,
        "sorry_sayisi": 0,
        "native_decide_sayisi": 0,
        "ozel_aksiyom_sayisi": 0,
        "izinli_aksiyomlar": ["propext", "Quot.sound"],
        "lean_toplam": 1,
        "evrensel_T": 1,
        "sabit_H": 0,
    }
    kapi_p = root / "uretilen" / "kapi_raporu.json"
    idd_p = root / "uretilen" / "IDDIALAR.md"
    kapi_p.write_text(json.dumps(kapi_payload, indent=2), encoding="utf-8")
    idd_p.write_text("# IDDIALAR\nK-0001\n", encoding="utf-8")

    lock_payload = {
        "schema": "omarwa.kulliyat.metrics_lock.v1",
        "locked_at": "2026-12-28",
        "kapi_raporu_sha256": sha256_file(kapi_p),
        "iddialar_md_sha256": sha256_file(idd_p),
        "toplam_pozitif": 1,
        "A": 1,
        "T": 1,
        "H": 0,
        "B": 0,
        "N": 1,
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "lean_modul": 2,
        "ust_duzey_bildirim": 3,
        "pytest_hesap": 10,
        "sorry": 0,
        "native_decide": 0,
        "historical_immutable_snapshots": {
            "zenodo_v2_0": {"doi": "10.5281/zenodo.24605457"},
            "zenodo_v2_1": {"doi": "10.5281/zenodo.24727309"},
            "zenodo_v2_2": {"doi": "10.5281/zenodo.25095465"},
        },
    }
    (root / "hafiza_ve_analiz" / "METRICS_LOCK_2026-12-08.json").write_text(
        json.dumps(lock_payload, indent=2),
        encoding="utf-8",
    )
    (root / "README.md").write_text(
        "Current release on Lean v4.36.0: 40 modules, 308 theorems, 196 [K], 30 [N].\n",
        encoding="utf-8",
    )
    return root


def test_version_and_zero_float_guard() -> None:
    assert __version__ == "0.3.1"
    assert_no_floats({"count": 40, "pct": "74.74", "items": [1, "ok"]})


def test_zero_float_rejects_nested_float() -> None:
    with pytest.raises(TypeError, match="ZERO_FLOAT_VIOLATION"):
        assert_no_floats({"nested": [{"bad": 74.74}]})


def test_nonvacuity_detects_vacuous_patterns_and_cycles() -> None:
    assert "NAT_LT_ZERO_HYP" in detect_vacuous_hypotheses_in_signature("theorem t (n : Nat) (h : n < 0) : n = 1")
    assert "FALSE_HYP_LITERAL" in detect_vacuous_hypotheses_in_signature("theorem t (h : False) : 2 = 3")
    assert "LITERAL_ONE_EQ_ZERO_HYP" in detect_vacuous_hypotheses_in_signature("theorem t (h : 1 = 0) : True")
    assert "NAT_POSITIVE_SUM_EQ_ZERO" in detect_vacuous_hypotheses_in_signature("theorem t (n : Nat) (h : n + 1 = 0) : False")
    assert "IRREFLEXIVE_SELF_COMPARISON" in detect_vacuous_hypotheses_in_signature("theorem t (n : Nat) (h : n < n) : False")
    assert "TRANSLATION_CONTRADICTION" in detect_vacuous_hypotheses_in_signature("theorem t (x : Int) (h : x + 1 <= x) : True")
    assert "UNSAT_LINEAR_ORDER_CYCLE" in detect_vacuous_hypotheses_in_signature(
        "theorem t (a b c : Int) (h1 : a <= b) (h2 : b <= c) (h3 : c < a) : True"
    )
    assert "ANTISYMMETRY_DISEQUALITY_CONFLICT" in detect_vacuous_hypotheses_in_signature(
        "theorem t (n m : Nat) (h1 : n <= m) (h2 : m <= n) (h3 : n != m) : True"
    )


def test_nonvacuity_passes_clean_repo(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    res = audit_nonvacuity(repo)
    assert res["status"] == "PASS"
    assert_no_floats(res)


def test_departures_schema_validation_accepts_valid_rejects_invalid() -> None:
    valid_doc = {
        "schema": "nedeneden.departures.v0_3_0",
        "entries": [
            {
                "claim_id": "K-0001",
                "lean_theorem": "Kulliyat.p_order",
                "category": "TOTAL_FUNCTION_BOUNDARY",
                "natural_language_guard": "p is an odd prime > 2",
                "lean_guard": "p > 2",
                "verified": True,
            }
        ],
    }
    assert validate_departures_document(valid_doc)["status"] == "PASS"
    assert validate_departures_document({"schema": "bad", "entries": []})["status"] == "FAIL"


def test_departures_rejects_bad_category_and_duplicate() -> None:
    entry = {
        "claim_id": "K-0001",
        "lean_theorem": "Kulliyat.p_order",
        "category": "INVALID_CAT",
        "natural_language_guard": "p > 2",
        "lean_guard": "p > 2",
        "verified": True,
    }
    res = validate_departures_document({"schema": "nedeneden.departures.v0_3_0", "entries": [entry, entry]})
    assert res["status"] == "FAIL"
    assert res["errors_count"] >= 2


def test_departures_hazard_audit_passes_clean_repo(tmp_path: Path) -> None:
    valid_doc = {
        "schema": "nedeneden.departures.v0_3_0",
        "entries": [
            {
                "claim_id": "K-0001",
                "lean_theorem": "Kulliyat.p_order",
                "category": "TOTAL_FUNCTION_BOUNDARY",
                "natural_language_guard": "p is an odd prime > 2",
                "lean_guard": "p > 2",
                "verified": True,
            }
        ],
    }
    repo = _build_synthetic_repo(tmp_path)
    haz = audit_total_function_hazards(repo, departures_data=valid_doc)
    assert haz["status"] == "PASS"
    assert_no_floats(haz)


def test_metrics_lock_passes_and_detects_tamper(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    ok_res = verify_metrics_lock(repo)
    assert ok_res["status"] == "PASS"
    assert ok_res["i_negatif"] == 0

    (repo / "uretilen" / "IDDIALAR.md").write_text("# TAMPERED\n", encoding="utf-8")
    bad_res = verify_metrics_lock(repo)
    assert bad_res["status"] == "FAIL"
    assert any(v["code"] == "IDDIALAR_MD_SHA256_MISMATCH" for v in bad_res["violations"])


def test_metrics_lock_detects_missing_file(tmp_path: Path) -> None:
    res = verify_metrics_lock(tmp_path / "nonexistent")
    assert res["status"] == "FAIL"
    assert any(v["code"] == "METRICS_LOCK_MISSING" for v in res["violations"])


def test_doc_measure_blocks_undated_stale_allows_dated(tmp_path: Path) -> None:
    stale = scan_text_for_stale_metrics("The release contains 174 claims across 33 modules.")
    assert {v["code"] for v in stale} >= {"STALE_V21_174_CLAIMS", "STALE_V21_33_MODULES"}
    dated = scan_text_for_stale_metrics("Historical 2026-12-01 v2.1 snapshot held 174 claims across 33 modules.")
    assert dated == []

    doc = tmp_path / "clean.md"
    doc.write_text("Published v2.3 holds 196 [K] across 40 modules.\n", encoding="utf-8")
    assert audit_documents([doc])["status"] == "PASS"


def test_sandbox_runner_quarantine_and_forbidden_flags(tmp_path: Path) -> None:
    work = tmp_path / "clean_work"
    work.mkdir()
    assert assert_not_archive_path(work) == work.resolve()
    with pytest.raises(PermissionError, match="ARCHIVE_EXECUTION_FORBIDDEN"):
        assert_not_archive_path(tmp_path / "canli_arsiv" / "payload")
    with pytest.raises(PermissionError, match="SANDBOX_BYPASS_FLAG_FORBIDDEN"):
        build_sandbox_command(work, ["lake", "--inadvisably-no-sandbox"])
    with pytest.raises(ValueError, match="INNER_COMMAND_EMPTY"):
        build_sandbox_command(work, [])


def test_sandbox_runner_linux_bwrap_plans_and_preflight(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    linux_ok = build_sandbox_command(repo, ["/usr/bin/true"], platform_name="linux", bwrap_path="/usr/bin/bwrap")
    assert linux_ok["status"] == "READY"
    assert "--unshare-net" in linux_ok["command"]
    assert "/lib" in linux_ok["command"]
    assert "/lib64" in linux_ok["command"]

    linux_missing = build_sandbox_command(repo, ["/usr/bin/true"], platform_name="linux", bwrap_path="")
    assert linux_missing["status"] == "BLOCKED"

    # Fail-closed: when bwrap is missing, preflight MUST return BLOCKED, never PASS.
    pref_missing = sandbox_preflight(repo, platform_name="linux", bwrap_path="")
    assert pref_missing["status"] == "BLOCKED"
    assert_no_floats(pref_missing)

    assert execute_in_sandbox(repo, ["/usr/bin/true"], platform_name="win32")["status"] == "BLOCKED"


def test_generic_lean4_layout_and_unrelated_b_claim_non_inflation(tmp_path: Path) -> None:
    proj = tmp_path / "third_party_lean"
    (proj / "src").mkdir(parents=True)
    (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (proj / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage third where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n",
        encoding="utf-8",
    )
    (proj / "src" / "Algebra.lean").write_text(
        "namespace Algebra\n"
        "theorem cond_ex (P Q : Prop) (h : P) : Q → P := fun _ => h\n"
        "end Algebra\n",
        encoding="utf-8",
    )
    ws = discover_lean_workspace(proj)
    assert ws["auto_implicit_false_locked"] is True
    nv = audit_nonvacuity(proj)
    assert nv["status"] == "PASS"
    assert nv["witness_backing_counts"].get("PAIRED_B_PYTEST_CERTIFICATE", 0) == 0


def test_cli_audit_all_and_subcommands(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    repo = _build_synthetic_repo(tmp_path)
    receipt = run_audit_all(repo)
    assert receipt["gates"]["nonvacuity"]["status"] == "PASS"
    assert receipt["gates"]["departures"]["status"] == "PASS"
    assert receipt["gates"]["metrics_lock"]["status"] == "PASS"
    assert receipt["gates"]["doc_measure"]["status"] == "PASS"
    if sys.platform == "win32":
        assert receipt["status"] == "BLOCKED"
    else:
        assert receipt["status"] in {"PASS", "BLOCKED"}
    assert_no_floats(receipt)

    assert cli_main(["check-metrics-lock", "--project-root", str(repo), "--json"]) == 0
    mlock_out = json.loads(capsys.readouterr().out)
    assert mlock_out["status"] == "PASS"

    rc = cli_main(["audit-all", "--project-root", str(repo), "--json"])
    out = json.loads(capsys.readouterr().out)
    if sys.platform == "win32":
        assert rc == 1
        assert out["status"] == "BLOCKED"
    else:
        assert rc in {0, 1}
    assert_no_floats(out)


def test_semantic_scope_flags_unmarked_and_clears_with_scope_marker(tmp_path: Path) -> None:
    proj = tmp_path / "scope_repo"
    (proj / "ispat" / "Kulliyat").mkdir(parents=True)
    (proj / "kayit" / "iddialar").mkdir(parents=True)
    (proj / "ispat" / "Kulliyat" / "Arith.lean").write_text(
        "theorem bound (p q : Nat) : q * q + 4 <= 4 * (p - 1) * q -> q < 4 * (p - 1) := by omega\n",
        encoding="utf-8",
    )
    claim_p = proj / "kayit" / "iddialar" / "K-0190.yaml"
    claim_p.write_text(
        "kimlik: K-0190\nsinif: A\nifade: 'Cayley grafi Ramanujan.'\nkanit:\n  tur: lean\n  dosya: ispat/Kulliyat/Arith.lean\n",
        encoding="utf-8",
    )
    res_p = audit_semantic_scope(proj)
    assert res_p["status"] == "PENDING"
    assert res_p["findings_count"] == 1
    assert_no_floats(res_p)

    claim_p.write_text(
        "kimlik: K-0190\nsinif: A\nifade: 'Aritmetik esitsizlik. Graf yorumu: taban asal ise Ramanujan.'\n"
        "kanit:\n  tur: lean\n  dosya: ispat/Kulliyat/Arith.lean\n",
        encoding="utf-8",
    )
    res_ok = audit_semantic_scope(proj)
    assert res_ok["status"] == "PASS"
    assert res_ok["findings_count"] == 0
