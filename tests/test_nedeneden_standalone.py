"""Self-contained offline pytest & adversarial Gate-Bench suite for standalone NEDENEDEN v0.3.2."""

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
from nedeneden_v0_3_0.nonvacuity import (
    audit_nonvacuity,
    classify_witness_backing,
    detect_vacuous_hypotheses_in_signature,
)
from nedeneden_v0_3_0.sandbox_runner import (
    assert_not_archive_path,
    build_sandbox_command,
    discover_lean_workspace,
    execute_in_sandbox,
    sandbox_preflight,
)
from nedeneden_v0_3_0.semantic_scope import audit_semantic_scope
from nedeneden_v0_3_0.th_classifier import audit_th_classification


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
        "kimlik: K-0001\nsinif: A\nifade: p > 2 odd prime orderOf bound\n"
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
        "teoremler": [
            {
                "kimlik": "K-0001",
                "teorem": "Kulliyat.p_order",
                "dosya": "ispat/Kulliyat/Pierpont.lean",
                "alt_sinif": "T",
            }
        ],
    }
    kapi_p = root / "uretilen" / "kapi_raporu.json"
    idd_p = root / "uretilen" / "IDDIALAR.md"
    kapi_p.write_text(json.dumps(kapi_payload, indent=2), encoding="utf-8")
    idd_p.write_text("# IDDIALAR\nK-0001\n", encoding="utf-8")

    lock_payload = {
        "schema": "omarwa.kulliyat.metrics_lock.v1",
        "locked_at": "2026-12-30",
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
        "Published Zenodo v2.3 on Lean v4.36.0: 40 modules, 308 theorems, 196 claims, 30 negative.\n",
        encoding="utf-8",
    )
    return root


def test_version_and_zero_float_guard() -> None:
    assert __version__ == "0.3.2"
    assert_no_floats({"count": 40, "pct": "74.74", "items": [1, "ok"]})


def test_zero_float_rejects_nested_float() -> None:
    with pytest.raises(TypeError, match="ZERO_FLOAT_VIOLATION"):
        assert_no_floats({"nested": [{"bad": 74.74}]})


def test_nonvacuity_detects_vacuous_patterns_and_adversarial_variants() -> None:
    for sig in (
        "theorem t (n : Nat) (h : n < 0) : n = 1",
        "theorem t (h : False) : 2 = 3",
        "theorem t (h : 1 = 0) : True",
        "theorem t (n : Nat) (h : n + 1 = 0) : False",
        "theorem t (n : Nat) (h : n < n) : False",
        "theorem t (x : Int) (h : x + 1 <= x) : True",
        "theorem t (a b c : Int) (h1 : a <= b) (h2 : b <= c) (h3 : c < a) : True",
        "theorem t (n m : Nat) (h1 : n <= m) (h2 : m <= n) (h3 : n != m) : True",
        "theorem t (p : Nat) (h1 : p.Prime) (h2 : p < 2) : False",
        "theorem t {p : Nat} [Fact p.Prime] (h : p <= 1) : False",
        "theorem t (h : ¬ Nat.Prime 2) : False",
        "theorem t (x : Fin 0) : False",
        "theorem t (n : Nat) (h : n.succ = 0) : False",
        "theorem t (n : Nat) (h : n - n > 0) : False",
        "theorem t (a b : Nat) (h : a + b + 1 <= a) : False",
        "theorem t (n : Nat) (h : 2 * n + 1 <= n) : False",
    ):
        assert detect_vacuous_hypotheses_in_signature(sig), f"Missed vacuous signature: {sig}"
    assert classify_witness_backing("theorem c (n : Nat) (h : n > 5) : n > 3", "by omega") == "NEEDS_EXTERNAL_WITNESS"


def test_nonvacuity_scans_lemmas_and_passes_clean_repo(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    res = audit_nonvacuity(repo)
    assert res["status"] == "PASS"
    assert_no_floats(res)

    (repo / "ispat" / "Kulliyat" / "BadLemma.lean").write_text(
        "lemma bad_l (n : Nat) (h : n.succ = 0) : False := by omega\n",
        encoding="utf-8",
    )
    bad = audit_nonvacuity(repo)
    assert bad["status"] == "FAIL"
    assert bad["lemmas_scanned"] == 1


def test_departures_catches_unguarded_direct_lean_orderof(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    assert audit_total_function_hazards(repo)["status"] == "PASS"
    (repo / "ispat" / "Kulliyat" / "BadOrder.lean").write_text(
        "theorem bad_ord (m : Nat) : orderOf (2 : ZMod m) >= 0 := by omega\n",
        encoding="utf-8",
    )
    fail = audit_total_function_hazards(repo)
    assert fail["status"] == "FAIL"
    assert any("bad_ord" in h["lean_theorem"] for h in fail["unexplained_hazards"])

    valid_doc = {
        "schema": "nedeneden.departures.v0_3_0",
        "entries": [
            {
                "claim_id": "K-0001",
                "lean_theorem": "BadOrder.bad_ord",
                "category": "TOTAL_FUNCTION_BOUNDARY",
                "natural_language_guard": "Explicitly documents total-function orderOf=0 convention",
                "lean_guard": "total-function ZMod m",
                "verified": True,
            }
        ],
    }
    assert validate_departures_document(valid_doc)["status"] == "PASS"
    assert audit_total_function_hazards(repo, departures_data=valid_doc)["status"] == "PASS"


def test_metrics_lock_passes_detects_tamper_and_real_i_negatif(tmp_path: Path) -> None:
    repo = _build_synthetic_repo(tmp_path)
    ok_res = verify_metrics_lock(repo)
    assert ok_res["status"] == "PASS"
    assert ok_res["i_negatif"] == 0

    (repo / "kayit" / "negatif" / "N-0001.yaml").write_text(
        "kimlik: N-0001\niddia: p > 2 odd prime orderOf bound\nkarar: reddedildi\n",
        encoding="utf-8",
    )
    col_res = verify_metrics_lock(repo)
    assert col_res["status"] == "FAIL"
    assert col_res["i_negatif"] >= 1
    assert any(v["code"] == "I_NEGATIF_NONZERO" for v in col_res["violations"])

    (repo / "uretilen" / "IDDIALAR.md").write_text("# TAMPERED\n", encoding="utf-8")
    bad_res = verify_metrics_lock(repo)
    assert bad_res["status"] == "FAIL"
    assert any(v["code"] == "IDDIALAR_MD_SHA256_MISMATCH" for v in bad_res["violations"])


def test_zero_item_inputs_never_return_pass(tmp_path: Path) -> None:
    empty = tmp_path / "empty_dir"
    empty.mkdir()
    assert audit_documents([])["status"] == "NOT_APPLICABLE"
    assert audit_semantic_scope(empty)["status"] == "NOT_APPLICABLE"
    assert audit_th_classification(empty)["status"] == "NOT_APPLICABLE"
    assert audit_nonvacuity(empty)["status"] == "FAIL"


def test_doc_measure_blocks_undated_stale_allows_dated(tmp_path: Path) -> None:
    stale = scan_text_for_stale_metrics("The release contains 174 claims across 33 modules.")
    assert {v["code"] for v in stale} >= {"STALE_V21_174_CLAIMS", "STALE_V21_33_MODULES"}
    dated = scan_text_for_stale_metrics("Historical 2026-12-01 v2.1 snapshot held 174 claims across 33 modules.")
    assert dated == []

    doc = tmp_path / "clean.md"
    doc.write_text("Published v2.3 holds 196 claims across 40 modules.\n", encoding="utf-8")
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
    assert sandbox_preflight(repo, platform_name="linux", bwrap_path="")["status"] == "BLOCKED"
    assert execute_in_sandbox(repo, ["/usr/bin/true"], platform_name="win32")["status"] == "BLOCKED"


def test_generic_lean4_layout_and_th_classifier_wrapper_detection(tmp_path: Path) -> None:
    proj = tmp_path / "third_party_lean"
    (proj / "src").mkdir(parents=True)
    (proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    (proj / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage third where\n  leanOptions := #[⟨`autoImplicit, false⟩]\n",
        encoding="utf-8",
    )
    clauses = " ∧ ".join(f"{i} + 1 = {i + 1}" for i in range(1, 13))
    (proj / "src" / "Algebra.lean").write_text(
        f"namespace Algebra\ntheorem fake_univ (n : Nat) : {clauses} := by decide\nend Algebra\n",
        encoding="utf-8",
    )
    ws = discover_lean_workspace(proj)
    assert ws["auto_implicit_false_locked"] is True
    assert audit_th_classification(proj)["status"] == "FAIL"


def test_cli_audit_all_and_subcommands(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    repo = _build_synthetic_repo(tmp_path)
    receipt = run_audit_all(repo)
    assert receipt["gates"]["nonvacuity"]["status"] == "PASS"
    assert receipt["gates"]["departures"]["status"] == "PASS"
    assert receipt["gates"]["metrics_lock"]["status"] == "PASS"
    assert receipt["gates"]["doc_measure"]["status"] == "PASS"
    assert receipt["gates"]["semantic_scope"]["status"] == "PASS"
    assert receipt["gates"]["th_classification"]["status"] == "PASS"
    if sys.platform == "win32":
        assert receipt["status"] == "BLOCKED"
    else:
        assert receipt["status"] in {"PASS", "BLOCKED"}
    assert_no_floats(receipt)

    assert cli_main(["check-metrics-lock", "--project-root", str(repo), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "PASS"


def test_semantic_scope_rejects_freetext_and_clears_with_structured_scope(tmp_path: Path) -> None:
    proj = tmp_path / "scope_repo"
    (proj / "ispat" / "Kulliyat").mkdir(parents=True)
    (proj / "kayit" / "iddialar").mkdir(parents=True)
    (proj / "ispat" / "Kulliyat" / "Arith.lean").write_text(
        "theorem bound (p q : Nat) : q * q + 4 <= 4 * (p - 1) * q -> q < 4 * (p - 1) := by omega\n",
        encoding="utf-8",
    )
    claim_p = proj / "kayit" / "iddialar" / "K-0190.yaml"
    claim_p.write_text(
        "kimlik: K-0190\nsinif: A\nifade: 'Aritmetik esitsizlik. Graf yorumu: taban asal ise Ramanujan.'\n"
        "kanit:\n  tur: lean\n  dosya: ispat/Kulliyat/Arith.lean\n  teorem: bound\n",
        encoding="utf-8",
    )
    # Free-text disclaimer MUST NOT silence semantic_scope
    res_p = audit_semantic_scope(proj)
    assert res_p["status"] == "PENDING"
    assert res_p["findings_count"] == 1

    # Structured YAML field + valid theorem clears cleanly
    claim_p.write_text(
        "kimlik: K-0190\nsinif: A\nkapsam_siniri: indirgenmis_aritmetik_esitsizlik\n"
        "ifade: 'Aritmetik esitsizlik. Graf yorumu: taban asal ise Ramanujan.'\n"
        "kanit:\n  tur: lean\n  dosya: ispat/Kulliyat/Arith.lean\n  teorem: bound\n",
        encoding="utf-8",
    )
    res_ok = audit_semantic_scope(proj)
    assert res_ok["status"] == "PASS"
    assert res_ok["findings_count"] == 0
