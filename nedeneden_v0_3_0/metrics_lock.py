"""METRICS_LOCK SHA-256 & negative-ledger (`I_negatif = 0`) verifier for NEDENEDEN v0.3.0."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

REQUIRED_HISTORICAL_SNAPSHOTS: tuple[str, ...] = ("zenodo_v2_0", "zenodo_v2_1", "zenodo_v2_2")
ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_metrics_lock(
    kulliyat_root: Path,
    *,
    metrics_lock_path: Path | None = None,
    allow_missing: bool = False,
) -> dict[str, Any]:
    """Verify METRICS_LOCK against live report/claim hashes and negative-ledger invariance."""
    root = Path(kulliyat_root)
    lock_p = metrics_lock_path
    if lock_p is None:
        for cand in (
            root / "hafiza_ve_analiz" / "METRICS_LOCK_2026-12-08.json",
            root / "metrics_lock.json",
        ):
            if cand.is_file():
                lock_p = cand
                break
        if lock_p is None:
            lock_p = root / "hafiza_ve_analiz" / "METRICS_LOCK_2026-12-08.json"
    kapi_p = root / "uretilen" / "kapi_raporu.json"
    idd_p = root / "uretilen" / "IDDIALAR.md"
    neg_dir = root / "kayit" / "negatif"
    pos_dir = root / "kayit" / "iddialar"

    violations: list[dict[str, str]] = []
    if not lock_p.is_file():
        return {
            "schema": "nedeneden.metrics_lock.v0_3_1",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "NOT_APPLICABLE" if allow_missing else "FAIL",
            "violations_count": 0 if allow_missing else 1,
            "violations": [] if allow_missing else [{"code": "METRICS_LOCK_MISSING", "detail": str(lock_p)}],
        }

    lock = json.loads(lock_p.read_text(encoding="utf-8"))
    kapi_sha = sha256_file(kapi_p) if kapi_p.is_file() else ""
    idd_sha = sha256_file(idd_p) if idd_p.is_file() else ""
    if not kapi_sha or kapi_sha != lock.get("kapi_raporu_sha256"):
        violations.append({"code": "KAPI_RAPORU_SHA256_MISMATCH", "detail": f"actual={kapi_sha}"})
    if not idd_sha or idd_sha != lock.get("iddialar_md_sha256"):
        violations.append({"code": "IDDIALAR_MD_SHA256_MISMATCH", "detail": f"actual={idd_sha}"})

    kapi: dict[str, Any] = json.loads(kapi_p.read_text(encoding="utf-8")) if kapi_p.is_file() else {}
    if kapi:
        sinif = kapi.get("sinif_dagilimi") or {}
        checks = [
            ("toplam_pozitif", kapi.get("toplam_pozitif"), lock.get("toplam_pozitif")),
            ("A", sinif.get("A", kapi.get("lean_toplam")), lock.get("A")),
            ("T", kapi.get("evrensel_T"), lock.get("T")),
            ("H", kapi.get("sabit_H"), lock.get("H")),
            ("B", sinif.get("B"), lock.get("B")),
            ("N", kapi.get("toplam_negatif"), lock.get("N")),
            ("sorry", kapi.get("sorry_sayisi"), 0),
            ("native_decide", kapi.get("native_decide_sayisi"), 0),
            ("ozel_aksiyom", kapi.get("ozel_aksiyom_sayisi"), 0),
        ]
        for label, actual, expected in checks:
            if actual != expected:
                violations.append(
                    {"code": f"METRIC_DRIFT_{label.upper()}", "detail": f"actual={actual!r}, expected={expected!r}"}
                )
        axioms = set(kapi.get("izinli_aksiyomlar") or [])
        if not axioms.issubset(ALLOWED_STANDARD_AXIOMS):
            violations.append({"code": "DISALLOWED_AXIOMS", "detail": str(sorted(axioms - ALLOWED_STANDARD_AXIOMS))})

    # Verify negative-ledger monotonicity / zero-overlap invariant (I_negatif = 0)
    pos_files = sorted(pos_dir.glob("K-*.yaml")) if pos_dir.is_dir() else []
    neg_files = sorted(neg_dir.glob("N-*.yaml")) if neg_dir.is_dir() else []
    pos_stems = {p.stem for p in pos_files}
    neg_stems = {p.stem for p in neg_files}
    i_negatif = len(pos_stems & neg_stems)
    if i_negatif != 0:
        violations.append({"code": "I_NEGATIF_NONZERO", "detail": f"overlap={sorted(pos_stems & neg_stems)}"})
    if neg_files and int(lock.get("N", -1)) != len(neg_files):
        violations.append({"code": "NEGATIVE_LEDGER_COUNT_MISMATCH", "detail": f"disk={len(neg_files)}, lock={lock.get('N')}"})
    if pos_files and int(lock.get("toplam_pozitif", -1)) != len(pos_files):
        violations.append({"code": "POSITIVE_LEDGER_COUNT_MISMATCH", "detail": f"disk={len(pos_files)}, lock={lock.get('toplam_pozitif')}"})

    # Verify historical snapshots remain intact
    hist = lock.get("historical_immutable_snapshots") or {}
    for snap_key in REQUIRED_HISTORICAL_SNAPSHOTS:
        if snap_key not in hist or not isinstance(hist[snap_key], dict) or not hist[snap_key].get("doi"):
            violations.append({"code": f"HISTORICAL_SNAPSHOT_MISSING_{snap_key.upper()}", "detail": snap_key})

    return {
        "schema": "nedeneden.metrics_lock.v0_3_0",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if not violations else "FAIL",
        "locked_at": str(lock.get("locked_at") or ""),
        "lean_toolchain": str(lock.get("lean_toolchain") or ""),
        "toplam_pozitif": int(lock.get("toplam_pozitif", 0)),
        "claim_a": int(lock.get("A", 0)),
        "claim_t": int(lock.get("T", 0)),
        "claim_h": int(lock.get("H", 0)),
        "claim_b": int(lock.get("B", 0)),
        "claim_n": int(lock.get("N", 0)),
        "lean_modul": int(lock.get("lean_modul", 0)),
        "ust_duzey_bildirim": int(lock.get("ust_duzey_bildirim", 0)),
        "pytest_hesap": int(lock.get("pytest_hesap", 0)),
        "i_negatif": i_negatif,
        "kapi_raporu_sha256": kapi_sha,
        "iddialar_md_sha256": idd_sha,
        "historical_snapshots_verified": sorted(k for k in REQUIRED_HISTORICAL_SNAPSHOTS if k in hist),
        "violations_count": len(violations),
        "violations": violations,
    }
