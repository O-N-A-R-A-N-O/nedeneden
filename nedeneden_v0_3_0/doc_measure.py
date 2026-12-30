"""Undated stale metric blocker (`doc_measure`) for NEDENEDEN v0.3.2."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from nedeneden_v0_3_0 import assert_no_floats

HISTORICAL_LINE_RE = re.compile(
    r"(\b\d{4}-\d{2}-\d{2}\b|\b\d{1,2}\s+(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec|oca|sub|mar|nis|may|haz|tem|agu|eyl|eki|kas|ara)\w*\s+20\d{2}|"
    r"(?:jan|feb|mar|apr|may|jun|jul|aug|sep|oct|nov|dec)\w*\.?\s*~?\s*20\d{2}|"
    r"historical|tarihsel|supersed\w*|baseline|built\s+on|v2\.1|v2\.0|10\.5281/zenodo\.24727309|10\.5281/zenodo\.24605457|"
    r"e\.g\.,\s*\\claim\{K-0026\}|papers?\s*\\texttt\{M1\}--\\texttt\{M3\})",
    re.IGNORECASE,
)

STALE_METRIC_RULES: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("STALE_V21_174_CLAIMS", re.compile(r"(?:\b174\s*(?:\[K\]|claims?|positive)|(?:claims?|positive)\D{0,15}\b174\b)", re.IGNORECASE)),
    ("STALE_V21_33_MODULES", re.compile(r"(?:\b33\s*(?:Lean(?:\s*4)?\s*)?(?:modules?|modül\w*))", re.IGNORECASE)),
    ("STALE_V21_239_DECLS", re.compile(r"\b239\s*(?:top-level\s*)?(?:decls?|declarations?|theorems?|teorem\w*|bildirim\w*)\b", re.IGNORECASE)),
    ("STALE_V21_168_CORE", re.compile(r"\b168\s*(?:\\?badgeA|\[A\])", re.IGNORECASE)),
    ("STALE_V21_80_95_PCT", re.compile(r"80[.,]95\s*%")),
    ("STALE_V21_3753_PYTEST", re.compile(r"\b3[,.]?753\b")),
    ("STALE_V21_25_NEGATIVE", re.compile(r"(?:\b25\s*(?:\\?badgeN|\[N\]|negative\s*(?:records?|entries?|claims?)))", re.IGNORECASE)),
)


def scan_text_for_stale_metrics(text: str, *, location_label: str = "<memory>") -> list[dict[str, Any]]:
    """Return list of undated stale v2.1 metric violations found in text."""
    violations: list[dict[str, Any]] = []
    for ln_no, line in enumerate(text.splitlines(), 1):
        if HISTORICAL_LINE_RE.search(line):
            continue
        for code, pat in STALE_METRIC_RULES:
            match = pat.search(line)
            if match:
                violations.append(
                    {
                        "code": code,
                        "location": f"{location_label}:{ln_no}",
                        "match": match.group(0),
                        "snippet": line.strip()[:120],
                    }
                )
    return violations


def audit_documents(paths: list[Path], *, require_docs: bool = False) -> dict[str, Any]:
    """Scan documentation files and fail closed on any undated stale metric; never return PASS on 0 docs."""
    scanned: list[str] = []
    all_violations: list[dict[str, Any]] = []
    missing: list[str] = []
    for p in paths:
        if not p.is_file():
            missing.append(str(p))
            continue
        scanned.append(p.name)
        all_violations.extend(
            scan_text_for_stale_metrics(
                p.read_text(encoding="utf-8", errors="replace"),
                location_label=p.name,
            )
        )
    if missing or all_violations:
        status = "FAIL"
    elif len(scanned) == 0:
        status = "FAIL" if require_docs else "NOT_APPLICABLE"
    else:
        status = "PASS"

    result: dict[str, Any] = {
        "schema": "nedeneden.doc_measure.v0_3_2",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "documents_scanned_count": len(scanned),
        "documents_scanned": scanned,
        "missing_files": missing,
        "violations_count": len(all_violations),
        "violations": all_violations,
    }
    assert_no_floats(result)
    return result


def default_kulliyat_external_docs(kulliyat_root: Path) -> list[Path]:
    """Return canonical external markdown & manuscript files under any Lean 4 project checkout."""
    root = Path(kulliyat_root)
    targets: list[Path] = []
    bundle_dir = root / "makale" / "anthropic_v1_3_bundle"
    if bundle_dir.is_dir():
        targets.extend(sorted(bundle_dir.glob("*.md")))
    for fname in ("p1_en_manuscript.tex", "m2_en_manuscript.tex", "m3_en_manuscript.tex", "c0_en_manuscript.tex"):
        p = root / "makale" / fname
        if p.is_file():
            targets.append(p)
    docs_dir = root / "docs"
    if docs_dir.is_dir():
        targets.extend(sorted(docs_dir.glob("*.md")))
    readme = root / "README.md"
    if readme.is_file():
        targets.append(readme)
    if not targets and root.is_dir():
        targets.extend(sorted(root.glob("*.md"))[:20])
    return targets
