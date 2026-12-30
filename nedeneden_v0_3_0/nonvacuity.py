"""Hypothesis non-vacuity & concrete witness coverage auditor for Lean 4 repositories."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

try:
    import yaml  # type: ignore[import-untyped]
except ImportError:  # pragma: no cover
    yaml = None

LEAN_DECL_HEAD_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(theorem|lemma)\s+([^\s(:{]+)",
    re.MULTILINE,
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)", re.MULTILINE)

VACUOUS_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("NAT_LT_ZERO_HYP", re.compile(r"\([^)]*:\s*[A-Za-z0-9_']+\s*<\s*0\s*\)")),
    ("FALSE_HYP_LITERAL", re.compile(r"\([^)]*:\s*False\s*\)")),
    ("LITERAL_ONE_EQ_ZERO_HYP", re.compile(r"\([^)]*:\s*1\s*=\s*0\s*\)")),
    ("LITERAL_ZERO_EQ_ONE_HYP", re.compile(r"\([^)]*:\s*0\s*=\s*1\s*\)")),
)
RANGE_BOUNDS_RE = re.compile(
    r"\(\s*[A-Za-z0-9_']+\s*:\s*([A-Za-z0-9_']+)\s*([<≤])\s*(\d+)\s*\)"
)
LOWER_BOUNDS_RE = re.compile(
    r"\(\s*[A-Za-z0-9_']+\s*:\s*(\d+)\s*([<≤])\s*([A-Za-z0-9_']+)\s*\)"
)
ALT_LOWER_BOUNDS_RE = re.compile(
    r"\(\s*[A-Za-z0-9_']+\s*:\s*([A-Za-z0-9_']+)\s*([>≥])\s*(\d+)\s*\)"
)

P3_MODULE_NAMES: frozenset[str] = frozenset(
    {
        "Dizi",
        "Periyot",
        "Pierpont",
        "Kuadratik",
        "GenelTabanPeriyot",
        "WieferichKaldirma",
        "BilesikMertebeVeOzdeslikler",
        "MersenneFermatEvrensel",
    }
)
P6_MODULE_NAMES: frozenset[str] = frozenset(
    {
        "Holon",
        "Duzeltme",
        "Kapi",
        "Kristal",
        "KapiGrubu",
        "E8",
        "WeylAtlasVeLie",
        "Adres",
        "Antipod",
    }
)


def _strip_lean_comments(source: str) -> str:
    """Remove Lean line (`--`) and block (`/- ... -/`) comments while preserving line structure."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    while i < n:
        if depth == 0 and source[i : i + 2] == "--":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if source[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and source[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(source[i])
        elif source[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _extract_theorem_blocks(source: str) -> list[dict[str, str]]:
    clean = _strip_lean_comments(source)
    ns_match = NAMESPACE_RE.search(clean)
    namespace = ns_match.group(1) if ns_match else "Kulliyat"
    matches = list(LEAN_DECL_HEAD_RE.finditer(clean))
    blocks: list[dict[str, str]] = []
    for idx, match in enumerate(matches):
        start = match.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        chunk = clean[start:end]
        sig, _, proof = chunk.partition(":=")
        short_name = match.group(2).strip()
        full_name = short_name if short_name.startswith(f"{namespace}.") else f"{namespace}.{short_name}"
        blocks.append(
            {
                "kind": match.group(1),
                "short_name": short_name,
                "full_name": full_name,
                "signature": sig.strip(),
                "proof": proof.strip(),
            }
        )
    return blocks


def detect_vacuous_hypotheses_in_signature(signature: str) -> list[str]:
    """Detect syntactically vacuous or contradictory numeric/logical hypotheses in a Lean signature."""
    findings: list[str] = []
    for code, pat in VACUOUS_PATTERNS:
        if pat.search(signature):
            findings.append(code)

    upper: dict[str, tuple[int, bool]] = {}
    for var, op, num_s in RANGE_BOUNDS_RE.findall(signature):
        val = int(num_s)
        strict = op == "<"
        if var not in upper or val < upper[var][0]:
            upper[var] = (val, strict)

    lower: dict[str, tuple[int, bool]] = {}
    for num_s, op, var in LOWER_BOUNDS_RE.findall(signature):
        val = int(num_s)
        strict = op == "<"
        if var not in lower or val > lower[var][0]:
            lower[var] = (val, strict)
    for var, op, num_s in ALT_LOWER_BOUNDS_RE.findall(signature):
        val = int(num_s)
        strict = op == ">"
        if var not in lower or val > lower[var][0]:
            lower[var] = (val, strict)

    for var in sorted(set(upper) & set(lower)):
        u_val, u_strict = upper[var]
        l_val, l_strict = lower[var]
        max_allowed = u_val - 1 if u_strict else u_val
        min_allowed = l_val + 1 if l_strict else l_val
        if min_allowed > max_allowed:
            findings.append(f"EMPTY_NUMERIC_INTERVAL:{var}:[{min_allowed},{max_allowed}]")

    return findings


def classify_witness_backing(signature: str, proof: str, *, has_paired_pytest: bool = False) -> str:
    """Classify concrete witness / non-vacuity backing of a Lean declaration."""
    if re.search(r"_parameters\b|_witness\b|NonVacuity|tanik", signature + " " + proof, re.IGNORECASE):
        return "EXPLICIT_WITNESS_CLAUSE"
    if re.search(r"\b(?:decide|norm_num|rfl)\b", proof) and "∀" not in signature and "→" not in signature:
        return "GROUND_DECIDE_OR_NORM_NUM"
    if has_paired_pytest:
        return "PAIRED_B_PYTEST_CERTIFICATE"
    if "→" not in signature and not re.search(r"\([^)]*:\s*[^)]*(?:=|≤|≥|<|>|∣|Prime|Coprime)", signature):
        return "UNIVERSAL_UNCONDITIONAL"
    if re.search(r"\b(?:decide|norm_num|omega|use\s+|exact\s+⟨)\b", proof):
        return "CONSTRUCTIVE_WITNESS_OR_ARITHMETIC"
    return "NEEDS_EXTERNAL_WITNESS"


def _load_yaml_claims(claims_dir: Path) -> dict[str, dict[str, Any]]:
    records: dict[str, dict[str, Any]] = {}
    if not claims_dir.is_dir():
        return records
    for fp in sorted(claims_dir.glob("K-*.yaml")):
        raw = fp.read_text(encoding="utf-8", errors="replace")
        if yaml is not None:
            parsed = yaml.safe_load(raw)
            if isinstance(parsed, dict):
                records[str(parsed.get("kimlik") or fp.stem)] = parsed
                continue
        records[fp.stem] = {"kimlik": fp.stem, "raw": raw}
    return records


def audit_nonvacuity(kulliyat_root: Path) -> dict[str, Any]:
    """Audit Lean 4 modules under `kulliyat_root/ispat` for hypothesis non-vacuity & P3/P6 witnesses."""
    root = Path(kulliyat_root)
    lean_dir = root / "ispat" / "Kulliyat"
    scan_dir = lean_dir if lean_dir.is_dir() else (root / "ispat")
    modules = sorted(scan_dir.glob("*.lean")) if scan_dir.is_dir() else []

    claims = _load_yaml_claims(root / "kayit" / "iddialar")
    pytest_backed_modules: set[str] = set()
    for rec in claims.values():
        if str(rec.get("sinif", "")).strip() == "B":
            kanit = rec.get("kanit") or {}
            dosya = str(kanit.get("dosya") or "")
            if dosya:
                pytest_backed_modules.add(Path(dosya).stem)

    vacuous_violations: list[dict[str, Any]] = []
    backing_counts: dict[str, int] = {}
    p3_theorems = 0
    p3_witnessed = 0
    p6_theorems = 0
    p6_witnessed = 0
    total_theorems = 0

    for fp in modules:
        mod_stem = fp.stem
        blocks = _extract_theorem_blocks(fp.read_text(encoding="utf-8", errors="replace"))
        for blk in blocks:
            if blk["kind"] != "theorem":
                continue
            total_theorems += 1
            vac = detect_vacuous_hypotheses_in_signature(blk["signature"])
            if vac:
                vacuous_violations.append(
                    {
                        "module": mod_stem,
                        "theorem": blk["full_name"],
                        "reasons": vac,
                    }
                )
            backing = classify_witness_backing(
                blk["signature"],
                blk["proof"],
                has_paired_pytest=bool(pytest_backed_modules),
            )
            backing_counts[backing] = backing_counts.get(backing, 0) + 1
            if mod_stem in P3_MODULE_NAMES:
                p3_theorems += 1
                if backing != "NEEDS_EXTERNAL_WITNESS":
                    p3_witnessed += 1
            if mod_stem in P6_MODULE_NAMES:
                p6_theorems += 1
                if backing != "NEEDS_EXTERNAL_WITNESS":
                    p6_witnessed += 1

    ok = len(modules) > 0 and total_theorems > 0 and not vacuous_violations
    return {
        "schema": "nedeneden.nonvacuity.v0_3_0",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if ok else "FAIL",
        "modules_scanned": len(modules),
        "theorems_scanned": total_theorems,
        "vacuous_violations_count": len(vacuous_violations),
        "vacuous_violations": vacuous_violations,
        "witness_backing_counts": backing_counts,
        "p3_witness_coverage": {
            "modules_present": sorted(m.stem for m in modules if m.stem in P3_MODULE_NAMES),
            "theorems_total": p3_theorems,
            "theorems_witnessed": p3_witnessed,
        },
        "p6_witness_coverage": {
            "modules_present": sorted(m.stem for m in modules if m.stem in P6_MODULE_NAMES),
            "theorems_total": p6_theorems,
            "theorems_witnessed": p6_witnessed,
        },
    }
