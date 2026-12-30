"""Natural-language <-> Lean 4 formal-statement departure registry & hazard auditor (arXiv:2610.08144)."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

try:
    import yaml  # type: ignore[import-untyped]
except ImportError:  # pragma: no cover
    yaml = None

ALLOWED_CATEGORIES: frozenset[str] = frozenset(
    {
        "TOTAL_FUNCTION_BOUNDARY",
        "FINITE_DOMAIN_ENCODING",
        "NAT_SUBTRACTION_TRUNCATION",
        "EXPLICIT_SIDE_CONDITION",
    }
)
CLAIM_ID_RE = re.compile(r"^K-\d{4}$")
ORDER_OF_GUARD_RE = re.compile(
    r"(?:p\s*>\s*2|p\s*≥\s*3|gcd|Coprime|asal|tek|birim|mertebe|orderOf|mod\s+\d|7|11|13|30|77|354|407|3·2\^n|3\*2\^n)",
    re.IGNORECASE,
)


def validate_departures_document(data: Any) -> dict[str, Any]:
    """Validate a departures registry dict against departures.schema.json constraints."""
    errors: list[str] = []
    if not isinstance(data, dict):
        return {
            "schema": "nedeneden.departures_validation.v0_3_0",
            "status": "FAIL",
            "entries_count": 0,
            "errors": ["TOP_LEVEL_NOT_OBJECT"],
        }
    if data.get("schema") != "nedeneden.departures.v0_3_0":
        errors.append(f"INVALID_SCHEMA: {data.get('schema')!r}")
    entries = data.get("entries")
    if not isinstance(entries, list):
        errors.append("MISSING_ENTRIES_LIST")
        entries = []

    seen_pairs: set[tuple[str, str]] = set()
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(f"ENTRY_{idx}_NOT_OBJECT")
            continue
        cid = str(entry.get("claim_id") or "")
        thm = str(entry.get("lean_theorem") or "")
        cat = str(entry.get("category") or "")
        nl_guard = str(entry.get("natural_language_guard") or "")
        lean_guard = str(entry.get("lean_guard") or "")
        verified = entry.get("verified")
        if not CLAIM_ID_RE.match(cid):
            errors.append(f"ENTRY_{idx}_INVALID_CLAIM_ID:{cid!r}")
        if len(thm.strip()) < 3:
            errors.append(f"ENTRY_{idx}_MISSING_LEAN_THEOREM")
        if cat not in ALLOWED_CATEGORIES:
            errors.append(f"ENTRY_{idx}_INVALID_CATEGORY:{cat!r}")
        if len(nl_guard.strip()) < 5:
            errors.append(f"ENTRY_{idx}_MISSING_NL_GUARD")
        if len(lean_guard.strip()) < 3:
            errors.append(f"ENTRY_{idx}_MISSING_LEAN_GUARD")
        if not isinstance(verified, bool):
            errors.append(f"ENTRY_{idx}_VERIFIED_NOT_BOOL")
        pair = (cid, thm)
        if pair in seen_pairs:
            errors.append(f"ENTRY_{idx}_DUPLICATE_PAIR:{cid}:{thm}")
        seen_pairs.add(pair)

    return {
        "schema": "nedeneden.departures_validation.v0_3_0",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if not errors else "FAIL",
        "entries_count": len(entries),
        "errors_count": len(errors),
        "errors": errors,
    }


def _parse_simple_yaml(raw: str) -> dict[str, Any]:
    """Minimal stdlib YAML parser for flat/nested key-value records and simple lists."""
    data: dict[str, Any] = {}
    section: str | None = None
    for line in raw.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        stripped = line.strip()
        if indent == 0 and ":" in stripped:
            k, v = stripped.split(":", 1)
            k = k.strip()
            v = v.strip()
            if v == "[]":
                data[k] = []
                section = None
            elif not v:
                data[k] = {}
                section = k
            else:
                data[k] = v.strip("'\"")
                section = None
        elif section is not None and indent > 0:
            if stripped.startswith("- "):
                if not isinstance(data.get(section), list):
                    data[section] = []
                data[section].append(stripped[2:].strip().strip("'\""))
            elif ":" in stripped:
                k, v = stripped.split(":", 1)
                if not isinstance(data.get(section), dict):
                    data[section] = {}
                data[section][k.strip()] = v.strip().strip("'\"")
    return data


def load_departures_file(path: Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8")
    if path.suffix.lower() in {".yaml", ".yml"}:
        loaded = yaml.safe_load(raw) if yaml is not None else _parse_simple_yaml(raw)
    else:
        loaded = json.loads(raw)
    if not isinstance(loaded, dict):
        raise TypeError("Departures file top-level must be an object")
    return loaded


def audit_total_function_hazards(
    kulliyat_root: Path,
    *,
    departures_data: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Audit `orderOf` total-function side-condition fidelity across claim records and `.lean` files."""
    root = Path(kulliyat_root)
    claims_dir = root / "kayit" / "iddialar"
    if not claims_dir.is_dir():
        claims_dir = root / "claims"

    effective_departures = departures_data
    if effective_departures is None and (root / "departures.json").is_file():
        effective_departures = load_departures_file(root / "departures.json")

    registered_claims: set[str] = set()
    registered_theorems: set[str] = set()
    if effective_departures is not None:
        val_res = validate_departures_document(effective_departures)
        if val_res["status"] != "PASS":
            return {
                "schema": "nedeneden.departures_audit.v0_3_1",
                "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
                "status": "FAIL",
                "errors": val_res["errors"],
                "orderof_claims_checked": 0,
                "lean_orderof_declarations_scanned": 0,
                "unexplained_hazards": [],
            }
        registered_claims = {str(e["claim_id"]) for e in effective_departures.get("entries", [])}
        registered_theorems = {str(e["lean_theorem"]) for e in effective_departures.get("entries", [])}

    orderof_claims_checked = 0
    unexplained_hazards: list[dict[str, str]] = []
    documented_guards: list[str] = []

    if claims_dir.is_dir():
        for fp in sorted(claims_dir.glob("*.yaml")):
            raw = fp.read_text(encoding="utf-8", errors="replace")
            rec = yaml.safe_load(raw) if yaml is not None else _parse_simple_yaml(raw)
            if not isinstance(rec, dict) or str(rec.get("sinif", rec.get("class", ""))).strip() != "A":
                continue
            cid = str(rec.get("kimlik") or rec.get("id") or fp.stem)
            ifade = str(rec.get("ifade") or rec.get("statement") or "")
            kanit = rec.get("kanit") or rec.get("proof") or {}
            dosya = str(kanit.get("dosya") or kanit.get("file") or "")
            thm = str(kanit.get("teorem") or kanit.get("theorem") or "")
            lean_file = root / dosya if dosya else None
            uses_orderof = False
            if lean_file is not None and lean_file.is_file():
                short_thm = thm.split(".")[-1]
                lean_txt = lean_file.read_text(encoding="utf-8", errors="replace")
                m = re.search(rf"theorem\s+{re.escape(short_thm)}\b[\s\S]{{0,600}}?:=", lean_txt)
                if m and "orderOf" in m.group(0):
                    uses_orderof = True
            if not uses_orderof:
                continue
            orderof_claims_checked += 1
            if cid in registered_claims or thm in registered_theorems or ORDER_OF_GUARD_RE.search(ifade):
                documented_guards.append(cid)
            else:
                unexplained_hazards.append(
                    {
                        "claim_id": cid,
                        "lean_theorem": thm,
                        "reason": "MISSING_ORDEROF_SIDE_CONDITION_IN_NL_OR_DEPARTURES",
                    }
                )

    # Also scan `.lean` files directly so generic Lean 4 repositories without YAML claims are audited.
    skip_dirs = {".git", ".lake", "build", "__pycache__", ".venv", "node_modules"}
    lean_orderof_scanned = 0
    if root.is_dir():
        for lean_p in sorted(root.rglob("*.lean")):
            if lean_p.name == "lakefile.lean" or any(part in skip_dirs for part in lean_p.parts):
                continue
            txt = lean_p.read_text(encoding="utf-8", errors="replace")
            for m in re.finditer(r"theorem\s+([^\s(:{]+)[\s\S]{0,600}?:=", txt):
                sig = m.group(0)
                if "orderOf" not in sig:
                    continue
                lean_orderof_scanned += 1
                if not claims_dir.is_dir():
                    short_name = m.group(1).strip()
                    if short_name not in registered_theorems and not ORDER_OF_GUARD_RE.search(sig):
                        unexplained_hazards.append(
                            {
                                "claim_id": "DIRECT_LEAN_SCAN",
                                "lean_theorem": f"{lean_p.stem}.{short_name}",
                                "reason": "MISSING_ORDEROF_SIDE_CONDITION_IN_SIGNATURE_OR_DEPARTURES",
                            }
                        )

    return {
        "schema": "nedeneden.departures_audit.v0_3_1",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if not unexplained_hazards else "FAIL",
        "orderof_claims_checked": orderof_claims_checked,
        "lean_orderof_declarations_scanned": lean_orderof_scanned,
        "documented_guards_count": len(documented_guards),
        "unexplained_hazards_count": len(unexplained_hazards),
        "unexplained_hazards": unexplained_hazards,
    }
