"""Natural-language <-> Lean 4 formal-statement departure registry & hazard auditor (NEDENEDEN v0.3.2)."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from nedeneden_v0_3_0 import assert_no_floats
from nedeneden_v0_3_0.semantic_scope import _strip_lean_comments, parse_claim_yaml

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

# Non-tautological Lean formal side-condition guard patterns for variable-modulus `orderOf (... : ZMod M)`.
LEAN_ORDEROF_GUARD_RE = re.compile(
    r"(?:\bCoprime\b|\bgcd\b|\bIsUnit\b|\bNeZero\b|(?:\bNat\.)?Prime\b|\.Prime\b|"
    r">\s*[123]\b|(?:≥|>=)\s*[235]\b|\b[235]\s*(?:≤|<=)|\b[123]\s*<|(?:≠|!=)\s*[02]\b|"
    r"orderOf\s+(?:\([^)]+\)|[^\s:=]+)\s*=\s*(?:2\s*\*|6\s*\*|[1-9]\d*))",
)
# Non-tautological natural-language side-condition disclosure patterns (never matching bare `orderOf` or section digits).
NL_ORDEROF_GUARD_RE = re.compile(
    r"(?:\bgcd\b|\bcoprime\b|aralarında\s+asal|\btersinir\b|\bunit\b|birim\s+(?:grub|koşul)|"
    r"tek\s+asal|odd\s+prime|p\s*>\s*[123]\b|p\s*(?:≥|>=)\s*[235]\b|tam-fonksiyon|total-function|"
    r"3\^\(n\+1\)|3\s*\^\s*\(n\s*\+\s*1\))",
    re.IGNORECASE,
)
CONCRETE_ZMOD_ARG_RE = re.compile(
    r"^\(?\s*(?:\d+(?:\s*\*\s*\d+)?|3\s*\^\s*\([^)]+\)|T\s+\d+\s+2)\s*\)?$"
)
NAT_TYPE_DECL_RE = re.compile(r":\s*(?:Nat|ℕ)\b")
NAT_ARITH_GUARD_RE = re.compile(r"(?:≤|<=|<|≥|>=|>|\bdvd\b|∣|\bgcd\b|(?:\bNat\.)?Prime\b|\.Prime\b|\bNeZero\b|≠\s*0)")


def _lean_orderof_needs_zmod_guard(signature: str) -> bool:
    """Return True iff `signature` invokes `orderOf` over a non-concrete, non-unit `ZMod` modulus."""
    clean = " ".join(_strip_lean_comments(signature).split())
    if "orderOf" not in clean:
        return False
    if re.search(r"\(ZMod\b[^)]*\)ˣ|\bUnits\s*\(\s*ZMod\b", clean):
        return False
    zmods = re.findall(r"\bZMod\s+(\([^)]+\)|[A-Za-z0-9_']+)", clean)
    if not zmods:
        # e.g., `orderOf coxeter = 30` on concrete matrix/group element
        return False
    return not all(CONCRETE_ZMOD_ARG_RE.match(z) for z in zmods)


def _lean_orderof_is_guarded(signature: str) -> bool:
    """Return True iff a Lean signature's `orderOf` usage is concrete/group-based or carries formal guards."""
    if not _lean_orderof_needs_zmod_guard(signature):
        return True
    clean = " ".join(_strip_lean_comments(signature).split())
    if re.search(r"1\s*(?:≤|<=)\s*R\b", clean) and re.search(r"ZMod\s*\(\s*H\s+R\s*\)", clean):
        return True
    return bool(LEAN_ORDEROF_GUARD_RE.search(clean))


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


def _theorem_is_registered(short_name: str, mod_stem: str, registered_theorems: set[str]) -> bool:
    candidates = {short_name, f"{mod_stem}.{short_name}", f"Kulliyat.{short_name}"}
    if candidates & registered_theorems:
        return True
    return any(rt.split(".")[-1] == short_name for rt in registered_theorems)


def audit_total_function_hazards(
    kulliyat_root: Path,
    *,
    departures_data: dict[str, Any] | None = None,
    strict_nat_arithmetic: bool = False,
) -> dict[str, Any]:
    """Audit `orderOf` total-function side-condition fidelity & Nat truncation across claims and `.lean` files."""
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
            res_invalid: dict[str, Any] = {
                "schema": "nedeneden.departures_audit.v0_3_2",
                "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
                "status": "FAIL",
                "errors": val_res["errors"],
                "lean_declarations_scanned": 0,
                "orderof_claims_checked": 0,
                "lean_orderof_declarations_scanned": 0,
                "documented_guards_count": 0,
                "unexplained_hazards_count": 0,
                "unexplained_hazards": [],
                "nat_truncation_warnings_count": 0,
                "nat_truncation_warnings": [],
            }
            assert_no_floats(res_invalid)
            return res_invalid
        registered_claims = {str(e["claim_id"]) for e in effective_departures.get("entries", [])}
        registered_theorems = {str(e["lean_theorem"]) for e in effective_departures.get("entries", [])}

    orderof_claims_checked = 0
    unexplained_hazards: list[dict[str, str]] = []
    documented_guards: list[str] = []
    flagged_lean_short_names: set[str] = set()

    if claims_dir.is_dir():
        for fp in sorted(claims_dir.glob("*.yaml")):
            raw = fp.read_text(encoding="utf-8", errors="replace")
            rec = yaml.safe_load(raw) if yaml is not None else parse_claim_yaml(raw)
            if not isinstance(rec, dict) or str(rec.get("sinif", rec.get("class", ""))).strip() != "A":
                continue
            cid = str(rec.get("kimlik") or rec.get("id") or fp.stem)
            ifade = str(rec.get("ifade") or rec.get("statement") or "")
            kanit = rec.get("kanit") or rec.get("proof") or {}
            if not isinstance(kanit, dict):
                continue
            dosya = str(kanit.get("dosya") or kanit.get("file") or "")
            thm = str(kanit.get("teorem") or kanit.get("theorem") or "")
            lean_file = root / dosya if dosya else None
            lean_sig = ""
            if lean_file is not None and lean_file.is_file() and thm:
                short_thm = thm.split(".")[-1]
                lean_txt = _strip_lean_comments(lean_file.read_text(encoding="utf-8", errors="replace"))
                m = re.search(rf"(?:theorem|lemma)\s+{re.escape(short_thm)}\b[\s\S]{{0,800}}?:=", lean_txt)
                if m and "orderOf" in m.group(0):
                    lean_sig = m.group(0)
            if not lean_sig:
                continue
            orderof_claims_checked += 1
            if not _lean_orderof_needs_zmod_guard(lean_sig):
                documented_guards.append(cid)
                continue
            in_departures = cid in registered_claims or _theorem_is_registered(
                thm.split(".")[-1], lean_file.stem if lean_file else "", registered_theorems
            )
            lean_guarded = _lean_orderof_is_guarded(lean_sig)
            nl_guarded = bool(NL_ORDEROF_GUARD_RE.search(ifade))
            if in_departures or (lean_guarded and nl_guarded):
                documented_guards.append(cid)
            else:
                flagged_lean_short_names.add(thm.split(".")[-1])
                reason = (
                    "MISSING_ORDEROF_SIDE_CONDITION_IN_LEAN_SIGNATURE"
                    if not lean_guarded
                    else "MISSING_ORDEROF_SIDE_CONDITION_IN_NL_OR_DEPARTURES"
                )
                unexplained_hazards.append(
                    {
                        "claim_id": cid,
                        "lean_theorem": thm,
                        "reason": reason,
                    }
                )

    # Always scan `.lean` files directly (even when `claims_dir` exists!) for unguarded `orderOf` and Nat truncation.
    skip_dirs = {".git", ".lake", "build", "__pycache__", ".venv", "node_modules"}
    lean_declarations_scanned = 0
    lean_orderof_scanned = 0
    nat_truncation_warnings: list[dict[str, str]] = []

    if root.is_dir():
        for lean_p in sorted(root.rglob("*.lean")):
            if lean_p.name == "lakefile.lean" or any(part in skip_dirs for part in lean_p.parts):
                continue
            txt = _strip_lean_comments(lean_p.read_text(encoding="utf-8", errors="replace"))
            for m in re.finditer(r"(?:theorem|lemma)\s+([^\s(:{]+)[\s\S]{0,800}?:=", txt):
                lean_declarations_scanned += 1
                short_name = m.group(1).strip()
                sig = m.group(0)
                if "orderOf" in sig:
                    lean_orderof_scanned += 1
                    if (
                        short_name not in flagged_lean_short_names
                        and not _theorem_is_registered(short_name, lean_p.stem, registered_theorems)
                        and not _lean_orderof_is_guarded(sig)
                    ):
                        unexplained_hazards.append(
                            {
                                "claim_id": "DIRECT_LEAN_SCAN",
                                "lean_theorem": f"{lean_p.stem}.{short_name}",
                                "reason": "MISSING_ORDEROF_SIDE_CONDITION_IN_SIGNATURE_OR_DEPARTURES",
                            }
                        )
                # Static Nat truncated subtraction / division warning
                if (
                    NAT_TYPE_DECL_RE.search(sig)
                    and (" - " in sig or " / " in sig)
                    and not NAT_ARITH_GUARD_RE.search(sig)
                    and not _theorem_is_registered(short_name, lean_p.stem, registered_theorems)
                ):
                    nat_truncation_warnings.append(
                        {
                            "lean_theorem": f"{lean_p.stem}.{short_name}",
                            "reason": "UNGUARDED_NAT_SUBTRACTION_OR_DIVISION",
                        }
                    )

    if lean_declarations_scanned == 0 and orderof_claims_checked == 0:
        status = "NOT_APPLICABLE"
    elif unexplained_hazards or (strict_nat_arithmetic and nat_truncation_warnings):
        status = "FAIL"
    else:
        status = "PASS"

    result: dict[str, Any] = {
        "schema": "nedeneden.departures_audit.v0_3_2",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "lean_declarations_scanned": lean_declarations_scanned,
        "orderof_claims_checked": orderof_claims_checked,
        "lean_orderof_declarations_scanned": lean_orderof_scanned,
        "documented_guards_count": len(documented_guards),
        "unexplained_hazards_count": len(unexplained_hazards),
        "unexplained_hazards": unexplained_hazards,
        "nat_truncation_warnings_count": len(nat_truncation_warnings),
        "nat_truncation_warnings": nat_truncation_warnings,
    }
    assert_no_floats(result)
    return result
