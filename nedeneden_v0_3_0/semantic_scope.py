"""Natural-language vs. formal Lean object semantic-scope auditor (NEDENEDEN v0.3.2).

Detects claims whose natural-language prose asserts graph/spectral structure
(`graf`, `cayley`, `ramanujan`, `eigenvalue`, etc.) while the referenced Lean 4
module defines no corresponding formal graph/matrix/spectral objects.

Free-text prose disclaimers (such as "(graph interpretation)" or "graf yorumu")
are NEVER sufficient to silence this gate. Clearing a reduced-arithmetic claim
requires an explicit machine-checked YAML scope field (`kapsam_siniri` or
`formal_scope` in `{"indirgenmis_aritmetik_esitsizlik", "reduced_arithmetic_inequality"}`)
paired with an existing `theorem`/`lemma` declaration in the referenced Lean file.

Zero scanned claims returns `NOT_APPLICABLE` (or `FAIL` when `strict=True`), never `PASS`.
Strictly stdlib-only and RFC8785-CONSTRAINED-NO-FLOAT.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from nedeneden_v0_3_0 import assert_no_floats

STRUCTURE_TERMS: tuple[str, ...] = (
    "graf",
    "graph",
    "cayley",
    "ramanujan",
    "özdeğer",
    "eigenvalue",
    "spektrum",
    "spectrum",
    "komşuluk matrisi",
    "adjacency",
)

FORMAL_TOKENS_CASE_SENSITIVE: tuple[str, ...] = (
    "SimpleGraph",
    "Matrix",
    "Module.End",
    "LinearMap",
)

FORMAL_TOKENS_CASE_INSENSITIVE: tuple[str, ...] = (
    "eigenvalue",
    "spectrum",
    "adjacency",
)

STRUCTURED_REDUCED_SCOPES: frozenset[str] = frozenset(
    {
        "indirgenmis_aritmetik_esitsizlik",
        "reduced_arithmetic_inequality",
    }
)


def _normalize_lower(text: str) -> str:
    """Lowercase text consistently across ASCII and Turkish dotted/dotless I."""
    return text.replace("İ", "i").lower().replace("i\u0307", "i")


def _unquote_yaml_scalar(value: str) -> str:
    v = value.strip()
    if len(v) >= 2 and v[0] == "'" and v[-1] == "'":
        return v[1:-1].replace("''", "'")
    if len(v) >= 2 and v[0] == '"' and v[-1] == '"':
        inner = v[1:-1]
        return (
            inner.replace('\\"', '"')
            .replace("\\n", "\n")
            .replace("\\t", "\t")
            .replace("\\\\", "\\")
        )
    return v


def parse_claim_yaml(raw: str) -> dict[str, Any]:
    """Minimal stdlib YAML parser for claim records (`kimlik`, `sinif`, `ifade`, `kanit`, `kapsam_siniri`)."""
    data: dict[str, Any] = {}
    section: str | None = None
    lines = raw.splitlines()
    idx = 0
    while idx < len(lines):
        line = lines[idx]
        idx += 1
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        stripped = line.strip()
        if indent == 0 and ":" in stripped:
            k, v = stripped.split(":", 1)
            k = k.strip()
            v_str = v.strip()
            if not v_str:
                data[k] = {}
                section = k
            elif v_str in {">", "|", ">-", "|-"}:
                block_lines: list[str] = []
                while idx < len(lines):
                    nxt = lines[idx]
                    if nxt.strip() and (len(nxt) - len(nxt.lstrip(" "))) == 0:
                        break
                    block_lines.append(nxt.strip())
                    idx += 1
                joiner = "\n" if v_str.startswith("|") else " "
                data[k] = joiner.join(bl for bl in block_lines if bl).strip()
                section = None
            else:
                if v_str.startswith("'") and not (len(v_str) >= 2 and v_str.endswith("'") and not v_str.endswith("''")):
                    parts = [v_str]
                    while idx < len(lines):
                        nxt = lines[idx]
                        if nxt.strip() and (len(nxt) - len(nxt.lstrip(" "))) == 0:
                            break
                        parts.append(nxt.strip())
                        idx += 1
                        if nxt.strip().endswith("'"):
                            break
                    v_str = " ".join(parts)
                elif v_str.startswith('"') and not (len(v_str) >= 2 and v_str.endswith('"') and not v_str.endswith('\\"')):
                    parts = [v_str]
                    while idx < len(lines):
                        nxt = lines[idx]
                        if nxt.strip() and (len(nxt) - len(nxt.lstrip(" "))) == 0:
                            break
                        parts.append(nxt.strip())
                        idx += 1
                        if nxt.strip().endswith('"'):
                            break
                    v_str = " ".join(parts)
                data[k] = _unquote_yaml_scalar(v_str)
                section = None
        elif section is not None and indent > 0 and ":" in stripped:
            k, v = stripped.split(":", 1)
            if not isinstance(data.get(section), dict):
                data[section] = {}
            data[section][k.strip()] = _unquote_yaml_scalar(v)
    return data


def _strip_lean_comments(src: str) -> str:
    """Remove Lean 4 nested `/- ... -/` block comments and `--` line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def _lean_has_formal_object(lean_code: str) -> bool:
    if any(tok in lean_code for tok in FORMAL_TOKENS_CASE_SENSITIVE):
        return True
    code_low = lean_code.lower()
    return any(tok in code_low for tok in FORMAL_TOKENS_CASE_INSENSITIVE)


def _lean_defines_theorem(lean_code: str, theorem_name: str) -> bool:
    short = theorem_name.split(".")[-1].strip()
    if not short:
        return False
    return bool(re.search(rf"\b(?:theorem|lemma)\s+{re.escape(short)}\b", lean_code))


def audit_semantic_scope(project_root: Path, *, strict: bool = False) -> dict[str, Any]:
    """Audit Lean-backed claims for structural NL prose without formal Lean objects or structured scope fields."""
    root = Path(project_root)
    claims_dir = root / "kayit" / "iddialar"
    if not claims_dir.is_dir():
        claims_dir = root / "claims"

    claims_scanned = 0
    findings: list[dict[str, Any]] = []
    lean_code_cache: dict[Path, str] = {}

    if claims_dir.is_dir():
        for fp in sorted(claims_dir.glob("K-*.yaml")):
            raw = fp.read_text(encoding="utf-8", errors="replace")
            rec = parse_claim_yaml(raw)
            kanit = rec.get("kanit") or rec.get("proof") or {}
            if not isinstance(kanit, dict):
                continue
            tur = str(kanit.get("tur") or kanit.get("type") or "").strip().lower()
            dosya = str(kanit.get("dosya") or kanit.get("file") or "").strip()
            teorem = str(kanit.get("teorem") or kanit.get("theorem") or "").strip()
            sinif = str(rec.get("sinif") or rec.get("class") or "").strip()
            is_lean_claim = tur == "lean" or (sinif == "A" and dosya.endswith(".lean"))
            if not is_lean_claim:
                continue

            claims_scanned += 1
            kimlik = str(rec.get("kimlik") or rec.get("id") or fp.stem)
            ifade = str(rec.get("ifade") or rec.get("statement") or "")
            ifade_low = _normalize_lower(ifade)

            matched_terms = [t for t in STRUCTURE_TERMS if t in ifade_low]
            if not matched_terms:
                continue

            lean_path = (root / dosya).resolve() if dosya else None
            lean_code = ""
            if lean_path is not None and lean_path.is_file():
                if lean_path not in lean_code_cache:
                    lean_code_cache[lean_path] = _strip_lean_comments(
                        lean_path.read_text(encoding="utf-8", errors="replace")
                    )
                lean_code = lean_code_cache[lean_path]

            if lean_code and _lean_has_formal_object(lean_code):
                continue

            # Structured machine-checked YAML scope boundary paired with an existing Lean declaration
            raw_scope = str(rec.get("kapsam_siniri") or rec.get("formal_scope") or "").strip().lower()
            if raw_scope in STRUCTURED_REDUCED_SCOPES and lean_code and _lean_defines_theorem(lean_code, teorem):
                continue

            findings.append(
                {
                    "code": "NL_STRUCTURE_WITHOUT_FORMAL_OBJECT",
                    "kimlik": kimlik,
                    "dosya": dosya,
                    "matched_terms": matched_terms,
                }
            )

    if claims_scanned == 0:
        status = "FAIL" if strict else "NOT_APPLICABLE"
    elif findings:
        status = "PENDING"
    else:
        status = "PASS"

    result: dict[str, Any] = {
        "schema": "nedeneden.semantic_scope.v0_3_2",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "claims_scanned": claims_scanned,
        "findings_count": len(findings),
        "findings": findings,
    }
    assert_no_floats(result)
    return result
