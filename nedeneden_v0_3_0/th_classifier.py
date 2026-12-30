"""Portable strict `[T]/[H]` infinite-universal vs. finite/wrapper classifier (NEDENEDEN v0.3.2).

Zero-dependency Python 3.11+ stdlib auditor that detects finite-domain quantifiers and
outer-binder closed-arithmetic wrappers masquerading as unbounded universal theorems.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from nedeneden_v0_3_0 import assert_no_floats
from nedeneden_v0_3_0.nonvacuity import _discover_lean_modules, _extract_theorem_blocks

INFINITE_TYPE_RE = re.compile(r"\b(ℕ|Nat|ℤ|Int|ℚ|Rat|ℝ|Real)\b")
FINITE_TYPE_RE = re.compile(
    r"\b(Fin\s+\d+|ZMod\s+\d+|DihedralGroup\s+\d+|Bool|Op8|KureKonum|Fin\s*\(\d+\)|ZMod\s*\(\d+\))\b"
)
BOUNDED_UPPER_RE = re.compile(
    r"(?:<\s*\d+|≤\s*\d+|<=\s*\d+|\bFinset\.range\s+\d+|\bFinset\.Icc\b|\bFinset\.Ico\b|\bList\.mem\b|\b∈\s*[\[\{])"
)


def strip_lean_comments(source: str) -> str:
    """Remove Lean nested `/- ... -/` block comments and `--` line comments."""
    out: list[str] = []
    i, n, depth, in_str = 0, len(source), 0, False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth == 0 and ch == '"' and (i == 0 or source[i - 1] != "\\"):
            in_str = not in_str
            out.append(ch)
            i += 1
            continue
        if not in_str:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
                continue
            if depth > 0 and ch == "-" and nxt == "/":
                depth -= 1
                i += 2
                continue
            if depth == 0 and ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
                continue
        if depth == 0:
            out.append(ch)
        elif ch == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def extract_theorem_signature(lean_source: str, full_theorem_name: str) -> str:
    """Extract declaration signature `<binders> : <goal>` from comment-stripped Lean code."""
    clean = strip_lean_comments(lean_source)
    short = full_theorem_name.split(".")[-1]
    pat = re.compile(
        rf"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
        rf"(?:theorem|lemma)\s+{re.escape(short)}\b(.*?):=",
        re.MULTILINE | re.DOTALL,
    )
    m = pat.search(clean)
    if not m:
        return ""
    return re.sub(r"\s+", " ", m.group(1)).strip()


def extract_finite_domain_funcs(lean_source: str) -> dict[str, str]:
    """Detect `def fn (x : Fin C | ZMod C | Bool | ...)` helpers in a Lean file."""
    clean = strip_lean_comments(lean_source)
    finite_funcs: dict[str, str] = {}
    for m in re.finditer(
        r"^\s*(?:private\s+|protected\s+)?def\s+([A-Za-z_][A-Za-z0-9_'₀-₉]*)\s*\([A-Za-z_][A-Za-z0-9_'₀-₉]*\s*:\s*([^)\n]+)\)",
        clean,
        re.MULTILINE,
    ):
        fname, ftype = m.group(1), m.group(2).strip()
        if FINITE_TYPE_RE.search(ftype):
            finite_funcs[fname] = ftype
    return finite_funcs


def split_header_and_body(sig: str) -> tuple[str, str]:
    depth = 0
    for idx, ch in enumerate(sig):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            return sig[:idx].strip(), sig[idx + 1 :].strip()
    return "", sig.strip()


def split_top_conjuncts(expr: str) -> list[str]:
    """Split top-level `∧` conjunctions and peel purely conjunctive parenthesized groups safely."""
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in expr:
        if ch in "([{":
            depth += 1
            cur.append(ch)
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == "∧" and depth == 0:
            s = "".join(cur).strip()
            if s:
                parts.append(s)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)

    flat: list[str] = []
    for item in parts:
        orig = item.strip()
        it = orig
        while it.startswith("(") and it.endswith(")"):
            d = 0
            matched = True
            for i, c in enumerate(it):
                if c == "(":
                    d += 1
                elif c == ")":
                    d -= 1
                if d == 0 and i < len(it) - 1:
                    matched = False
                    break
            if matched:
                it = it[1:-1].strip()
            else:
                break
        if (
            it != orig
            and "∧" in it
            and not it.startswith("∀")
            and not it.startswith("∃")
            and "→" not in it
            and "↔" not in it
        ):
            sub = split_top_conjuncts(it)
            if len(sub) > 1:
                flat.extend(sub)
                continue
        flat.append(it)
    return flat


def _extract_binders_from_text(text: str) -> list[tuple[str, str]]:
    binders: list[tuple[str, str]] = []
    for grp_vars, grp_type in re.findall(
        r"[\(\{]([A-Za-z_][A-Za-z0-9_'₀-₉\s]*?)\s*:\s*([^)\}\n]+?)[\)\}]", text
    ):
        t_clean = grp_type.strip()
        if any(
            op in t_clean
            for op in ("=", "<", "≤", ">", "≥", "∣", "≠", "→", "∧", "∨", "Prime", "Coprime", "Odd")
        ):
            continue
        for v in grp_vars.split():
            if re.match(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*$", v):
                binders.append((v, t_clean))

    for forall_head in re.findall(r"∀\s+([^,]+),", text):
        head = forall_head.strip()
        if "(" in head or "{" in head:
            continue
        m_rel = re.match(r"^([A-Za-z_][A-Za-z0-9_'₀-₉]*)\s*(<|≤|<=|∈)\s*(.+)$", head)
        if m_rel:
            binders.append((m_rel.group(1), f"BOUNDED:{m_rel.group(2)}{m_rel.group(3).strip()}"))
            continue
        if ":" in head:
            vpart, tpart = head.split(":", 1)
            for v in vpart.split():
                if re.match(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*$", v):
                    binders.append((v, tpart.strip()))
        else:
            for v in head.split():
                if re.match(r"^[A-Za-z_][A-Za-z0-9_'₀-₉]*$", v):
                    binders.append((v, "INFERRED"))
    return binders


def _var_is_upper_bounded(var: str, sig: str, finite_funcs: dict[str, str]) -> str | None:
    esc = re.escape(var)
    if re.search(rf"\b{esc}\s*(?:<|≤|<=)\s*\d+\b", sig) or re.search(
        rf"\b\d+\s*(?:>|≥|>=)\s*{esc}\b", sig
    ):
        return f"{var}_bounded_const"
    if re.search(
        rf"\b{esc}\s*∈\s*(?:\[|\{{|Finset\.range\s+\d+|Finset\.Icc\s+\d+\s+\d+|Finset\.Ico\s+\d+\s+\d+|birimler30|weylUsleri)",
        sig,
    ):
        return f"{var}_in_finite_set"
    for fname, ftype in finite_funcs.items():
        if re.search(rf"\b{re.escape(fname)}\s+\(?{esc}\b", sig):
            return f"{var}_inferred_{ftype}_via_{fname}"
    return None


def classify_theorem_strict(
    *,
    signature: str,
    finite_funcs: dict[str, str],
    current_subclass: str = "T",
) -> tuple[str, str, dict[str, int]]:
    """Classify one Lean theorem into STRICT_INFINITE_UNIVERSAL_T / FINITE_OR_WRAPPER_QUANTIFIED / CONCRETE_CERTIFICATE_H."""
    stats = {"univ_clauses": 0, "closed_clauses": 0, "total_clauses": 0}
    if current_subclass != "T":
        return ("CONCRETE_CERTIFICATE_H", "already_H_concrete_certificate", stats)
    if not signature:
        return ("FINITE_OR_WRAPPER_QUANTIFIED", "signature_not_found", stats)

    header, body = split_header_and_body(signature)
    header_binders = _extract_binders_from_text(header)
    all_binders = _extract_binders_from_text(signature)

    unbounded_infinite: list[str] = []
    unbounded_outer_vars: set[str] = set()
    finite_reasons: list[str] = []

    outer_var_names = {v for v, _ in header_binders}
    for var, vtype in all_binders:
        if vtype.startswith("BOUNDED:") or FINITE_TYPE_RE.search(vtype):
            finite_reasons.append(f"{var}:{vtype}")
            continue
        bound_reason = _var_is_upper_bounded(var, signature, finite_funcs)
        if bound_reason is not None:
            finite_reasons.append(bound_reason)
            continue
        if (
            INFINITE_TYPE_RE.search(vtype)
            or vtype == "INFERRED"
            or "ZMod" in vtype
            or re.search(r"\bType\b|\bRing\b|\bGroup\b|\bMonoid\b", vtype)
        ):
            unbounded_infinite.append(f"{var}:{vtype}")
            if var in outer_var_names:
                unbounded_outer_vars.add(var)
        else:
            finite_reasons.append(f"{var}:{vtype}")

    clauses = split_top_conjuncts(body)
    univ_c = 0
    closed_c = 0
    for cl in clauses:
        uses_outer = any(re.search(rf"\b{re.escape(v)}\b", cl) for v in unbounded_outer_vars)
        has_inner_quant = ("∀" in cl) or ("StrictMono" in cl) or ("Function." in cl)
        if uses_outer or has_inner_quant:
            univ_c += 1
        else:
            closed_c += 1
    stats = {"univ_clauses": univ_c, "closed_clauses": closed_c, "total_clauses": len(clauses)}

    if not all_binders:
        if BOUNDED_UPPER_RE.search(signature) or FINITE_TYPE_RE.search(signature):
            return ("FINITE_OR_WRAPPER_QUANTIFIED", "finite_domain_without_infinite_binder", stats)
        return ("CONCRETE_CERTIFICATE_H", "no_quantifier_binder_ground_certificate", stats)

    if not unbounded_infinite:
        return (
            "FINITE_OR_WRAPPER_QUANTIFIED",
            "pure_finite_domain:" + ",".join(finite_reasons[:4]),
            stats,
        )

    if unbounded_outer_vars and closed_c >= 10 and closed_c * 100 >= len(clauses) * 90:
        return (
            "FINITE_OR_WRAPPER_QUANTIFIED",
            f"outer_binder_closed_wrapper:{closed_c}_of_{len(clauses)}_closed_clauses",
            stats,
        )

    return (
        "STRICT_INFINITE_UNIVERSAL_T",
        "unbounded_infinite_binders:" + ",".join(unbounded_infinite[:4]),
        stats,
    )


def audit_th_classification(project_root: Path) -> dict[str, Any]:
    """Audit strict `[T]/[H]` classification on either a Kulliyat repo or any generic Lean 4 project."""
    root = Path(project_root)
    rapor_path = root / "uretilen" / "kapi_raporu.json"

    strict_t_count = 0
    finite_wrapper_count = 0
    concrete_h_count = 0
    violations: list[dict[str, Any]] = []

    if rapor_path.is_file():
        rapor = json.loads(rapor_path.read_text(encoding="utf-8"))
        lean_records = rapor.get("lean_teoremler") or rapor.get("teoremler") or []
        if not isinstance(lean_records, list) or not lean_records:
            res_na: dict[str, Any] = {
                "schema": "nedeneden.th_classifier.v0_3_2",
                "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
                "status": "NOT_APPLICABLE",
                "mode": "kapi_raporu",
                "theorems_scanned": 0,
                "strict_infinite_universal_t_count": 0,
                "finite_or_wrapper_quantified_count": 0,
                "concrete_certificate_h_count": 0,
                "violations_count": 0,
                "violations": [],
            }
            assert_no_floats(res_na)
            return res_na

        file_cache: dict[str, str] = {}
        finite_func_cache: dict[str, dict[str, str]] = {}
        for rec in lean_records:
            cid = str(rec.get("kimlik") or "")
            thm = str(rec.get("teorem") or "")
            rel_file = str(rec.get("dosya") or "")
            cur_sub = str(rec.get("alt_sinif") or "H")

            if rel_file not in file_cache:
                fp = root / rel_file
                src = fp.read_text(encoding="utf-8", errors="replace") if fp.is_file() else ""
                file_cache[rel_file] = src
                finite_func_cache[rel_file] = extract_finite_domain_funcs(src)

            sig = extract_theorem_signature(file_cache[rel_file], thm)
            tier, reason, stats = classify_theorem_strict(
                signature=sig,
                finite_funcs=finite_func_cache[rel_file],
                current_subclass=cur_sub,
            )
            if cur_sub == "T" and tier != "STRICT_INFINITE_UNIVERSAL_T":
                finite_wrapper_count += 1
                violations.append(
                    {
                        "code": "FINITE_WRAPPER_TAGGED_AS_UNIVERSAL_T",
                        "kimlik": cid,
                        "teorem": thm,
                        "dosya": rel_file,
                        "reason": reason,
                        "closed_clauses": stats["closed_clauses"],
                        "total_clauses": stats["total_clauses"],
                    }
                )
            elif tier == "STRICT_INFINITE_UNIVERSAL_T":
                strict_t_count += 1
            elif tier == "FINITE_OR_WRAPPER_QUANTIFIED":
                finite_wrapper_count += 1
            else:
                concrete_h_count += 1

        result: dict[str, Any] = {
            "schema": "nedeneden.th_classifier.v0_3_2",
            "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
            "status": "PASS" if not violations else "FAIL",
            "mode": "kapi_raporu",
            "theorems_scanned": len(lean_records),
            "strict_infinite_universal_t_count": strict_t_count,
            "finite_or_wrapper_quantified_count": finite_wrapper_count,
            "concrete_certificate_h_count": concrete_h_count,
            "violations_count": len(violations),
            "violations": violations,
        }
        assert_no_floats(result)
        return result

    # Generic Lean 4 repository mode
    modules = _discover_lean_modules(root)
    theorems_scanned = 0
    for fp in modules:
        src = fp.read_text(encoding="utf-8", errors="replace")
        finite_funcs = extract_finite_domain_funcs(src)
        blocks = _extract_theorem_blocks(src, default_namespace=fp.stem)
        for blk in blocks:
            if blk["kind"] != "theorem":
                continue
            theorems_scanned += 1
            # Remove leading `theorem <name>` so header/body splitting matches extract_theorem_signature
            raw_sig = blk["signature"]
            sig_body = re.sub(
                r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?theorem\s+[^\s(:{]+",
                "",
                raw_sig,
                count=1,
            ).strip()
            tier, reason, stats = classify_theorem_strict(
                signature=sig_body,
                finite_funcs=finite_funcs,
                current_subclass="T",
            )
            if tier == "STRICT_INFINITE_UNIVERSAL_T":
                strict_t_count += 1
            elif tier == "FINITE_OR_WRAPPER_QUANTIFIED":
                finite_wrapper_count += 1
                if reason.startswith("outer_binder_closed_wrapper"):
                    violations.append(
                        {
                            "code": "OUTER_BINDER_CLOSED_WRAPPER",
                            "kimlik": "DIRECT_LEAN_SCAN",
                            "teorem": blk["full_name"],
                            "dosya": fp.name,
                            "reason": reason,
                            "closed_clauses": stats["closed_clauses"],
                            "total_clauses": stats["total_clauses"],
                        }
                    )
            else:
                concrete_h_count += 1

    if theorems_scanned == 0:
        status = "NOT_APPLICABLE"
    elif violations:
        status = "FAIL"
    else:
        status = "PASS"

    result = {
        "schema": "nedeneden.th_classifier.v0_3_2",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "mode": "generic_lean_scan",
        "theorems_scanned": theorems_scanned,
        "strict_infinite_universal_t_count": strict_t_count,
        "finite_or_wrapper_quantified_count": finite_wrapper_count,
        "concrete_certificate_h_count": concrete_h_count,
        "violations_count": len(violations),
        "violations": violations,
    }
    assert_no_floats(result)
    return result
