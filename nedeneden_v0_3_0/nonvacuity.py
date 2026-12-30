"""Hypothesis non-vacuity, soundness-token, & witness coverage auditor for any Lean 4 project."""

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
SORRY_TOKEN_RE = re.compile(r"\b(?:sorry|admit)\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
CUSTOM_AXIOM_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+([A-Za-z0-9_.']+)", re.MULTILINE)
SKIP_SCAN_DIRS: frozenset[str] = frozenset({".git", ".lake", "build", "__pycache__", ".venv", "node_modules"})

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

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*$")
_INT_RE = re.compile(r"^[+-]?\d+$")
_NAT_TYPES: frozenset[str] = frozenset({"Nat", "ℕ", "Nat.Nat"})
_NUMERIC_TYPES: frozenset[str] = frozenset({"Nat", "ℕ", "Int", "ℤ", "Rat", "ℚ", "Real", "ℝ"})
_REL_OPS: tuple[str, ...] = ("<=", ">=", "≤", "≥", "≠", "!=", "<", ">", "=")
_ZERO_NODE = "__ZERO__"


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


def _strip_lean_strings(source: str) -> str:
    """Blank out double-quoted string literals so keywords inside strings do not trigger scans."""
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', source)


def _extract_theorem_blocks(source: str, *, default_namespace: str) -> list[dict[str, str]]:
    clean = _strip_lean_comments(source)
    ns_match = NAMESPACE_RE.search(clean)
    namespace = ns_match.group(1) if ns_match else default_namespace
    matches = list(LEAN_DECL_HEAD_RE.finditer(clean))
    blocks: list[dict[str, str]] = []
    for idx, match in enumerate(matches):
        start = match.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        chunk = clean[start:end]
        sig, _, proof = chunk.partition(":=")
        short_name = match.group(2).strip()
        full_name = short_name if ("." in short_name or not namespace) else f"{namespace}.{short_name}"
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


def _strip_outer_parens(expr: str) -> str:
    s = " ".join(expr.strip().split())
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps_all = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level(text: str, sep: str) -> list[str]:
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    k = len(sep)
    while i < n:
        ch = text[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and text[i : i + k] == sep:
            parts.append("".join(buf).strip())
            buf = []
            i += k
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _find_top_level_colon(signature: str) -> int:
    depth = 0
    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            if i + 1 < n and signature[i + 1] == "=":
                i += 2
                continue
            return i
        i += 1
    return -1


def _extract_top_level_binders_and_hyps(signature: str) -> tuple[dict[str, str], list[str]]:
    """Extract top-level typed variable binders and hypothesis propositions from a Lean signature."""
    var_types: dict[str, str] = {}
    raw_hyps: list[str] = []

    colon_idx = _find_top_level_colon(signature)
    binder_region = signature[:colon_idx] if colon_idx != -1 else signature
    goal_region = signature[colon_idx + 1 :].strip() if colon_idx != -1 else ""

    def _consume_binder_group(inner: str) -> None:
        inner = inner.strip()
        if not inner:
            return
        if ":" in inner:
            left, right = inner.split(":", 1)
            names = [tok.strip() for tok in left.strip().split() if tok.strip()]
            rhs = _strip_outer_parens(right.strip())
            rhs_head = rhs.split()[0] if rhs.split() else ""
            if rhs in _NUMERIC_TYPES or rhs_head in _NUMERIC_TYPES or rhs in {"Type", "Type*", "Prop"}:
                for nm in names:
                    if _IDENT_RE.match(nm):
                        var_types[nm] = rhs_head or rhs
            elif len(names) >= 1 and all(_IDENT_RE.match(nm) for nm in names):
                if rhs.startswith(("ZMod", "Fin ", "List ", "Finset ", "Set ", "Matrix ")):
                    for nm in names:
                        var_types[nm] = rhs
                else:
                    raw_hyps.append(rhs)
        elif inner.startswith("Fact "):
            raw_hyps.append(_strip_outer_parens(inner[5:].strip()))

    # Walk top-level (...), {...}, [...] binders in binder_region
    i = 0
    n = len(binder_region)
    while i < n:
        ch = binder_region[i]
        if ch in "({[":
            close_ch = {")": "(", "}": "{", "]": "["}
            open_to_close = {"(": ")", "{": "}", "[": "]"}
            target_close = open_to_close[ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if binder_region[j] == ch:
                    depth += 1
                elif binder_region[j] == target_close:
                    depth -= 1
                j += 1
            _ = close_ch
            if depth == 0:
                _consume_binder_group(binder_region[i + 1 : j - 1])
            i = j
        else:
            i += 1

    # Handle top-level `∀ ...,` prefix in goal_region and top-level `→` antecedents (excluding final conclusion)
    g = goal_region
    while g.startswith(("∀", "forall ")):
        rest = g[1:].strip() if g.startswith("∀") else g[len("forall ") :].strip()
        comma_parts = _split_top_level(rest, ",")
        if len(comma_parts) < 2:
            break
        prefix = comma_parts[0]
        # Consume either parenthesized binders or bare `n : Nat`
        if "(" in prefix or "{" in prefix or "[" in prefix:
            k = 0
            m = len(prefix)
            while k < m:
                ch = prefix[k]
                if ch in "({[":
                    target_close = {"(": ")", "{": "}", "[": "]"}[ch]
                    depth = 1
                    j = k + 1
                    while j < m and depth > 0:
                        if prefix[j] == ch:
                            depth += 1
                        elif prefix[j] == target_close:
                            depth -= 1
                        j += 1
                    if depth == 0:
                        _consume_binder_group(prefix[k + 1 : j - 1])
                    k = j
                else:
                    k += 1
        elif ":" in prefix:
            _consume_binder_group(prefix)
        g = ",".join(comma_parts[1:]).strip()

    # Split top-level implication arrows `→` or `->`
    g_norm = g.replace("->", "→")
    arrow_parts = _split_top_level(g_norm, "→")
    if len(arrow_parts) > 1:
        for ant in arrow_parts[:-1]:
            ant_clean = _strip_outer_parens(ant)
            if not ant_clean.startswith(("∀", "∃", "forall ", "exists ")):
                raw_hyps.append(ant_clean)

    # Recursively split top-level conjunctions `∧`
    atomic_hyps: list[str] = []
    queue = list(raw_hyps)
    while queue:
        item = _strip_outer_parens(queue.pop(0))
        if not item:
            continue
        if item.startswith(("∀", "∃", "forall ", "exists ")):
            continue
        conj = _split_top_level(item, "∧")
        if len(conj) > 1:
            queue = conj + queue
        else:
            atomic_hyps.append(item)

    return var_types, atomic_hyps


def _split_top_level_relation(prop: str) -> tuple[str, str, str] | None:
    """Split a top-level relational proposition `lhs <op> rhs` outside parentheses."""
    s = _strip_outer_parens(prop)
    depth = 0
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            for op in _REL_OPS:
                if s[i : i + len(op)] == op:
                    # Avoid splitting `<=` / `>=` / `:=` / `!=` mid-operator
                    if op == "=" and i > 0 and s[i - 1] in "<>:!≠≤≥":
                        continue
                    lhs = _strip_outer_parens(s[:i])
                    rhs = _strip_outer_parens(s[i + len(op) :])
                    if lhs and rhs:
                        norm_op = {"<=": "≤", ">=": "≥", "!=": "≠"}.get(op, op)
                        return lhs, norm_op, rhs
        i += 1
    return None


def _parse_linear_term(expr: str) -> tuple[str | None, int] | None:
    """Parse `c`, `x`, `x + c`, `c + x`, `Nat.succ x`, or `x - c` (with `c` integer literal)."""
    s = _strip_outer_parens(expr)
    if _INT_RE.match(s):
        return None, int(s)
    if _IDENT_RE.match(s):
        return s, 0
    m_succ = re.match(r"^(?:Nat\.)?succ\s+([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_succ:
        return m_succ.group(1), 1
    m_xc = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)$", s)
    if m_xc:
        return m_xc.group(1), int(m_xc.group(2))
    m_cx = re.match(r"^(\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_cx:
        return m_cx.group(2), int(m_cx.group(1))
    return None


def _expr_has_positive_nat_offset(expr: str, nat_vars: set[str]) -> int:
    """Return guaranteed positive constant offset (>=1) for `Nat` sums like `n + 1`, `a + b + 2`, `Nat.succ e`."""
    s = _strip_outer_parens(expr)
    if s.startswith(("Nat.succ ", "succ ")):
        return 1
    add_parts = _split_top_level(s, "+")
    if len(add_parts) < 2:
        return 0
    const_sum = 0
    all_nat_safe = True
    for part in add_parts:
        p = _strip_outer_parens(part)
        if _INT_RE.match(p):
            v = int(p)
            if v < 0:
                all_nat_safe = False
            const_sum += v
        elif _IDENT_RE.match(p):
            if p not in nat_vars:
                all_nat_safe = False
        elif p.startswith(("Nat.succ ", "succ ")):
            const_sum += 1
        else:
            # Allow simple positive products like `2 * n` when all idents are Nat
            idents = re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", p)
            if "-" in p or not idents or any(ident not in nat_vars for ident in idents):
                all_nat_safe = False
    return const_sum if (all_nat_safe and const_sum >= 1) else 0


def _check_translation_contradiction(lhs: str, op: str, rhs: str) -> bool:
    """Detect `E + c op E` contradictions valid over ANY ordered ring/semiring (Nat, Int, Rat, Real)."""
    for a, b, flipped in ((lhs, rhs, False), (rhs, lhs, True)):
        eff_op = op
        if flipped:
            eff_op = {"<": ">", ">": "<", "≤": "≥", "≥": "≤", "=": "=", "≠": "≠"}[op]
        m = re.match(r"^(.+?)\s*\+\s*(\d+)$", a)
        if not m:
            continue
        base = _strip_outer_parens(m.group(1))
        c = int(m.group(2))
        if base != b or c == 0:
            continue
        if c > 0 and eff_op in {"=", "<", "≤"}:
            return True
    return False


def _run_bellman_ford_unsat(
    nodes: set[str],
    edges: list[tuple[str, str, int]],
) -> tuple[bool, dict[tuple[str, str], int]]:
    """Solve difference-bound constraints `u - v <= w` (edge v -> u with weight w) via Bellman-Ford.

    Returns `(has_negative_cycle, all_pairs_implied_diff)` where `dist[(v, u)]` bounds `u - v`.
    """
    node_list = sorted(nodes)
    if not node_list or not edges:
        return False, {}

    # Super-source relaxation to detect ANY negative cycle across all connected components
    dist: dict[str, int] = {n: 0 for n in node_list}
    for _ in range(len(node_list) - 1):
        changed = False
        for v, u, w in edges:
            if dist[v] + w < dist[u]:
                dist[u] = dist[v] + w
                changed = True
        if not changed:
            break
    for v, u, w in edges:
        if dist[v] + w < dist[u]:
            return True, {}

    # Small-graph pairwise upper bounds for antisymmetry disequality checks (u <= v and v <= u => u == v)
    pair_bounds: dict[tuple[str, str], int] = {}
    if len(node_list) <= 24:
        for src in node_list:
            d: dict[str, int | None] = {n: None for n in node_list}
            d[src] = 0
            for _ in range(len(node_list) - 1):
                updated = False
                for v, u, w in edges:
                    dv = d[v]
                    if dv is not None and (d[u] is None or dv + w < d[u]):
                        d[u] = dv + w
                        updated = True
                if not updated:
                    break
            for dst_n, val in d.items():
                if val is not None:
                    pair_bounds[(src, dst_n)] = val
    return False, pair_bounds


def detect_vacuous_hypotheses_in_signature(signature: str) -> list[str]:
    """Detect syntactically vacuous or linearly unsatisfiable hypotheses in a Lean 4 signature."""
    findings: list[str] = []
    var_types, hyps = _extract_top_level_binders_and_hyps(signature)
    nat_vars = {v for v, t in var_types.items() if t in _NAT_TYPES}

    def _add(code: str) -> None:
        if code not in findings:
            findings.append(code)

    seen_pos: set[str] = set()
    seen_neg: set[str] = set()
    equalities: set[tuple[str, str]] = set()
    disequalities: set[tuple[str, str]] = set()
    diseq_vars: list[tuple[str, str]] = []

    nodes: set[str] = {_ZERO_NODE}
    # Constraint `u - v <= w` is stored as directed edge `(v, u, w)` so `dist[u] <= dist[v] + w`
    edges: list[tuple[str, str, int]] = []
    upper_const: dict[str, tuple[int, bool]] = {}
    lower_const: dict[str, tuple[int, bool]] = {}

    for nv in nat_vars:
        nodes.add(nv)
        # 0 <= nv  <=>  0 - nv <= 0  => edge (nv, ZERO, 0)
        edges.append((nv, _ZERO_NODE, 0))
        lower_const[nv] = (0, False)

    for hyp in hyps:
        h = _strip_outer_parens(hyp)
        if not h:
            continue

        # 1. Literal False & direct negation tracking
        if h == "False":
            _add("FALSE_HYP_LITERAL")
            continue

        if h.startswith(("¬", "Not ")):
            inner = _strip_outer_parens(h[1:].strip() if h.startswith("¬") else h[4:].strip())
            seen_neg.add(inner)
            rel_inner = _split_top_level_relation(inner)
            if rel_inner is not None and rel_inner[1] == "=" and rel_inner[0] == rel_inner[2]:
                _add("IRREFLEXIVE_SELF_COMPARISON")
            continue
        seen_pos.add(h)

        # 2. Prime constant / lower-bound constraints
        m_prime = re.match(r"^(?:Nat\.)?Prime\s+([A-Za-z0-9_']+)$", h)
        if m_prime:
            arg = m_prime.group(1)
            if _INT_RE.match(arg):
                if int(arg) < 2:
                    _add("IMPOSSIBLE_PRIME_CONSTANT")
            elif _IDENT_RE.match(arg):
                nodes.add(arg)
                edges.append((arg, _ZERO_NODE, -2))
                prev_l = lower_const.get(arg)
                if prev_l is None or 2 > prev_l[0]:
                    lower_const[arg] = (2, False)
            continue

        # 3. Relational hypotheses
        rel = _split_top_level_relation(h)
        if rel is None:
            continue
        lhs, op, rhs = rel

        # Self-comparison irreflexivity (`n < n`, `n > n`, `n ≠ n`)
        if lhs == rhs and op in {"<", ">", "≠"}:
            _add("IRREFLEXIVE_SELF_COMPARISON")

        # Constant arithmetic falsehoods (`1 = 0`, `0 = 1`, `2 = 3`, `5 < 2`, etc.)
        if _INT_RE.match(lhs) and _INT_RE.match(rhs):
            lv, rv = int(lhs), int(rhs)
            if lv == 1 and rv == 0 and op == "=":
                _add("LITERAL_ONE_EQ_ZERO_HYP")
            elif lv == 0 and rv == 1 and op == "=":
                _add("LITERAL_ZERO_EQ_ONE_HYP")
            else:
                holds = {
                    "=": lv == rv,
                    "≠": lv != rv,
                    "<": lv < rv,
                    "≤": lv <= rv,
                    ">": lv > rv,
                    "≥": lv >= rv,
                }[op]
                if not holds:
                    _add("CONSTANT_ARITHMETIC_FALSEHOOD")
            continue

        # Track equality / disequality conflicts
        if op == "=":
            equalities.add((lhs, rhs))
            equalities.add((rhs, lhs))
        elif op == "≠":
            disequalities.add((lhs, rhs))
            disequalities.add((rhs, lhs))

        # Translation contradictions (`n + 1 = n`, `n + 1 ≤ n`, `n + 1 < n`)
        if _check_translation_contradiction(lhs, op, rhs):
            _add("TRANSLATION_CONTRADICTION")

        # Nat positive-sum contradictions (`n + 1 = 0`, `0 = n + 1`, `n + 2 ≤ 1`, `Nat.succ n = 0`)
        lhs_pos = _expr_has_positive_nat_offset(lhs, nat_vars)
        rhs_pos = _expr_has_positive_nat_offset(rhs, nat_vars)
        if lhs_pos >= 1 and _INT_RE.match(rhs):
            rv = int(rhs)
            if op == "=" and rv < lhs_pos:
                _add("NAT_POSITIVE_SUM_EQ_ZERO" if rv == 0 else "NAT_IMPOSSIBLE_UPPER_BOUND")
            elif (op == "≤" and rv < lhs_pos) or (op == "<" and rv <= lhs_pos):
                _add("NAT_IMPOSSIBLE_UPPER_BOUND")
        if rhs_pos >= 1 and _INT_RE.match(lhs):
            lv = int(lhs)
            if op == "=" and lv < rhs_pos:
                _add("NAT_POSITIVE_SUM_EQ_ZERO" if lv == 0 else "NAT_IMPOSSIBLE_UPPER_BOUND")
            elif (op == "≥" and lv < rhs_pos) or (op == ">" and lv <= rhs_pos):
                _add("NAT_IMPOSSIBLE_UPPER_BOUND")

        # Specific `v < 0` on Nat (preserving legacy NAT_LT_ZERO_HYP code)
        if op == "<" and _IDENT_RE.match(lhs) and rhs == "0" and (lhs in nat_vars or not var_types):
            _add("NAT_LT_ZERO_HYP")
        if op == ">" and lhs == "0" and _IDENT_RE.match(rhs) and (rhs in nat_vars or not var_types):
            _add("NAT_LT_ZERO_HYP")

        # Linear difference-bound extraction (`var + c op var2 + d`)
        lp = _parse_linear_term(lhs)
        rp = _parse_linear_term(rhs)
        if lp is None or rp is None:
            continue
        lv_name, lc = lp
        rv_name, rc = rp
        u = lv_name or _ZERO_NODE
        v = rv_name or _ZERO_NODE
        nodes.add(u)
        nodes.add(v)
        # lhs = u + lc, rhs = v + rc => (u - v) op (rc - lc)
        delta = rc - lc

        if op == "≠":
            if delta == 0:
                diseq_vars.append((u, v))
            continue

        if op == "=":
            edges.append((v, u, delta))
            edges.append((u, v, -delta))
        elif op == "≤":
            edges.append((v, u, delta))
        elif op == "<":
            edges.append((v, u, delta - 1))
        elif op == "≥":
            edges.append((u, v, -delta))
        elif op == ">":
            edges.append((u, v, -delta - 1))

        # Track single-variable constant bounds for readable interval messages
        if lv_name is not None and rv_name is None:
            if op in {"<", "≤", "="}:
                strict = op == "<"
                eff = delta - 1 if strict else delta
                prev = upper_const.get(lv_name)
                if prev is None or eff < (prev[0] - 1 if prev[1] else prev[0]):
                    upper_const[lv_name] = (delta, strict)
            if op in {">", "≥", "="}:
                strict = op == ">"
                eff = delta + 1 if strict else delta
                prev = lower_const.get(lv_name)
                if prev is None or eff > (prev[0] + 1 if prev[1] else prev[0]):
                    lower_const[lv_name] = (delta, strict)
        elif lv_name is None and rv_name is not None:
            # lc op rv_name + rc => rv_name inv_op (lc - rc)
            inv_delta = lc - rc
            if op in {"<", "≤", "="}:
                strict = op == "<"
                eff = inv_delta + 1 if strict else inv_delta
                prev = lower_const.get(rv_name)
                if prev is None or eff > (prev[0] + 1 if prev[1] else prev[0]):
                    lower_const[rv_name] = (inv_delta, strict)
            if op in {">", "≥", "="}:
                strict = op == ">"
                eff = inv_delta - 1 if strict else inv_delta
                prev = upper_const.get(rv_name)
                if prev is None or eff < (prev[0] - 1 if prev[1] else prev[0]):
                    upper_const[rv_name] = (inv_delta, strict)

    # 4. Pairwise negation & equality/disequality conflicts
    if seen_pos & seen_neg:
        _add("DIRECT_NEGATION_CONFLICT")
    if equalities & disequalities:
        _add("EQUALITY_DISEQUALITY_CONFLICT")

    # 5. Single-variable empty intervals
    for var in sorted(set(upper_const) & set(lower_const)):
        u_val, u_strict = upper_const[var]
        l_val, l_strict = lower_const[var]
        max_allowed = u_val - 1 if u_strict else u_val
        min_allowed = l_val + 1 if l_strict else l_val
        if min_allowed > max_allowed:
            _add(f"EMPTY_NUMERIC_INTERVAL:{var}:[{min_allowed},{max_allowed}]")

    # 6. Multi-variable Bellman-Ford negative cycle & antisymmetry disequality check
    has_cycle, pair_bounds = _run_bellman_ford_unsat(nodes, edges)
    if has_cycle and not any(
        f.startswith(
            (
                "EMPTY_NUMERIC_INTERVAL:",
                "NAT_LT_ZERO_HYP",
                "NAT_POSITIVE_SUM_EQ_ZERO",
                "NAT_IMPOSSIBLE_UPPER_BOUND",
                "TRANSLATION_CONTRADICTION",
                "IRREFLEXIVE_SELF_COMPARISON",
            )
        )
        for f in findings
    ):
        _add("UNSAT_LINEAR_ORDER_CYCLE")

    if not has_cycle and pair_bounds:
        for u, v in diseq_vars:
            ub = pair_bounds.get((v, u))  # u - v <= ub
            lb = pair_bounds.get((u, v))  # v - u <= lb
            if ub is not None and lb is not None and ub <= 0 and lb <= 0:
                _add("ANTISYMMETRY_DISEQUALITY_CONFLICT")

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
    for fp in sorted(claims_dir.glob("*.yaml")):
        raw = fp.read_text(encoding="utf-8", errors="replace")
        if yaml is not None:
            parsed = yaml.safe_load(raw)
            if isinstance(parsed, dict):
                records[str(parsed.get("kimlik") or parsed.get("id") or fp.stem)] = parsed
                continue
        records[fp.stem] = {"kimlik": fp.stem, "raw": raw}
    return records


def _discover_lean_modules(root: Path) -> list[Path]:
    """Discover `.lean` source modules in either Kulliyat or generic Lean 4 project layouts."""
    kulliyat_dir = root / "ispat" / "Kulliyat"
    if kulliyat_dir.is_dir():
        return sorted(kulliyat_dir.glob("*.lean"))
    ispat_dir = root / "ispat"
    if ispat_dir.is_dir() and list(ispat_dir.rglob("*.lean")):
        return sorted(
            p
            for p in ispat_dir.rglob("*.lean")
            if p.name != "lakefile.lean" and not any(part in SKIP_SCAN_DIRS for part in p.parts)
        )
    if not root.is_dir():
        return []
    return sorted(
        p
        for p in root.rglob("*.lean")
        if p.name != "lakefile.lean" and not any(part in SKIP_SCAN_DIRS for part in p.parts)
    )


def audit_nonvacuity(kulliyat_root: Path) -> dict[str, Any]:
    """Audit Lean 4 modules under any project root for vacuous hypotheses, soundness tokens, and witnesses."""
    root = Path(kulliyat_root)
    modules = _discover_lean_modules(root)

    claims_dir = root / "kayit" / "iddialar"
    if not claims_dir.is_dir():
        claims_dir = root / "claims"
    claims = _load_yaml_claims(claims_dir)

    # Strictly per-theorem witness pairing: an unrelated [B] record NEVER marks Lean theorems as witnessed.
    paired_lean_theorems: set[str] = set()
    for rec in claims.values():
        kanit = rec.get("kanit") or rec.get("proof") or {}
        if isinstance(kanit, dict):
            paired = str(kanit.get("paired_lean_theorem") or kanit.get("witness_for_theorem") or "").strip()
            if paired:
                paired_lean_theorems.add(paired)

    vacuous_violations: list[dict[str, Any]] = []
    backing_counts: dict[str, int] = {}
    p3_theorems = 0
    p3_witnessed = 0
    p6_theorems = 0
    p6_witnessed = 0
    total_theorems = 0
    sorry_count = 0
    native_decide_count = 0
    custom_axioms: list[str] = []

    for fp in modules:
        mod_stem = fp.stem
        raw_src = fp.read_text(encoding="utf-8", errors="replace")
        code_only = _strip_lean_strings(_strip_lean_comments(raw_src))
        sorry_count += len(SORRY_TOKEN_RE.findall(code_only))
        native_decide_count += len(NATIVE_DECIDE_RE.findall(code_only))
        for ax_m in CUSTOM_AXIOM_RE.finditer(code_only):
            custom_axioms.append(f"{mod_stem}.{ax_m.group(1)}")

        blocks = _extract_theorem_blocks(raw_src, default_namespace=mod_stem)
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
            explicitly_paired = blk["full_name"] in paired_lean_theorems or blk["short_name"] in paired_lean_theorems
            backing = classify_witness_backing(
                blk["signature"],
                blk["proof"],
                has_paired_pytest=explicitly_paired,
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

    soundness_ok = sorry_count == 0 and native_decide_count == 0 and not custom_axioms
    ok = len(modules) > 0 and total_theorems > 0 and not vacuous_violations and soundness_ok
    return {
        "schema": "nedeneden.nonvacuity.v0_3_1",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": "PASS" if ok else "FAIL",
        "modules_scanned": len(modules),
        "theorems_scanned": total_theorems,
        "vacuous_violations_count": len(vacuous_violations),
        "vacuous_violations": vacuous_violations,
        "soundness_hazards": {
            "sorry_count": sorry_count,
            "native_decide_count": native_decide_count,
            "custom_axiom_count": len(custom_axioms),
            "custom_axioms": custom_axioms,
        },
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
