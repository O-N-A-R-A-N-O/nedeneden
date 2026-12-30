"""Hypothesis non-vacuity, soundness-token, & witness coverage auditor for any Lean 4 project (NEDENEDEN v0.3.2)."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from nedeneden_v0_3_0 import assert_no_floats
from nedeneden_v0_3_0.semantic_scope import parse_claim_yaml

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
_FLIP_OP: dict[str, str] = {"<": ">", ">": "<", "≤": "≥", "≥": "≤", "=": "=", "≠": "≠"}
_ZERO_NODE = "__ZERO__"


def _is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    if n > 10_000_000:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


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


def _extract_top_level_binders_and_hyps(signature: str) -> tuple[dict[str, str], list[str], list[str]]:
    """Extract top-level typed variable binders, hypothesis propositions, and empty-type binder codes."""
    var_types: dict[str, str] = {}
    raw_hyps: list[str] = []
    binder_flags: list[str] = []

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
            if re.fullmatch(r"Fin\s*\(?\s*0\s*\)?", rhs):
                binder_flags.append("EMPTY_FIN_ZERO_BINDER")
                for nm in names:
                    if _IDENT_RE.match(nm):
                        var_types[nm] = rhs
                return
            if rhs.startswith("Fact "):
                raw_hyps.append(_strip_outer_parens(rhs[5:].strip()))
                return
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

    i = 0
    n = len(binder_region)
    while i < n:
        ch = binder_region[i]
        if ch in "({[":
            target_close = {"(": ")", "{": "}", "[": "]"}[ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if binder_region[j] == ch:
                    depth += 1
                elif binder_region[j] == target_close:
                    depth -= 1
                j += 1
            if depth == 0:
                _consume_binder_group(binder_region[i + 1 : j - 1])
            i = j
        else:
            i += 1

    g = goal_region
    while g.startswith(("∀", "forall ")):
        rest = g[1:].strip() if g.startswith("∀") else g[len("forall ") :].strip()
        comma_parts = _split_top_level(rest, ",")
        if len(comma_parts) < 2:
            break
        prefix = comma_parts[0]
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

    g_norm = g.replace("->", "→")
    arrow_parts = _split_top_level(g_norm, "→")
    if len(arrow_parts) > 1:
        for ant in arrow_parts[:-1]:
            ant_clean = _strip_outer_parens(ant)
            if not ant_clean.startswith(("∀", "∃", "forall ", "exists ")):
                raw_hyps.append(ant_clean)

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

    return var_types, atomic_hyps, binder_flags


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
                    if op == "=" and i > 0 and s[i - 1] in "<>:!≠≤≥":
                        continue
                    lhs = _strip_outer_parens(s[:i])
                    rhs = _strip_outer_parens(s[i + len(op) :])
                    if lhs and rhs:
                        norm_op = {"<=": "≤", ">=": "≥", "!=": "≠"}.get(op, op)
                        return lhs, norm_op, rhs
        i += 1
    return None


def _extract_prime_arg(expr: str) -> str | None:
    """Extract the argument `x` from `Nat.Prime x`, `Prime (x)`, `x.Prime`, or `(x).Prime`."""
    s = _strip_outer_parens(expr)
    m_prefix = re.match(r"^(?:Nat\.)?Prime\s+(.+)$", s)
    if m_prefix:
        arg = _strip_outer_parens(m_prefix.group(1))
        if _INT_RE.match(arg) or _IDENT_RE.match(arg):
            return arg
    m_dot = re.match(r"^(.+?)\.Prime$", s)
    if m_dot:
        arg = _strip_outer_parens(m_dot.group(1))
        if _INT_RE.match(arg) or _IDENT_RE.match(arg):
            return arg
    return None


def _parse_linear_term(expr: str) -> tuple[str | None, int] | None:
    """Parse `c`, `x`, `x + c`, `c + x`, `Nat.succ x`, or `x.succ` (with `c` integer literal)."""
    s = _strip_outer_parens(expr)
    if _INT_RE.match(s):
        return None, int(s)
    if _IDENT_RE.match(s):
        return s, 0
    m_succ = re.match(r"^(?:Nat\.)?succ\s+([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_succ:
        return m_succ.group(1), 1
    m_dot_succ = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\.succ$", s)
    if m_dot_succ:
        return m_dot_succ.group(1), 1
    m_xc = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)$", s)
    if m_xc:
        return m_xc.group(1), int(m_xc.group(2))
    m_cx = re.match(r"^(\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_cx:
        return m_cx.group(2), int(m_cx.group(1))
    return None


def _flatten_add_terms(expr: str) -> list[str]:
    """Recursively flatten top-level `+` summands including parenthesized additive groups like `a + (b + 1)`."""
    s = _strip_outer_parens(expr)
    parts = _split_top_level(s, "+")
    if len(parts) <= 1:
        return [s]
    out: list[str] = []
    for p in parts:
        out.extend(_flatten_add_terms(p))
    return out


def _expr_has_positive_nat_offset(expr: str, nat_vars: set[str]) -> int:
    """Return guaranteed positive constant offset (>=1) for `Nat` sums like `n + 1`, `n.succ`, `a + b + 2`."""
    s = _strip_outer_parens(expr)
    if s.startswith(("Nat.succ ", "succ ")) or re.match(r"^[A-Za-z_][A-Za-z0-9_']*\.succ$", s):
        return 1
    add_parts = _flatten_add_terms(s)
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
        elif p.startswith(("Nat.succ ", "succ ")) or re.match(r"^[A-Za-z_][A-Za-z0-9_']*\.succ$", p):
            const_sum += 1
        else:
            idents = re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", p)
            if "-" in p or not idents or any(ident not in nat_vars for ident in idents):
                all_nat_safe = False
    return const_sum if (all_nat_safe and const_sum >= 1) else 0


def _is_self_subtraction(expr: str) -> bool:
    """Return True if `expr` has top-level shape `e - e`."""
    s = _strip_outer_parens(expr)
    parts = _split_top_level(s, "-")
    if len(parts) != 2:
        return False
    a = _strip_outer_parens(parts[0])
    b = _strip_outer_parens(parts[1])
    return bool(a) and a == b


def _parse_nat_mult_term(expr: str) -> tuple[int, str, int] | None:
    """Parse `k * v`, `k * v + c`, or `c + k * v` with integer `k >= 2` and `c >= 0`."""
    s = _strip_outer_parens(expr)
    m_plain = re.match(r"^(\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_plain and int(m_plain.group(1)) >= 2:
        return int(m_plain.group(1)), m_plain.group(2), 0
    m_plus_r = re.match(r"^(\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)$", s)
    if m_plus_r and int(m_plus_r.group(1)) >= 2:
        return int(m_plus_r.group(1)), m_plus_r.group(2), int(m_plus_r.group(3))
    m_plus_l = re.match(r"^(\d+)\s*\+\s*(\d+)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)$", s)
    if m_plus_l and int(m_plus_l.group(2)) >= 2:
        return int(m_plus_l.group(2)), m_plus_l.group(3), int(m_plus_l.group(1))
    return None


def _check_translation_contradiction(lhs: str, op: str, rhs: str) -> bool:
    """Detect `E + c op E` contradictions valid over ANY ordered ring/semiring (Nat, Int, Rat, Real)."""
    for a, b, flipped in ((lhs, rhs, False), (rhs, lhs, True)):
        eff_op = _FLIP_OP[op] if flipped else op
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
    """Solve difference-bound constraints `u - v <= w` (edge v -> u with weight w) via Bellman-Ford."""
    node_list = sorted(nodes)
    if not node_list or not edges:
        return False, {}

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


def _effective_lower_bound(bound: tuple[int, bool] | None) -> int | None:
    if bound is None:
        return None
    val, strict = bound
    return val + 1 if strict else val


def detect_vacuous_hypotheses_in_signature(signature: str) -> list[str]:
    """Detect syntactically vacuous or linearly unsatisfiable hypotheses in a Lean 4 signature."""
    findings: list[str] = []
    var_types, hyps, binder_flags = _extract_top_level_binders_and_hyps(signature)
    nat_vars = {v for v, t in var_types.items() if t in _NAT_TYPES}

    def _add(code: str) -> None:
        if code not in findings:
            findings.append(code)

    for bf in binder_flags:
        _add(bf)

    seen_pos: set[str] = set()
    seen_neg: set[str] = set()
    equalities: set[tuple[str, str]] = set()
    disequalities: set[tuple[str, str]] = set()
    diseq_vars: list[tuple[str, str]] = []
    deferred_nat_add_checks: list[tuple[str, str, str]] = []
    deferred_nat_scale_checks: list[tuple[int, str, int, str]] = []

    nodes: set[str] = {_ZERO_NODE}
    edges: list[tuple[str, str, int]] = []
    upper_const: dict[str, tuple[int, bool]] = {}
    lower_const: dict[str, tuple[int, bool]] = {}

    for nv in nat_vars:
        nodes.add(nv)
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
            neg_prime_arg = _extract_prime_arg(inner)
            if neg_prime_arg is not None and _INT_RE.match(neg_prime_arg) and _is_prime_int(int(neg_prime_arg)):
                _add("IMPOSSIBLE_NONPRIME_CONSTANT")
            rel_inner = _split_top_level_relation(inner)
            if rel_inner is not None and rel_inner[1] == "=" and rel_inner[0] == rel_inner[2]:
                _add("IRREFLEXIVE_SELF_COMPARISON")
            continue
        seen_pos.add(h)

        # 2. Prime constant / lower-bound constraints (`Nat.Prime p`, `p.Prime`, `(p).Prime`, `[Fact p.Prime]`)
        prime_arg = _extract_prime_arg(h)
        if prime_arg is not None:
            if _INT_RE.match(prime_arg):
                if not _is_prime_int(int(prime_arg)):
                    _add("IMPOSSIBLE_PRIME_CONSTANT")
            elif _IDENT_RE.match(prime_arg):
                nodes.add(prime_arg)
                nat_vars.add(prime_arg)
                edges.append((prime_arg, _ZERO_NODE, -2))
                prev_l = lower_const.get(prime_arg)
                if prev_l is None or 2 > _effective_lower_bound(prev_l):  # type: ignore[operator]
                    lower_const[prime_arg] = (2, False)
            continue

        # 3. Relational hypotheses
        rel = _split_top_level_relation(h)
        if rel is None:
            continue
        lhs, op, rhs = rel

        # Self-comparison irreflexivity (`n < n`, `n > n`, `n ≠ n`)
        if lhs == rhs and op in {"<", ">", "≠"}:
            _add("IRREFLEXIVE_SELF_COMPARISON")

        # Self-subtraction contradictions (`n - n > 0`, `n - n ≥ 1`, `n - n ≠ 0`)
        if _is_self_subtraction(lhs) and (
            (op == ">" and rhs == "0")
            or (op == "≥" and _INT_RE.match(rhs) and int(rhs) >= 1)
            or (op == "≠" and rhs == "0")
        ):
            _add("SELF_SUBTRACTION_CONTRADICTION")
        if _is_self_subtraction(rhs) and (
            (op == "<" and lhs == "0")
            or (op == "≤" and _INT_RE.match(lhs) and int(lhs) >= 1)
            or (op == "≠" and lhs == "0")
        ):
            _add("SELF_SUBTRACTION_CONTRADICTION")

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

        if op == "=":
            equalities.add((lhs, rhs))
            equalities.add((rhs, lhs))
        elif op == "≠":
            disequalities.add((lhs, rhs))
            disequalities.add((rhs, lhs))

        # Translation contradictions (`n + 1 = n`, `n + 1 ≤ n`, `n + 1 < n`)
        if _check_translation_contradiction(lhs, op, rhs):
            _add("TRANSLATION_CONTRADICTION")

        # Queue multi-variable Nat additive offset and scaling checks for post-bound evaluation
        deferred_nat_add_checks.append((lhs, op, rhs))
        for a_side, b_side, flipped in ((lhs, rhs, False), (rhs, lhs, True)):
            eff_op = _FLIP_OP[op] if flipped else op
            mt = _parse_nat_mult_term(a_side)
            if mt is not None and _IDENT_RE.match(b_side) and mt[1] == b_side:
                deferred_nat_scale_checks.append((mt[0], mt[1], mt[2], eff_op))

        # Nat positive-sum contradictions (`n + 1 = 0`, `n.succ = 0`, `n.succ ≤ 0`, `n + 2 ≤ 1`)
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

    # 3b. Evaluate multi-variable Nat additive offset contradictions (`a + b < a`, `a + b + 1 ≤ a`)
    for lhs, op, rhs in deferred_nat_add_checks:
        for a_side, b_side, flipped in ((lhs, rhs, False), (rhs, lhs, True)):
            eff_op = _FLIP_OP[op] if flipped else op
            if eff_op not in {"<", "≤", "="}:
                continue
            if not (_IDENT_RE.match(b_side) and b_side in nat_vars):
                continue
            terms = _flatten_add_terms(a_side)
            if len(terms) < 2 or b_side not in terms:
                continue
            # Remove one occurrence of b_side and verify all other terms are non-negative Nat terms
            rest = list(terms)
            rest.remove(b_side)
            all_nonneg = True
            guaranteed_pos = False
            for t in rest:
                tp = _strip_outer_parens(t)
                if _INT_RE.match(tp):
                    val = int(tp)
                    if val < 0:
                        all_nonneg = False
                    elif val >= 1:
                        guaranteed_pos = True
                elif _IDENT_RE.match(tp) and tp in nat_vars:
                    lb = _effective_lower_bound(lower_const.get(tp))
                    if lb is not None and lb >= 1:
                        guaranteed_pos = True
                elif tp.startswith(("Nat.succ ", "succ ")) or re.match(r"^[A-Za-z_][A-Za-z0-9_']*\.succ$", tp):
                    guaranteed_pos = True
                else:
                    all_nonneg = False
            if all_nonneg and (eff_op == "<" or (eff_op in {"≤", "="} and guaranteed_pos)):
                _add("NAT_POSITIVE_OFFSET_CONTRADICTION")

    # 3c. Evaluate multiplicative Nat scaling contradictions (`2 * n < n`, `2 * n + 1 ≤ n`, `2 * p ≤ p` with `p ≥ 1`)
    for k_coeff, var_name, c_const, eff_op in deferred_nat_scale_checks:
        if k_coeff < 2:
            continue
        is_nat_like = var_name in nat_vars or not var_types
        if not is_nat_like:
            continue
        if eff_op == "<":
            _add("NAT_SCALING_CONTRADICTION")
        elif eff_op in {"≤", "="}:
            if c_const >= 1:
                _add("NAT_SCALING_CONTRADICTION")
            else:
                lb = _effective_lower_bound(lower_const.get(var_name))
                if lb is not None and lb >= 1:
                    _add("NAT_SCALING_CONTRADICTION")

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
                "NAT_POSITIVE_OFFSET_CONTRADICTION",
                "NAT_SCALING_CONTRADICTION",
                "TRANSLATION_CONTRADICTION",
                "IRREFLEXIVE_SELF_COMPARISON",
            )
        )
        for f in findings
    ):
        _add("UNSAT_LINEAR_ORDER_CYCLE")

    if not has_cycle and pair_bounds:
        for u, v in diseq_vars:
            ub = pair_bounds.get((v, u))
            lb = pair_bounds.get((u, v))
            if ub is not None and lb is not None and ub <= 0 and lb <= 0:
                _add("ANTISYMMETRY_DISEQUALITY_CONFLICT")

    return findings


def classify_witness_backing(signature: str, proof: str, *, has_paired_pytest: bool = False) -> str:
    """Classify concrete witness / non-vacuity backing of a Lean declaration.

    Note: `omega` proves vacuous `False -> Q` goals automatically and is NOT counted as a constructive witness.
    """
    if re.search(r"_parameters\b|_witness\b|NonVacuity|tanik", signature + " " + proof, re.IGNORECASE):
        return "EXPLICIT_WITNESS_CLAUSE"
    if re.search(r"\b(?:decide|norm_num|rfl)\b", proof) and "∀" not in signature and "→" not in signature:
        return "GROUND_DECIDE_OR_NORM_NUM"
    if has_paired_pytest:
        return "PAIRED_B_PYTEST_CERTIFICATE"
    if "→" not in signature and not re.search(r"\([^)]*:\s*[^)]*(?:=|≤|≥|<|>|∣|Prime|Coprime)", signature):
        return "UNIVERSAL_UNCONDITIONAL"
    if re.search(r"\b(?:decide|norm_num|use\s+|exact\s+⟨)\b", proof):
        return "CONSTRUCTIVE_WITNESS_OR_ARITHMETIC"
    return "NEEDS_EXTERNAL_WITNESS"


def _load_yaml_claims(claims_dir: Path) -> dict[str, dict[str, Any]]:
    records: dict[str, dict[str, Any]] = {}
    if not claims_dir.is_dir():
        return records
    for fp in sorted(claims_dir.glob("*.yaml")):
        raw = fp.read_text(encoding="utf-8", errors="replace")
        parsed = yaml.safe_load(raw) if yaml is not None else parse_claim_yaml(raw)
        if isinstance(parsed, dict):
            records[str(parsed.get("kimlik") or parsed.get("id") or fp.stem)] = parsed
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


def audit_nonvacuity(kulliyat_root: Path, *, strict_witnesses: bool = False) -> dict[str, Any]:
    """Audit Lean 4 modules under any project root for vacuous hypotheses, soundness tokens, and witnesses."""
    root = Path(kulliyat_root)
    modules = _discover_lean_modules(root)

    claims_dir = root / "kayit" / "iddialar"
    if not claims_dir.is_dir():
        claims_dir = root / "claims"
    claims = _load_yaml_claims(claims_dir)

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
    total_lemmas = 0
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
            if blk["kind"] not in {"theorem", "lemma"}:
                continue
            if blk["kind"] == "theorem":
                total_theorems += 1
            else:
                total_lemmas += 1
            vac = detect_vacuous_hypotheses_in_signature(blk["signature"])
            if vac:
                vacuous_violations.append(
                    {
                        "module": mod_stem,
                        "kind": blk["kind"],
                        "theorem": blk["full_name"],
                        "reasons": vac,
                    }
                )
            if blk["kind"] != "theorem":
                continue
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

    declarations_scanned = total_theorems + total_lemmas
    unwitnessed_count = backing_counts.get("NEEDS_EXTERNAL_WITNESS", 0)
    soundness_ok = sorry_count == 0 and native_decide_count == 0 and not custom_axioms
    if len(modules) == 0 or declarations_scanned == 0 or vacuous_violations or not soundness_ok:
        status = "FAIL"
    elif strict_witnesses and unwitnessed_count > 0:
        status = "PENDING"
    else:
        status = "PASS"

    result: dict[str, Any] = {
        "schema": "nedeneden.nonvacuity.v0_3_2",
        "canonicalization": "RFC8785-CONSTRAINED-NO-FLOAT",
        "status": status,
        "modules_scanned": len(modules),
        "theorems_scanned": total_theorems,
        "lemmas_scanned": total_lemmas,
        "declarations_scanned": declarations_scanned,
        "vacuous_violations_count": len(vacuous_violations),
        "vacuous_violations": vacuous_violations,
        "soundness_hazards": {
            "sorry_count": sorry_count,
            "native_decide_count": native_decide_count,
            "custom_axiom_count": len(custom_axioms),
            "custom_axioms": custom_axioms,
        },
        "unwitnessed_count": unwitnessed_count,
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
    assert_no_floats(result)
    return result
