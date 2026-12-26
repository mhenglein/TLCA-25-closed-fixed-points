#!/usr/bin/env python3
"""Independent bounded checker for the two tag grammars in redexes-13.

This file deliberately does not import the census implementation.  It uses a
small named-term AST, its own capture-avoiding beta reducer, and bounded
generation of the grammar clauses in notes/redexes-13.md §5.  The checker is a
bounded sanity check.  It is not a proof of closure for the unbounded grammars.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import count
from typing import Iterable, Iterator, Optional, Union


@dataclass(frozen=True)
class V:
    name: str


@dataclass(frozen=True)
class A:
    left: "Term"
    right: "Term"


@dataclass(frozen=True)
class L:
    name: str
    body: "Term"


Term = Union[V, A, L]


_names = count()


def fresh(prefix: str) -> str:
    return f"{prefix}{next(_names)}"


def app(*terms: Term) -> Term:
    assert terms
    out = terms[0]
    for term in terms[1:]:
        out = A(out, term)
    return out


def free(t: Term, bound: frozenset[str] = frozenset()) -> set[str]:
    if isinstance(t, V):
        return set() if t.name in bound else {t.name}
    if isinstance(t, A):
        return free(t.left, bound) | free(t.right, bound)
    return free(t.body, bound | {t.name})


def rename(t: Term, old: str, new: str, bound: frozenset[str] = frozenset()) -> Term:
    if isinstance(t, V):
        return V(new if t.name == old and t.name not in bound else t.name)
    if isinstance(t, A):
        return A(rename(t.left, old, new, bound), rename(t.right, old, new, bound))
    if t.name == old:
        return t
    return L(t.name, rename(t.body, old, new, bound | {t.name}))


def subst(t: Term, x: str, value: Term) -> Term:
    """Capture-avoiding substitution [value/x]."""
    if isinstance(t, V):
        return value if t.name == x else t
    if isinstance(t, A):
        return A(subst(t.left, x, value), subst(t.right, x, value))
    if t.name == x:
        return t
    if t.name not in free(value):
        return L(t.name, subst(t.body, x, value))
    new = fresh("r")
    body = rename(t.body, t.name, new)
    return L(new, subst(body, x, value))


def reductions(t: Term) -> Iterator[Term]:
    """All one-step beta reducts, including under binders."""
    if isinstance(t, V):
        return
    if isinstance(t, L):
        yield from (L(t.name, r) for r in reductions(t.body))
        return
    if isinstance(t.left, L):
        yield subst(t.left.body, t.left.name, t.right)
    yield from (A(r, t.right) for r in reductions(t.left))
    yield from (A(t.left, r) for r in reductions(t.right))


def key(t: Term, free_name: Optional[str] = None, env: tuple[str, ...] = ()):
    """Alpha-invariant key.  One designated free variable may be renamed to v."""
    if isinstance(t, V):
        if t.name in env:
            return ("b", env.index(t.name))
        return ("f", "v" if free_name is not None and t.name == free_name else t.name)
    if isinstance(t, A):
        return ("a", key(t.left, free_name, env), key(t.right, free_name, env))
    return ("l", key(t.body, free_name, (t.name,) + env))


def size(t: Term) -> int:
    if isinstance(t, V):
        return 1
    if isinstance(t, A):
        return 1 + size(t.left) + size(t.right)
    return 1 + size(t.body)


def pretty(t: Term) -> str:
    if isinstance(t, V):
        return t.name
    if isinstance(t, L):
        return f"(λ{t.name}.{pretty(t.body)})"
    return f"({pretty(t.left)} {pretty(t.right)})"


DELTA = L("x", A(V("x"), V("x")))


def constants(case: int) -> tuple[Term, Term]:
    if case == 3:
        b = L("x", L("y", L("z", app(V("x"), V("x"), V("y")))))
    else:
        b = L("x", L("y", app(V("x"), V("x"), L("z", V("y")))))
    return app(DELTA, b), b


class Grammar:
    """Bounded generator for R, C, D and G(v) in one of the two cases."""

    def __init__(self, case: int, depth: int = 3, max_size: int = 80):
        if case not in (3, 4):
            raise ValueError(case)
        self.case = case
        self.depth = depth
        self.max_size = max_size
        self.f, self.b = constants(case)

    def keep(self, terms: Iterable[Term]) -> set[Term]:
        return {t for t in terms if size(t) <= self.max_size}

    @lru_cache(maxsize=None)
    def rs(self, depth: int) -> frozenset[Term]:
        out = {self.f, A(self.b, self.b)}
        if depth > 0:
            y = fresh("y")
            out |= {L(y, c) for c in self.cs_for(depth - 1, V(y))}
        return frozenset(self.keep(out))

    def cs_for(self, depth: int, hole: Term) -> set[Term]:
        out = {A(r, hole) for r in self.rs(depth)}
        if self.case == 3 and depth > 0:
            z = fresh("z")
            out |= {L(z, c) for c in self.cs_for(depth - 1, hole)}
        if self.case == 4:
            # The grammar permits any finite lambda prefix.  Depth bounds it.
            for k in range(1, depth + 1):
                names = [fresh("z") for _ in range(k)]
                body = hole
                for name in reversed(names):
                    body = L(name, body)
                out |= {A(r, body) for r in self.rs(depth)}
        return self.keep(out)

    @lru_cache(maxsize=None)
    def ds(self, depth: int) -> frozenset[Term]:
        out: set[Term] = set()
        if depth >= 0:
            d = fresh("d")
            q = fresh("q")
            body = app(V(d), V(d), V(q))
            out |= {L(d, L(q, c)) for c in self.cs_for(depth, body)}
        return frozenset(self.keep(out))

    def gs_for(self, depth: int, variable: str) -> set[Term]:
        out: set[Term] = set()
        for d in self.ds(depth):
            for e in self.ds(depth):
                out.add(app(d, e, V(variable)))
        if depth > 0:
            q = fresh("q")
            for g in self.gs_for(depth - 1, q):
                for c in self.cs_for(depth - 1, g):
                    out.add(app(L(q, c), V(variable)))
            for g in self.gs_for(depth - 1, variable):
                out |= {c for c in self.cs_for(depth - 1, g)}
        return self.keep(out)

    def r_terms(self) -> set[Term]:
        return set(self.rs(self.depth))

    def d_terms(self) -> set[Term]:
        return set(self.ds(self.depth))

    def g_terms(self) -> set[Term]:
        return self.gs_for(self.depth, "v")


def same(t: Term, u: Term) -> bool:
    return key(t) == key(u)


def strip_lambda_prefix(t: Term) -> tuple[list[str], Term]:
    names: list[str] = []
    while isinstance(t, L):
        names.append(t.name)
        t = t.body
    return names, t


def context_holes(t: Term, case: int, fuel: int, g: Grammar) -> list[Term]:
    """Return holes h for which t is a bounded C[h]."""
    if fuel < 0:
        return []
    out: list[Term] = []
    if isinstance(t, A) and _is_r(g, t.left, fuel - 1):
        if case == 3:
            out.append(t.right)
        else:
            binders, body = strip_lambda_prefix(t.right)
            if all(b not in free(body) for b in binders):
                out.append(body)
    if case == 3 and isinstance(t, L):
        out.extend(context_holes(t.body, case, fuel - 1, g))
    return out


def _is_context(g: Grammar, t: Term, hole: Term, fuel: int) -> bool:
    if fuel < 0:
        return False
    if isinstance(t, A) and _is_r(g, t.left, fuel - 1):
        if g.case == 3:
            return same(t.right, hole)
        binders, body = strip_lambda_prefix(t.right)
        return same(body, hole) and all(b not in free(hole) for b in binders)
    if g.case == 3 and isinstance(t, L):
        return t.name not in free(hole) and _is_context(g, t.body, hole, fuel - 1)
    return False


def _is_r(g: Grammar, t: Term, fuel: int) -> bool:
    if fuel < 0:
        return False
    if same(t, g.f) or same(t, A(g.b, g.b)):
        return True
    if isinstance(t, L):
        return _is_context(g, t.body, V(t.name), fuel - 1)
    return False


def _is_d(g: Grammar, t: Term, fuel: int) -> bool:
    if fuel < 0 or not isinstance(t, L) or not isinstance(t.body, L):
        return False
    d, q = t.name, t.body.name
    hole = app(V(d), V(d), V(q))
    return _is_context(g, t.body.body, hole, fuel - 1)


def _is_g(g: Grammar, t: Term, variable: str, fuel: int) -> bool:
    if fuel < 0:
        return False
    if isinstance(t, A) and isinstance(t.right, V) and t.right.name == variable:
        if isinstance(t.left, A) and _is_d(g, t.left.left, fuel - 1) and _is_d(g, t.left.right, fuel - 1):
            return True
        if isinstance(t.left, L) and t.left.name != variable:
            q = t.left.name
            for hole in context_holes(t.left.body, g.case, fuel - 1, g):
                if _is_g(g, hole, q, fuel - 1):
                    return True
    for hole in context_holes(t, g.case, fuel - 1, g):
        if _is_g(g, hole, variable, fuel - 1):
            return True
    return False


def grammar_member(g: Grammar, name: str, t: Term, fuel: int = 10) -> bool:
    if name == "R":
        return _is_r(g, t, fuel)
    if name == "D":
        return _is_d(g, t, fuel)
    if name == "G":
        return _is_g(g, t, "v", fuel)
    raise ValueError(name)


def count_subterms(t: Term, target_key) -> int:
    """Count target occurrences at every AST position, not just the root."""
    here = int(key(t) == target_key)
    if isinstance(t, A):
        return here + count_subterms(t.left, target_key) + count_subterms(t.right, target_key)
    if isinstance(t, L):
        return here + count_subterms(t.body, target_key)
    return here


def check_case(case: int, depth: int, max_size: int) -> dict[str, object]:
    grammar = Grammar(case, depth, max_size)
    rs, ds, gs = grammar.r_terms(), grammar.d_terms(), grammar.g_terms()

    def closed(t: Term) -> bool:
        return not free(t)

    failures: list[str] = []
    for name, terms in (("R", rs), ("D", ds), ("G", gs)):
        for t in terms:
            if not grammar_member(grammar, name, t, fuel=10):
                failures.append(f"{name} source rejected: {pretty(t)}")
            if name != "G" and not closed(t):
                failures.append(f"{name} not closed: {pretty(t)}")
            if name == "G" and free(t) != {"v"}:
                failures.append(f"G free vars {free(t)}: {pretty(t)}")
            for red in reductions(t):
                if not grammar_member(grammar, name, red, fuel=10):
                    failures.append(f"{name} closure miss: {pretty(t)} -> {pretty(red)}")
                    if len(failures) >= 8:
                        break
            if len(failures) >= 8:
                break
        if len(failures) >= 8:
            break

    # Independent Ω test.  Ω is the exact delta-delta term, modulo alpha.
    omega = A(DELTA, DELTA)
    omega_k = key(omega)
    all_terms = (*rs, *ds, *gs)
    # Scan every subterm of every generated R, D and G(v), including the
    # operator and body positions.  A root-only check would miss an Ω nested
    # in a context or in a D body.
    omega_members = sum(bool(count_subterms(t, omega_k)) for t in all_terms)
    omega_subterms = sum(count_subterms(t, omega_k) for t in all_terms)
    return {
        "case": case,
        "depth": depth,
        "max_size": max_size,
        "R": len(rs),
        "D": len(ds),
        "G": len(gs),
        "max_R": max(map(size, rs), default=0),
        "max_D": max(map(size, ds), default=0),
        "max_G": max(map(size, gs), default=0),
        "parser_fuel": 10,
        "omega_members": omega_members,
        "omega_subterms": omega_subterms,
        "failures": failures,
    }


def main() -> None:
    reports = [check_case(case, depth=2, max_size=80) for case in (3, 4)]
    for report in reports:
        print(report)
        if report["failures"]:
            raise SystemExit(1)
        if report["omega_members"]:
            raise SystemExit("Ω unexpectedly generated")
    print("PASS: bounded independent grammar, closure, free-variable and Ω checks")


if __name__ == "__main__":
    main()
