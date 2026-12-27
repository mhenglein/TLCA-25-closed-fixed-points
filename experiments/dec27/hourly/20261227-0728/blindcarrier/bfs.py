"""Bounded ordinary-beta audit of the delayed carrier.

This is a falsification probe, not a proof.  Names are alpha-renamed on
substitution.  The marked free variable ``a`` is checked at every residual
position for use as an application operator.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import count


@dataclass(frozen=True)
class V:
    name: str


@dataclass(frozen=True)
class L:
    name: str
    body: "Term"


@dataclass(frozen=True)
class A:
    fn: "Term"
    arg: "Term"


Term = V | L | A

_fresh_counter = count()


def free(t: Term) -> set[str]:
    if isinstance(t, V):
        return {t.name}
    if isinstance(t, L):
        return free(t.body) - {t.name}
    return free(t.fn) | free(t.arg)


def rename_bound(t: Term, old: str, new: str) -> Term:
    """Rename occurrences bound by the surrounding lambda named old."""
    if isinstance(t, V):
        return V(new if t.name == old else t.name)
    if isinstance(t, L):
        # A nested binder shadows the one being renamed.
        return t if t.name == old else L(t.name, rename_bound(t.body, old, new))
    return A(rename_bound(t.fn, old, new), rename_bound(t.arg, old, new))


def subst(t: Term, x: str, value: Term) -> Term:
    if isinstance(t, V):
        return value if t.name == x else t
    if isinstance(t, A):
        return A(subst(t.fn, x, value), subst(t.arg, x, value))
    if t.name == x:
        return t
    if t.name not in free(value):
        return L(t.name, subst(t.body, x, value))
    fresh = f"_{next(_fresh_counter)}"
    body = rename_bound(t.body, t.name, fresh)
    return L(fresh, subst(body, x, value))


def redexes(t: Term, path: tuple[int, ...] = ()) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    if isinstance(t, A):
        if isinstance(t.fn, L):
            out.append(path)
        out += redexes(t.fn, path + (0,))
        out += redexes(t.arg, path + (1,))
    elif isinstance(t, L):
        out += redexes(t.body, path + (0,))
    return out


def at(t: Term, p: tuple[int, ...]) -> Term:
    for i in p:
        t = t.body if isinstance(t, L) else (t.fn if i == 0 else t.arg)
    return t


def replace(t: Term, p: tuple[int, ...], u: Term) -> Term:
    if not p:
        return u
    i, rest = p[0], p[1:]
    if isinstance(t, L):
        assert i == 0
        return L(t.name, replace(t.body, rest, u))
    assert isinstance(t, A)
    return A(replace(t.fn, rest, u), t.arg) if i == 0 else A(t.fn, replace(t.arg, rest, u))


def contract(t: Term, p: tuple[int, ...]) -> Term:
    r = at(t, p)
    assert isinstance(r, A) and isinstance(r.fn, L)
    return replace(t, p, subst(r.fn.body, r.fn.name, r.arg))


def has_a_operator(t: Term, name: str = "a") -> bool:
    if isinstance(t, A):
        if isinstance(t.fn, V) and t.fn.name == name:
            return True
        return has_a_operator(t.fn, name) or has_a_operator(t.arg, name)
    return has_a_operator(t.body, name) if isinstance(t, L) else False


def root_kind(t: Term) -> str:
    if isinstance(t, V):
        return "var"
    if isinstance(t, L):
        return "lam"
    return "app"


def head_reducts(t: Term, limit: int = 80) -> list[Term]:
    """Follow root/left-spine contractions only, for the weak-head audit."""
    seen: list[Term] = []
    u = t
    for _ in range(limit):
        seen.append(u)
        # Find the first redex on the left spine, including the root.
        p: tuple[int, ...] = ()
        while isinstance(u, A) and not isinstance(u.fn, L):
            u = u.fn
            p += (0,)
        # Reconstructing after descending is awkward, so do a direct path
        # search against the original state.
        u = seen[-1]
        p = ()
        q = u
        while isinstance(q, A) and not isinstance(q.fn, L):
            p += (0,)
            q = q.fn
        if isinstance(q, A) and isinstance(q.fn, L):
            u = contract(u, p)
        else:
            break
    return seen


def mkz(H: Term) -> Term:
    # λz.λd.λs. (((z z) (H d)) s)
    return L("z", L("d", L("s", A(A(A(V("z"), V("z")), A(H, V("d"))), V("s")))))


def mkterm(H: Term, t: Term) -> Term:
    Z = mkz(H)
    return A(A(A(Z, Z), t), V("a"))


I = L("x", V("x"))
D = L("x", A(V("x"), V("x")))
K = L("x", L("y", V("x")))
OMEGA = A(D, D)


def audit(seed: Term, depth: int = 7) -> tuple[int, int, int]:
    todo = [(seed, 0)]
    seen: set[Term] = {seed}
    bad = 0
    lamps = 0
    while todo:
        u, d = todo.pop()
        if has_a_operator(u):
            bad += 1
            break
        if isinstance(u, L) or isinstance(u, V):
            lamps += 1
        if d == depth:
            continue
        for p in redexes(u):
            v = contract(u, p)
            if v not in seen:
                seen.add(v)
                todo.append((v, d + 1))
    return len(seen), bad, lamps


if __name__ == "__main__":
    for h in (I, D, K, OMEGA, L("q", A(V("q"), V("q")))):
        for t in (I, D, K, OMEGA):
            n, bad, lamps = audit(mkterm(h, t), depth=7)
            assert not bad, (h, t)
            print(root_kind(h), root_kind(t), "states", n, "a-operator", bad, "root non-app", lamps)
