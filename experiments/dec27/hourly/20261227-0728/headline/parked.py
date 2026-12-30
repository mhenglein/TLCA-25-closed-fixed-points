"""A finite control for a parked root-active input.

Terms use de Bruijn indices for bound variables and strings for free names.
The point is local.  The outer weak-head redex erases a carrier that can be
reduced internally to duplicate arbitrarily many copies of the input.
"""

from dataclasses import dataclass
from typing import Union


@dataclass(frozen=True)
class V:
    value: Union[int, str]


@dataclass(frozen=True)
class L:
    body: "Term"


@dataclass(frozen=True)
class A:
    fn: "Term"
    arg: "Term"


Term = Union[V, L, A]


def shift(term: Term, by: int, cutoff: int = 0) -> Term:
    if isinstance(term, V):
        if isinstance(term.value, int) and term.value >= cutoff:
            return V(term.value + by)
        return term
    if isinstance(term, L):
        return L(shift(term.body, by, cutoff + 1))
    return A(shift(term.fn, by, cutoff), shift(term.arg, by, cutoff))


def subst(term: Term, value: Term, depth: int = 0) -> Term:
    if isinstance(term, V):
        if not isinstance(term.value, int):
            return term
        if term.value == depth:
            return shift(value, depth)
        if term.value > depth:
            return V(term.value - 1)
        return term
    if isinstance(term, L):
        return L(subst(term.body, value, depth + 1))
    return A(subst(term.fn, value, depth), subst(term.arg, value, depth))


def is_redex(term: Term) -> bool:
    return isinstance(term, A) and isinstance(term.fn, L)


def at(term: Term, path: tuple[int, ...]) -> Term:
    for branch in path:
        if isinstance(term, L):
            assert branch == 0
            term = term.body
        else:
            assert isinstance(term, A)
            term = term.fn if branch == 0 else term.arg
    return term


def replace(term: Term, path: tuple[int, ...], new: Term) -> Term:
    if not path:
        return new
    branch, rest = path[0], path[1:]
    if isinstance(term, L):
        assert branch == 0
        return L(replace(term.body, rest, new))
    assert isinstance(term, A)
    if branch == 0:
        return A(replace(term.fn, rest, new), term.arg)
    return A(term.fn, replace(term.arg, rest, new))


def contract(term: Term, path: tuple[int, ...]) -> Term:
    redex = at(term, path)
    assert is_redex(redex), (path, redex)
    assert isinstance(redex, A) and isinstance(redex.fn, L)
    return replace(term, path, subst(redex.fn.body, redex.arg))


def count_free(term: Term, name: str) -> int:
    if isinstance(term, V):
        return int(term.value == name)
    if isinstance(term, L):
        return count_free(term.body, name)
    return count_free(term.fn, name) + count_free(term.arg, name)


def pretty(term: Term) -> str:
    if isinstance(term, V):
        return str(term.value)
    if isinstance(term, L):
        return f"(λ.{pretty(term.body)})"
    return f"({pretty(term.fn)} {pretty(term.arg)})"


I = L(V(0))
K = L(L(V(1)))
D = L(A(V(0), V(0)))
OMEGA = A(D, D)


def carrier(t: Term, depth: int) -> Term:
    result = A(OMEGA, t)
    for _ in range(depth):
        result = A(D, result)
    return result


def parked(t: Term, depth: int) -> Term:
    # Head redex erases the entire carrier.  Internal reductions can still
    # duplicate every occurrence of t before that redex is chosen.
    return A(L(OMEGA), carrier(t, depth))


def expand_one(term: Term, path: tuple[int, ...]) -> Term:
    before = at(term, path)
    assert is_redex(before)
    after = contract(term, path)
    return after


def duplicate_all(term: Term, depth: int) -> Term:
    """Expand each D carrier layer, returning 2^depth parked copies of t."""
    result = term
    # The outer eraser is at (), its operand is at (1,).  Expand the first
    # remaining D on the left spine, then all newly created D copies.
    pending = [(1,)]
    for _ in range(depth):
        next_pending = []
        for path in pending:
            redex = at(result, path)
            assert is_redex(redex), (path, pretty(result))
            result = contract(result, path)
            # The replacement has two copies at the same path's children.
            next_pending.extend([path + (0,), path + (1,)])
        pending = next_pending
    return result


def check(depth: int) -> None:
    left = parked(V("a"), depth)
    right = parked(V("b"), depth)
    # A deterministic weak-head step erases all input-bearing material.
    assert contract(left, ()) == OMEGA
    assert contract(right, ()) == OMEGA
    # Before taking that head step, internal duplication can manufacture
    # exactly 2^depth copies while all remain outside the head path.
    expanded = duplicate_all(left, depth)
    assert count_free(expanded, "a") == 2**depth
    assert at(expanded, ()) .fn == L(OMEGA)
    # The same input is still present in every carrier copy and can be erased
    # together by the original head step.
    assert contract(expanded, ()) == OMEGA


if __name__ == "__main__":
    for depth in range(7):
        check(depth)
        print(f"depth={depth} parked copies={2**depth}")
    print("H(t) = (λz.Ω) D^n(Ω t) is root-active, H(a)=βH(b)=Ω, and the head path never reads t")
