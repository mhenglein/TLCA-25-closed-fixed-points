"""Small named-term sanity check for the root-active-host caveat.

This is a generic lambda-calculus control, not an instance of LB v2.
It checks the shape of an erasing root-active host and a linear outer
hole which is supplied by a duplicator.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class V:
    name: str


@dataclass(frozen=True)
class L:
    name: str
    body: object


@dataclass(frozen=True)
class A:
    fn: object
    arg: object


def app(*xs):
    out = xs[0]
    for x in xs[1:]:
        out = A(out, x)
    return out


def subst(term, name, value):
    if isinstance(term, V):
        return value if term.name == name else term
    if isinstance(term, A):
        return A(subst(term.fn, name, value), subst(term.arg, name, value))
    if isinstance(term, L):
        if term.name == name:
            return term
        return L(term.name, subst(term.body, name, value))
    raise TypeError(term)


def one_root_step(term):
    if isinstance(term, A) and isinstance(term.fn, L):
        return subst(term.fn.body, term.fn.name, term.arg)
    return None


def head(term):
    while isinstance(term, A):
        term = term.fn
    return term


def has_free_var_operator(term, target="b", bound=()):
    if isinstance(term, A):
        f = head(term.fn)
        if isinstance(f, V) and f.name == target and f.name not in bound:
            return True
        return has_free_var_operator(term.fn, target, bound) or has_free_var_operator(term.arg, target, bound)
    if isinstance(term, L):
        return has_free_var_operator(term.body, target, bound + (term.name,))
    return False


def main():
    x = V("x")
    delta = L("u", app(V("u"), V("u")))
    omega = app(delta, delta)
    # W stands for a marked paid field. It is deliberately just a closed
    # zero-headed application for this shape test.
    W = app(omega, L("h", V("h")))
    # R is open in b only as an operand, never as an operator. Its root
    # contraction erases W and reaches Ω, so R is root-active.
    R = app(L("z", omega), app(W, V("b")))
    assert not has_free_var_operator(R)
    R_after_root = one_root_step(R)
    assert R_after_root == omega
    # A single outer occurrence of a is enough to wrap R by a duplicator.
    D = L("q", app(V("q"), V("q")))
    # Close b only after the linear a substitution. This keeps the test an
    # ordinary closed lambda term while R itself is still open during the
    # no-free-variable-operator check.
    I = L("i", V("i"))
    RI = subst(R, "b", I)
    C = app(L("b", app(L("a", app(V("a"), R)), D)), I)
    C = one_root_step(C)
    after_outer = one_root_step(C)
    after_duplicate = one_root_step(after_outer)
    assert after_outer == app(D, RI)
    assert after_duplicate == app(RI, RI)
    print("generic linear-hole control: R -> Ω, (λa.a R) D -> R R")
    print("R has no free-variable operator, while R R is a display")


if __name__ == "__main__":
    main()
