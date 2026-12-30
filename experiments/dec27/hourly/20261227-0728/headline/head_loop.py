"""A root-loop whose persistent operand is beta-equivalent to a constant.

This is the targeted follow-up to parked.py.  The weak-head path loops at
the operator forever while preserving a free z occurrence in the operand.
An independent non-head contraction erases z and yields the same endpoint for
all fillings.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parked import A, L, V, Term, I, at, contract, count_free, pretty


def app(f: Term, x: Term) -> Term:
    return A(f, x)


# Y = lambda f.(lambda x.f (x x))(lambda x.f (x x))
Y = L(
    app(
        L(app(V(1), app(V(0), V(0)))),
        L(app(V(1), app(V(0), V(0)))),
    )
)

# F = lambda r.lambda a.r a, R = Y F.
F = L(L(app(V(1), V(0))))
R = app(Y, F)


def q(z: Term) -> Term:
    # (lambda x.I) z, which contracts to I without inspecting z.
    return app(L(I), z)


def G(z: Term) -> Term:
    return app(R, q(z))


def weak_head_cycle(term: Term) -> Term:
    # Once Y F has made its first unfold, the residual root loop is
    # R1 q -> (F R1) q -> (lambda a.R1 a) q -> R1 q.
    term = contract(term, (0,))
    term = contract(term, (0,))
    term = contract(term, ())
    return term


def check() -> None:
    z = V("z")
    g = G(z)
    assert count_free(g, "z") == 1
    # The first four contractions unfold Y once and reach R1 q.
    g = contract(g, (0,))
    g = contract(g, (0,))
    g = contract(g, (0,))
    g = contract(g, ())
    for _ in range(8):
        g2 = weak_head_cycle(g)
        assert g2 == g
        assert count_free(g2, "z") == 1
        # The operand is never visited by the weak-head cycle.
        assert at(g2, (1, 1)) == z
        g = g2

    # A non-head contraction at the argument erases z.
    erased = contract(G(z), (1,))
    assert erased == app(R, I)
    assert count_free(erased, "z") == 0

    # Distinct fillings have the same beta endpoint.
    ga = G(V("a"))
    gb = G(V("b"))
    assert contract(ga, (1,)) == erased
    assert contract(gb, (1,)) == erased

    # The closed operator lambda z.G(z) therefore maps every input to [R I].
    print("weak-head cycles=8, persistent z copies=1, non-head endpoint=R I")
    print("G(a) =beta R I =beta G(b), while z survives every weak-head cycle")


if __name__ == "__main__":
    check()
