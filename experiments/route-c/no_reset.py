"""Controls for route-c-no-reset.md. The finite sentinel here is not the printer."""
from collections import deque

import beta
import reference
from feedback_rows import apply
from trace_width import I, K, OMEGA

L = beta.parse("λa b.b")
W = 0  # free bottom
P = 1  # free receiver


def seal(r, value):
    return apply(OMEGA, r, value)


def box(a, value):
    return (apply(0, beta.lift(a, 1), seal(0, beta.lift(value, 1))),)


def payload(n):
    v = W
    for _ in range(n):
        v = (0, beta.lift(v, 1)),
        v = seal(L, v)
    return (0, beta.lift(v, 1)),


def reduce_finite(t):
    # Ignore Omega loops. The finite examples have no other divergence.
    for _ in range(90):
        v = next((v for _, v in beta.steps(t) if v != t), None)
        if v is None:
            return t
        t = v
    raise AssertionError("normalization fuel")


def check(t, value, depth=0):
    """Check all free W occurrences in the finite reductions below."""
    if isinstance(t, int):
        assert t != depth
        return
    if beta.app(t) and beta.app(t[0]) and t[0][0] == OMEGA:
        r = t[0][1]
        if t[1] == beta.lift(value, depth):
            # In these small tests an exposed receiver is already a binder
            # or reduces to one. The consumer case below allows free p.
            assert beta.lam(reduce_finite(r))
            check(r, value, depth)
            return
    if beta.app(t) and beta.app(t[0]) and beta.app(t[1]):
        op, arg = t
        if beta.app(arg[0]) and arg[0][0] == OMEGA and arg[1] == beta.lift(value, depth):
            r, s = op[0], arg[0][1]
            if reduce_finite(r) == reduce_finite(s):
                check(op, value, depth)
                check(s, value, depth)
                return
    for child in t:
        check(child, value, depth + beta.lam(t))


def test_runs():
    sels = [I, K, L, P, (I, P), (I, L), beta.parse("λa b.b b"),
            beta.parse("λa b.a b"), beta.parse("λa b.λr.r b b")]
    hits = total = 0
    for n in range(4):
        v = payload(n)
        t = box(I, v)
        wanted = seal(P, v)
        starts = [(t, r) for r in sels]
        # An application under a binder, including substituting the selector.
        starts += [(((beta.lift(t, 1), 0),), r) for r in (P, L)]
        starts += [((t, L), P), (t, (t, K)), (t, (t, L))]
        seen = set(starts)
        todo = deque(starts)
        while todo:
            u = todo.popleft()
            assert u != wanted
            check(u, v)
            hits += u == seal(L, v)
            a = dict(beta.steps(u))
            b = {p[2:]: w[0][0] for p, w in reference.steps(((u,),))}
            assert a == b
            total += len(a)
            for w in a.values():
                if w not in seen:
                    assert len(seen) < 400
                    seen.add(w)
                    todo.append(w)
    assert hits == 4
    print(total, "single steps, both reducers, successful L extractions", hits)


def formulas():
    # Normal stand-in for J and a duplicating F. Test the open transition
    # identities without assuming the toy B has a unique fixed point.
    f = beta.parse("λx p.p x x")
    j = beta.parse("λx r.r x")
    g = (box((f, (0, K)), (j, (0, L))),)
    for engine in beta.steps, reference.steps:
        def run(t, count):
            for _ in range(count):
                # Pick the leftmost proper redex, skipping the Omega self loop.
                t = next(v[0][0] for _, v in engine(((t,),)) if v[0][0] != t)
            return t
        assert run(apply(g, 0, K), 4) == (f, (0, K))
        assert run(apply(g, 0, L), 4) == seal(L, (j, (0, L)))
        assert run((g, 0), 1) == box((f, (0, K)), (j, (0, L)))
        assert run(apply(box(I, W), P), 1) == apply(P, I, seal(P, W))
    print("both projections, transition and exposed receiver checked")


if __name__ == "__main__":
    formulas()
    test_runs()
