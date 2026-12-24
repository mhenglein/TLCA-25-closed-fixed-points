"""Two-driver controls for route-c-triangular.md. Pure beta on finite terms."""
from itertools import product

import beta
import reference
from feedback_rows import apply, contract
from trace_width import I, K

J = beta.parse("λa b.a b")
W = beta.parse("λs q.q (λa b.a b) s")
R = beta.parse("λt a q.q (λa b.a b) t a")
L = beta.parse("λa b.b (λp q r.q (λx.x)) (λz.a)")


def encode(op):
    def go(t, depth):
        if isinstance(t, int):
            return t
        if beta.lam(t):
            return (go(t[0], depth+1),)
        return apply(depth, *(go(u, depth) for u in t))
    return (go(op, 0),)


def halves(tag, f, k):
    d = (((apply(0, apply(2, 2, tag, W, encode(f))),),),)
    b = (((apply(0, apply(2, 2, tag, R, encode(k)), apply(2, d, I, L)),),),)
    return d, b


def packet(*args):
    return ((apply(0, *(beta.lift(u, 2) for u in args)),),)


def nf(t, engine, scope=0):
    # Only for terminating local identities. Surround free names with binders.
    for _ in range(scope):
        t = (t,)
    for _ in range(160):
        step = next(engine(t), None)
        if step is None:
            for _ in range(scope):
                t = t[0]
            return t
        t = step[1]
    raise AssertionError("normalization fuel")


def mixed():
    total = 0
    for engine in beta.steps, reference.steps:
        # Force two arbitrary open data inputs even when the first is discarded.
        assert nf(apply(L, 0, (L, 1)), engine, 2) == 1
        # A tempting projection instead discards the wanted value.
        snd = beta.parse("λa b.b")
        assert nf(apply(snd, 0, (snd, 1)), engine, 2) != 1
        all_marks = set()
        for tag in (I, K, J, W):
            f = beta.parse("λx.λc.c x x")
            k = beta.parse("λt a.λc.c a t a")
            d, b = halves(tag, f, k)
            left = lambda u: apply(u, tag, W, encode(f))
            right = lambda u: apply(u, tag, R, encode(k))
            take = lambda u: apply(u, I, L)
            dd, bd, bb = (d, d), (b, d), (b, b)
            for redex in (dd, bd, bb):
                assert [p for p, _ in engine(redex)] == [()]
                assert redex not in all_marks
                all_marks.add(redex)
            assert contract(engine, dd) == packet(left(dd))
            assert contract(engine, bd) == packet(right(dd), take(dd))
            assert contract(engine, bb) == packet(right(bb), take(bd))
            # The second child of BD reads A independently of the first.
            bridge = packet(right(packet(0)), take(packet(1)))
            assert nf(take(bridge), engine, 2) == 1
            for t, a in product((0, 1, (0, 1)), repeat=2):
                new_t = nf(apply(k, t, a), engine, 2)
                new_a = nf((f, a), engine, 2)
                assert nf(right(packet(t, a)), engine, 2) == new_t
                assert nf(left(packet(a)), engine, 2) == new_a
                # Permit early steps under both binders, on either branch.
                p = packet(right(packet(t, a)), take(bridge))
                wrapped = ((p,),)
                for _, v in engine(wrapped):
                    assert nf(v, engine) == ((packet(new_t, 1),),)
                    total += 1
    print(total, "early steps under binders, 12 disjoint markers per reducer")


def reset():
    pair = beta.parse("λx y p.p x y")
    snd = beta.parse("λx y.y")
    reset_to = beta.parse("λa t p.p a (t (λx y.y))")
    # A reset on pairs is not an eta expansion on arbitrary inputs.
    for engine in beta.steps, reference.steps:
        reset0 = apply(reset_to, (0, K), 0)
        assert nf(reset0, engine, 1) != 0
        for a, t in product((0, 1, I, K), repeat=2):
            q = apply(pair, a, t)
            assert nf(apply(reset_to, (q, K), q), engine, 2) == nf(q, engine, 2)
            assert nf(apply(reset_to, a, 0, snd), engine, 2) == (0, snd)
    print("pair reset only on image, with both reducers")


def triangular():
    # Finite functions on pairs. Allow every dependence on the first input.
    count = different = 0
    for f in product(range(2), repeat=2):
        for h in product(range(2), repeat=4):
            def step(u):
                x, y = u
                return f[x], h[2*x+y]
            for z in product(range(2), repeat=2):
                run = [z]
                for _ in range(8):
                    run.append(step(run[-1]))
                for depth in range(1, 8):
                    start = 8-depth
                    v = w = run[start]
                    for i in range(start, 8):
                        v = step((run[i][0], v[1]))
                        w = step((run[start][0], w[1]))
                    assert v == run[-1]
                    different += w != v
                    count += 1
    assert different > 0
    print(count, "depth tests,", different, "fail if the base is held constant")


if __name__ == "__main__":
    mixed()
    reset()
    triangular()
