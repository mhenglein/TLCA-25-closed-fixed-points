"""Literal beta checks for the selector construction in §§9–10.

The finite program repeats one certified choice in each row. It uses no
enumeration or decision procedure. The full coverage proof is on paper.
Run with python3 -B experiments/overnight-coupled-r2/row_tests.py.
"""
from check import (ap, counts, fields, fst, head_path, i, ident, k, k2, lam,
                   normal, pair, parse, probes, shift, snd, spine, step, succ,
                   theta, wh, zero)


def build():
    # An index t protects the dispatcher. The occurrences of w are operands.
    def anchor(proj):
        return f"(t {ident} {ident} (λr u.u u (r r {ident}) {proj}) w {theta})"
    b, c = anchor(fst), anchor(snd)

    def row(proj, left, right):
        p = f"(λd.d {left} {right})"
        arg = f"(λm.t {ident} {ident} w w {ident} {p} {proj})"
        return f"(t {ident} {ident} {theta} {theta} {arg})"

    def label(s, left, right):
        e, e0 = f"(λd.d {left} {right})", f"(λd.d {b} {c})"
        f = f"(λf g t y z.f f g t (a {e}) ((f f g {s} y (g f g {s})) z))"
        g = f"(λf g t.(f f g {s} (a {e0}) (g f g {s})) (g f g t))"
        return f"(λa.q {f} {f} {g} {zero} (a x) (q {g} {f} {g} {zero}))"
    left = label(succ, row(fst, "m", c), c)
    right = label("(λh j.t h (h j))", b, row(snd, b, "m"))
    w = parse(f"λw q x p.p {left} {right}")
    assert normal(w)
    return w


def after(t, n):
    for _ in range(n):
        t = step(t)
    return t


def inspect_lists(w):
    f = ap(w, w, i)
    u = parse(theta)
    s = ap(u, u, f)
    labels = fields(s)
    assert labels == fields(ap(f, s))
    for side, outer in enumerate(labels):
        # At every level inspect the root print and its tail partner.
        stage = outer[0]
        for depth in range(3):
            opened = after(stage, 5 + int(depth == 0))
            _, args = spine(opened)
            assert args[3][0] == 0
            root = args[3][1]
            tail = after(args[4][1], 3 + int(depth == 0))
            partner = spine(tail[0])[1][3][1]
            for entry in (root, partner):
                ends = fields(entry)
                other = 1 - side
                path = list(head_path(ends[other], 60))
                assert path[-1] == labels[other]
                assert all(v[1] in (u, (k, k2)[other], labels[1]) for v in path[:-1])
                counts["protected fields"] += 1
            # The root supplies a real fixed point in the prescribed row.
            # Drop the index gate through the first literal Turing stop.
            data = fields(root)
            m = data[side]
            core = next(v for v in head_path(m, 60) if v[0] == ap(u, u))
            data[side] = core
            assert wh(m) == fields(ap(f, pair(*data)))[side]
            counts["row unfoldings"] += 1
            stage = args[4][0]


def simultaneous(w):
    # Extract (lambda q x. L_i^q(W,x)) from W W. Strip only the pair binder.
    head, labs = spine(wh(ap(w, w))[0][0][0])
    assert head == 0 and len(labs) == 2
    labels = [((shift(l, -1, 1),),) for l in labs]
    # r,s,t,q in de Bruijn order, with q the innermost gate.
    x = pair(ap(0, 3, 3, 2, 1, 0), ap(0, 2, 3, 2, 1, 0))
    halves = [((((after(ap(l, 0, x), 2),),),),) for l in labels]
    assert all(map(normal, halves))
    pending = [set(), set()]
    for tag in (i, k, k2):
        z = [ap(i, d, *halves, tag, i) for d in halves]
        assert z[0] != z[1]
        out = fields(ap(w, w, i, pair(*z)))
        for side, point in enumerate(z):
            path = list(head_path(point, 6))
            assert len(path) == 6 and path[-1] == out[side]
            for state in path[:-1]:
                head, args = spine(state)
                assert lam(head) and args[-1] == i
                assert normal(head) and all(map(normal, args))
                if len(args) > 1:
                    assert normal(wh(state[0]))
                assert state not in pending[side]
                pending[side].add(state)
                counts["rigid pending stops"] += 1
            counts["mutual fields"] += 1


def nested(w):
    # The row selector is inserted syntactically before setting u = B B t.
    _, labs = spine(wh(ap(w, w, i))[0][0])
    l0, l1 = [(shift(l, -1, 1),) for l in labs]

    def select(u):
        rec = ap(1, 1, 0)
        half = ((step(ap(l1, pair(shift(u, 2), rec))),),)
        return ap(half, half, i)

    loop = ap(1, 1, 0)
    outer = ((step(ap(l0, pair(loop, select(loop)))),),)
    for tag in (parse("λx y.x y"), parse("λx y.x (x y)")):
        left = ap(outer, outer, tag)
        right = select(left)
        initial = fields(ap(w, w, i, pair(left, right)))
        assert after(left, 2) == initial[0]
        assert after(right, 2) == initial[1]
        counts["nested pairs"] += 1


def fixed_checks(w):
    f = ap(w, w, i)
    for name, point in probes(None, f):
        out = fields(point)
        assert any(fields(ap(f, t)) == out for t in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1


if __name__ == "__main__":
    controller = build()
    fixed_checks(controller)
    inspect_lists(controller)
    simultaneous(controller)
    nested(controller)
    print(dict(counts))
