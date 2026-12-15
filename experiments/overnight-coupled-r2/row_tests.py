"""Literal beta checks for the selector constructions in §§9–12 and §17.

Each finite fixture repeats one choice in each row. The second checks
nested recursion on both inert inputs. Neither runs the proof enumerator.
Run with python3 -B experiments/overnight-coupled-r2/row_tests.py.
"""
from check import (ap, counts, fields, fst, head_path, i, ident, k, k2, lam,
                   normal, pair, parse, probes, shift, snd, spine, step, succ,
                   theta, wh, zero)


def nested_prints(proj, other, reverse):
    # Executable closed selector: h h u computes the other list at the
    # pair with u in this field and h h u in the other.
    def packed(p, q):
        return f"(λp.p {q} {p})" if reverse else f"(λp.p {p} {q})"

    h = f"(λr u.t {ident} {ident} w w {ident} {packed('u','(r r u)')} {other})"
    mu = f"(λx.t {ident} {ident} w w {ident} x {proj})"
    body = packed("(d d l h)", "(h h (d d l h))")
    m, d = f"(λd l h.{body})", f"(λd l h.l {body})"
    return f"(t {ident} {ident} {m} {d} {mu} {h})"


def build(extra=False):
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
        if extra:
            e = (nested_prints(fst, snd, False) if s == succ
                 else nested_prints(snd, fst, True))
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


def simultaneous(w, tags=(i, k, k2)):
    # Extract (lambda q x. L_i^q(W,x)) from W W. Strip only the pair binder.
    head, labs = spine(wh(ap(w, w))[0][0][0])
    assert head == 0 and len(labs) == 2
    labels = [((shift(l, -1, 1),),) for l in labs]
    # r,s,t,q in de Bruijn order, with q the innermost gate.
    x = pair(ap(0, 3, 3, 2, 1, 0), ap(0, 2, 3, 2, 1, 0))
    halves = [((((after(ap(l, 0, x), 2),),),),) for l in labels]
    assert all(map(normal, halves))
    pending = [set(), set()]
    for tag in tags:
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
                # Each proper prefix reaches the last normal gate operator.
                if len(args) == 1:
                    assert normal(state[0])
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


def gated_selector(w):
    # Compare the gated pair to the same F as the nested print fixture.
    _, labs = spine(wh(ap(w, w))[0][0][0])
    l0, l1 = [((shift(l, -1, 1),),) for l in labs]
    # d,x,q under three binders. The same call at the second occurrence
    # uses t in place of x. Both are de Bruijn index 1.
    call = ap(0, 2, 2, 1, 0)
    b = (((after(ap(l1, 0, pair(1, call)), 2),),),)
    a = (((after(ap(l0, 0, pair(call, ap(0, b, b, call, 0))), 2),),),)
    assert normal(a) and normal(b)
    for tag in (i, k):
        left = ap(i, a, a, tag, i)
        right = ap(i, b, b, left, i)
        expected = fields(ap(w, w, i, pair(left, right)))
        for j, term in enumerate((left, right)):
            gate, arg = after(term, 3)
            assert arg == i and lam(gate) and lam(gate[0])
            assert spine(gate[0][0])[0] == 1
            assert step((gate, arg)) == expected[j]
            counts["gated selector fields"] += 1


def both_graphs(w):
    # Two fixed selectors and the single composite, formed before any tag.
    _, labs = spine(wh(ap(w, w))[0][0][0])
    l0, l1 = [((shift(l, -1, 1),),) for l in labs]
    rec = ap(0, 2, 2, 1, 0)
    d0 = (((after(ap(l0, 0, pair(rec, 1)), 2),),),)
    d1 = (((after(ap(l1, 0, pair(1, rec)), 2),),),)
    assert normal(d0) and normal(d1)

    def a(y):
        return ap(i, d0, d0, y, i)

    def v(x):
        return ap(i, d1, d1, x, i)

    # The row equations really hold with the other input still free.
    assert after(a(0), 4) == after(ap(l0, i, pair(a(0), 0)), 2)
    assert after(v(0), 4) == after(ap(l1, i, pair(0, v(0))), 2)
    c = (a(v(0)),)
    assert step(ap(c, 0)) == a(v(0))
    d = parse("λr t f.f (r r t f)")
    early = set()
    for tag in (i, k):
        # Leave f open first. After installation recheck the exact stops.
        raw = ap(d, d, tag, 0)
        assert after(raw, 3) == ap(0, raw)
        x = ap(d, d, tag, c)
        path = list(head_path(x, 9))
        assert len(path) == 9
        assert path[3] == ap(c, x) and path[4] == a(v(x))
        for j, r in enumerate(path[:-1]):
            last = c if j < 3 else x if j == 3 else i
            assert r[1] == last
            if j < 3:
                op, args = spine(r)
                # D D recurs below the pending binder after step one.
                assert normal(op) == (j == 0) and len(args) == 3 - j
                assert r not in early
                early.add(r)
            counts["composite pending stops"] += 1
        # The fields expose two different literal pairs before conversion.
        assert path[-1] == after(ap(l0, i, pair(a(v(x)), v(x))), 2)
        assert after(v(x), 4) == after(ap(l1, i, pair(x, v(x))), 2)
        counts["two-graph pairs"] += 1

    for name, point in probes(None, c):
        path = list(head_path(point, 18))
        assert any(t[0] == c and t[1] in path[:j] and step(t) == a(v(t[1]))
                   for j, t in enumerate(path) if not lam(t)), name
        counts["composite probes"] += 1


def test_nested_prints(w):
    # Verify the change of field, both inert tests and both real fields.
    om = parse("(λx.x x) (λx.x x)")
    inert = (om, ap(om, om))
    f = ap(w, w, i)
    printed = fields(ap(f, i))
    for side, lab in enumerate(printed):
        front = after(lab[0], 6)
        raw = spine(front)[1][3][1]
        _, args = spine(raw)
        m, d, mu, h = args[-4:]
        whole = wh(raw)
        assert whole == wh(ap(m, d, mu, h))
        a, b = fields(whole)
        assert [wh(a), wh(b)] == fields(ap(f, whole))
        counts["full nested checks"] += 1
        for z in inert:
            value = wh(ap(m, d, z, h))
            main = fields(value)[side]
            assert after(main, 3) == ap(z, value)
            counts["inert witnesses"] += 1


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
    enhanced = build(extra=True)
    fixed_checks(enhanced)
    test_nested_prints(enhanced)
    simultaneous(enhanced, (k,))
    gated_selector(enhanced)
    both_graphs(enhanced)
    print(dict(counts))
