"""A stream checked at every return, §§54–55. Run with python3 -B.

Single-print calculations. No equality oracle or full enumerator.
"""
from functools import lru_cache
from check import (ap, counts, fst, head_path, i, ident, k, k2, lam, normal, pair,
                   parse, probes, shift, snd, spine, step, wh)
from fresh_gate import coordinate, free, word
from function_stream import child, probe, uses_all
from shared_gate import enter

pure = "(λr c q b h.h c (c b q) (c b (q r r (c b) q)) (c b q))"
stream = f"(λr v h.h v (r r (λc b h.h c (c b {ident}) (c b (v (c b))) (c b {ident}))))"


def entry(q):
    return f"(λe.{q} {pure} {pure} e {q})"


def header(q):
    return f"({q} {stream} {stream} {entry(q)})"


def marked(q, recursion, data=None):
    a, b = (coordinate(q, "(c b)", recursion, j) for j in (fst, snd))
    return f"(λb h.h c (c b {data or header(q)}) (c b {a}) (c b {b}))"


op = parse("λx c." + marked(ident, "(x (c b))"))
ref = parse("λr c." + marked(ident, "(r r (c b))"))
basic = ap(ref, ref)
half = parse("λr c q." + marked("q", "(q r r (c b) q)"))
protected = (ap(i, half, half, 0, i),)
update = f"(λm.m {entry('q')} v)"
engine = parse("λr l v c q." + marked("q", f"(q r r l {update} (c b) q)", "v"))
data = parse(header(ident))
t = step(data)


def standard():
    for name, point in probes(None, op):
        out = wh(point)
        h, operands = spine(out[0][0][0])
        assert h == 0 and len(operands) == 4 and operands[0] == 2, name
        assert operands[1] == ap(2, 1, data)
        assert any(wh(ap(op, v)) == out
                   for v in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1


a = parse(entry(ident))
cell = parse(stream)
assert t == ap(cell, cell, a)


def new(tag, v):
    return (ap(i, engine, engine, tag, v, 0, i),)


def package(c, header, l, r):
    e = child(c)
    return ((ap(0, shift(c, 2), ap(e, header), ap(e, l), ap(e, r)),),)


def unwrap(u, c):
    s, body = spine(u[0][0])
    assert lam(u) and lam(u[0]) and s == 0 and len(body) == 4
    assert body[0] == shift(c, 2)
    slots = []
    for item in body[1:]:
        assert item[0] == child(c)
        slots.append(item[1])
    assert package(c, *slots) == u
    return slots


@lru_cache(maxsize=128)
def pending(c):
    return enter(ap(a, c), 4)


def shape():
    assert normal(half) and normal(engine) and normal(cell)
    for d in range(8):
        c = word(d)
        g = pending(c)
        p = enter(ap(protected, c), 4)
        y = enter(ap(new(k, t), c), 6)
        assert uses_all(g) and normal(g[0]) and normal(p[0])
        assert g != y and p != y and g != p
        for term in (g, p, y):
            assert term[1] == i and free(term) == set(range(d+1))
            # The operator at a pending redex has three binders.
            # Compare all four heads before looking inside the fields.
            u = term[0][0]
            slots = unwrap(u, shift(c, 1))
            _, fields = spine(u[0][0])
            assert [len(spine(z)[1]) for z in fields] == [d, d+2, d+2, d+2]
            counts["matched heads"] += 4
            after = step(term)
            unwrap(after, c)
            if term == p:
                assert slots[0] == shift(parse("λq." + header('q'))[0], 2)
                assert unwrap(after, c)[0] == data
                assert normal(slots[2])
            if term == y:
                assert slots[0] == t
                assert unwrap(after, c)[0] == t
            if term == g:
                assert slots[0] == slots[2] == 2
                assert unwrap(after, c)[0] == i
        # The last operand can already be seen without proving that
        # the operator head is permanent. This stronger rule separates
        # the two cases even while c remains movable.
        assert unwrap(g[0][0], shift(c, 1))[-1] == 2
        assert lam(unwrap(p[0][0], shift(c, 1))[-1])
        counts["last operand controls"] += 1


def read(x, c):
    for n in range(14):
        for _ in range(120):
            if x == pending(c):
                return n
            if lam(x):
                break
            x = step(x)
        else:
            raise AssertionError("UNKNOWN: exhausted probe fuel")
        first, x, other = unwrap(x, c)
        assert first == other == i
        c = child(c)
    raise AssertionError("UNKNOWN: exhausted depth")


def controls():
    # Compare the unevaluated pure function A at a fresh e, and J A,
    # with the very same one-step change under its outer binder.
    changed = (step(pending(0)),)
    u = enter(t, 2)
    h, fs = spine(u[0])
    assert h == 0 and fs[0] == a
    prefix, xs = spine(fs[1])
    assert prefix == xs[0] == cell
    first, x, last = unwrap(xs[1][0], 0)
    assert first == last == i and x == ap(a, child(0))
    assert (package(0, first, step(x), last),) == changed
    updated = ap(cell, cell, changed)
    for c in (0, word(3)):
        for entry, base in ((t, 0), (updated, 1)):
            v = entry
            for m in range(5):
                for j in range(9):
                    value = read(probe(v, j, c), c)
                    expected = 0 if j < m else j-m+base
                    assert value == expected
                    counts["shift readings"] += 1
                v = pair(a, v)
    return updated


def read_fields(reply, c, expected, expected_header):
    front, *fields = unwrap(reply, c)
    assert front == expected_header
    result = []
    for field in fields:
        code, fs = spine(enter(field[0], 3))
        assert code == fs[0] and normal(code) and fs[3] == ap(0, expected)
        result.append(code)
        counts["input checks"] += 1
    return result


def joins(updated):
    advanced = pair(a, updated)
    for d in range(5):
        c = word(d)
        e = ap(shift(c, 3), 2)
        for point, rec in ((protected, ap(i, half, half, e, i)),
                           (basic, ap(basic, e))):
            left = read_fields(wh(ap(point, c)), c, rec, data)
            right = read_fields(wh(ap(op, point, c)), c, ap(point, e), data)
            assert left == right
            assert rec == ap(point, e) or rec == step(ap(point, e))
        for tag in i, k, k2:
            root = new(tag, t)
            # One change before copying. The third entry must match
            # on the right as well. The two other fields use Q(t').
            x = wh(ap(new(tag, updated), c))
            rec = ap(i, engine, engine, tag, advanced, e, i)
            left = read_fields(x, c, rec, updated)
            y = wh(ap(op, root, c))
            right = read_fields(y, c, ap(root, e), data)
            assert left == right and step(data) == t
            h, vs = spine(step(ap(root, e)))
            assert vs[3] == t and vs[4] == e
            vs[3] = advanced  # t reduces to this by controls()
            assert ap(h, *vs) == rec
            counts["common inputs and headers"] += 1


if __name__ == "__main__":
    standard()
    shape()
    joins(controls())
    print(counts)
