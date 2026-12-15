"""One extra entry and a fresh test variable, §55. Run with python3 -B."""
from functools import lru_cache
from check import (ap, counts, fst, head_path, i, ident, k, k2, lam, normal,
                   pair, parse, probes, shift, snd, spine, step, wh)
from fresh_gate import coordinate, free, word
from function_stream import child, uses_all
from shared_gate import enter

half0 = "(λr e z q d s.z e q d s (q r r (e d) z q))"
cell0 = f"(λr v p.p v (r r (λe z d s.z e {ident} d s (v (e d) z))))"


def item(q):
    return f"(λe z.{q} {half0} {half0} e z {q})"


def entry(q):
    return f"({q} {cell0} {cell0} {item(q)})"


def node(q, rec, value=None):
    u, v = (coordinate(q, "(c b)", rec, side) for side in (fst, snd))
    return f"h c {value or entry(q)} {u} {v}"


op = parse("λx c b h." + node(ident, "(x (c b))"))
ref = parse("λr c b h." + node(ident, "(r r (c b))"))
s = ap(ref, ref)
half = "(λr c q b h." + node("q", "(q r r (c b) q)") + ")"
d = parse(half)
p = (ap(i, d, d, 0, i),)
next_arg = f"(λm.m {item('q')} v)"
n = parse("λr l v c q b h." + node("q", f"(q r r l {next_arg} (c b) q)", "v"))
constructor = parse("λc q b h x." + node("q", f"(q {half} {half} (c b) q)"))
data = parse(entry(ident))
t = step(data)


def standard():
    for name, point in probes(None, op):
        out = wh(point)
        h, operands = spine(out[0][0][0])
        assert h == 0 and len(operands) == 4 and operands[0] == 2, name
        assert operands[1] == data
        assert any(wh(ap(op, v)) == out
                   for v in head_path(point, 24)), name
        counts["standard and diagonal probes"] += 1


a, cell = parse(item(ident)), parse(cell0)
assert t == ap(cell, cell, a)


def y(tag, state):
    return (ap(i, n, n, tag, state, 0, i),)


@lru_cache(maxsize=160)
def gate(e, z):
    return enter(ap(a, e, z), 6)


def checks():
    assert normal(cell) and normal(d) and normal(n) and normal(constructor)
    assert uses_all(t)
    for height in range(9):
        # Use different letters throughout, including the second
        # variable which is never one of the letters of the word.
        e, z = word(height), height+1
        g = gate(e, z)
        real = enter(ap(p, e), 4)
        assert normal(g[0]) and normal(real[0]) and uses_all(g)
        assert free(g) == free(e) | {z} and real != g
        with_builder = gate(e, constructor)
        u, v = with_builder
        assert v == i and u[0][0][0][0][0][0][0][0] == constructor
        # Reduce inside the operator under q,d,s. Leave its final I.
        actual = enter(u[0][0][0], 5)
        assert (((actual,),),) == real[0]
        counts["whole operator specializations"] += 1
        assert gate(e, k) != real


def actual_entry(v, j):
    # Look below uncontracted binders. The term is never supplied
    # with a projection or applied at the outside.
    for index in range(j+1):
        current = wh(v)
        u, fs = spine(current[0])
        assert u == 0 and len(fs) == 2
        if index < j:
            v = fs[1]
        else:
            v = fs[0]
    assert lam(v) and lam(v[0])
    x = v[0][0]
    e, z = 1, 0
    for depth in range(14):
        for _ in range(80):
            if x == gate(e, z):
                assert len(free(x)) == depth + 2
                return depth
            if lam(x):
                break
            x = step(x)
        else:
            raise AssertionError("UNKNOWN: layer fuel exhausted")
        h, args = spine(x[0][0])
        assert h == z+2 and args[:4] == [shift(e, 2), i, 1, 0]
        assert len(args) == 5
        e, z = child(e), z+2
        x = args[4]
    raise AssertionError("UNKNOWN: depth budget exhausted")


def compare():
    # Change under both binders of A. The last step is the only
    # one not followed by a further argument.
    pending = gate(1, 0)
    assert a[0][0] == enter(ap(a, 1, 0), 2)
    for size in (5, 4, 3, 2, 1):
        body = enter(a[0][0], 5-size)
        assert len(spine(body)[1]) == size
    modified = ((step(pending),),)
    updated = ap(cell, cell, modified)
    u = enter(t, 2)
    h, entries = spine(u[0])
    assert h == 0 and entries[0] == a
    r, args = spine(entries[1])
    assert r == args[0] == cell
    fun = args[1]
    head, vs = spine(fun[0][0][0][0])
    assert head == 2 and vs == [3, i, 1, 0, ap(a, ap(3, 1), 2)]
    vs[4] = enter(vs[4], 2)
    assert ((((ap(head, *vs),),),),) == modified
    for offset, x in ((0, t), (1, updated)):
        for m in range(6):
            for j in range(10):
                want = 0 if j < m else j-m+offset
                assert actual_entry(x, j) == want
                counts["readings below binders"] += 1
            x = pair(a, x)
    return updated


def read(out, c, expected, header):
    h, args = spine(out[0][0])
    assert h == 0 and args[:2] == [shift(c, 2), header]
    assert len(args) == 4
    fields = []
    for field in args[2:]:
        code, parts = spine(enter(field[0], 3))
        assert code == parts[0] and normal(code) and parts[3] == ap(0, expected)
        fields.append(code)
        counts["field inputs"] += 1
    return fields


def compare_fixed(updated):
    for depth in range(5):
        c = word(depth)
        e = ap(shift(c, 3), 2)
        for point, rec in ((p, ap(i, d, d, e, i)), (s, ap(s, e))):
            left = read(wh(ap(point, c)), c, rec, data)
            right = read(wh(ap(op, point, c)), c, ap(point, e), data)
            assert left == right and (rec == ap(point, e) or rec == step(ap(point, e)))
        for tag in (i, k, k2):
            point = y(tag, t)
            # First change to updated in the only copy of the stream.
            # On the right, entry(I) reaches t then updated, while t
            # also reaches pair(a,updated) as checked in compare().
            next_state = pair(a, updated)
            rec = ap(i, n, n, tag, next_state, e, i)
            left = read(wh(ap(y(tag, updated), c)), c, rec, updated)
            right = read(wh(ap(op, point, c)), c, ap(point, e), data)
            h, args = spine(step(ap(point, e)))
            assert left == right and args[3] == step(data) == t
            args[3] = next_state
            assert ap(h, *args) == rec
            counts["matches with one exception"] += 1


if __name__ == "__main__":
    standard()
    checks()
    compare_fixed(compare())
    print(counts)
