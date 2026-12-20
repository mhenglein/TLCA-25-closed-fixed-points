"""Finite attacks on path selection. Boolean tables test only the path argument."""
from fractions import Fraction
from itertools import product
from beta import lift, parse, steps
from orbits import apply, reduce_at
from readers import head


def at(rows, xy):
    return tuple(row[2*xy[0]+xy[1]] for row in rows)


def controls(row, p, q, i, first):
    out = []
    for x in (0, 1):
        v = list(p if first == i else q)
        v[i] = x
        out.append(row[2*v[0]+v[1]])
    return tuple(out)


def test_tables():
    vals = list(product(range(2), repeat=2))
    checked = choices = 0
    for rows in product(product(range(2), repeat=4), repeat=2):
        fixed = [v for v in vals if at(rows, v) == v]
        for p, q in product(fixed, repeat=2):
            if p == q:
                continue
            checked += 1
            # Any chosen order at the current node must leave a successor.
            work = [(i, (0, 1)) for i in range(2) if p[i] != q[i]]
            seen = set()
            while work:
                i, h = work.pop()
                if (i, h) in seen:
                    continue
                seen.add((i, h))
                for first in range(2):
                    found = False
                    for j in range(2):
                        g = controls(rows[i], p, q, j, first)
                        hg = (h[g[0]], h[g[1]])
                        if hg[p[j]] != hg[q[j]]:
                            work.append((j, hg))
                            found = True
                    assert found
                    choices += 1
    print(checked, "ordered fixed pairs,", choices, "adaptive choices")


def normalize(t):
    # All examples here normalize. Check each selected step with a named reducer.
    for _ in range(100):
        first = next(steps(t), None)
        if first is None:
            return t
        t = reduce_at(t, first[0])
    raise AssertionError("reduction limit")


def tests():
    identity = parse("λx.x")
    pair = parse("λa b k.k a b")
    fst, snd = parse("λa b.a"), parse("λa b.b")
    # Shift g is nonconstant, with a closed section and retraction onto the input.
    g = parse("λx k.k (x (λa b.b)) (λz.z)")
    gx = (g, 0)
    assert normalize(((gx, fst),)) == normalize(((0, snd),))
    assert normalize((((g, apply(pair, identity, 0)), fst),)) == identity
    c = normalize(apply(pair, identity, identity))
    assert normalize(((g, gx),)) == (c,)
    assert normalize((g, c)) == c
    # Erasing a selected vertex naively can change solutions.
    # x = g(y), y = g(x) has exactly (c,c); replay the actual composition.
    assert normalize(((g, (g, 0)),)) == (c,)
    assert normalize((g, fst)) != c
    # Fixed values of a power need not be fixed by the original map.
    swap = parse("λx k.k (x (λa b.b)) (x (λa b.a))")
    v = apply(pair, fst, snd)
    assert normalize((swap, v)) != normalize(v)
    assert normalize((swap, (swap, v))) == normalize(v)
    print("Projection, feedback and period controls passed with two reducers")


def rotate():
    checked = 0
    for n in range(2, 7):
        names = " ".join("x"+str(j) for j in range(n))
        sel = [parse(f"λ{names}.x{j}") for j in range(n)]
        def pack(xs):
            # Inputs are closed or the future argument of an exterior lambda.
            return (apply(0, *(lift(x, 1) for x in xs)),)
        def row(xs):
            return pack([(x, sel[(i+1) % n]) for i, x in enumerate(xs)])
        def step(i, x):
            return row([x if j == i else sel[0] for j in range(n)])
        for i, j in product(range(n), repeat=2):
            z = normalize((step(i, step(j, 0)),))
            w = normalize((step(i, step(j, sel[0])),))
            assert (z != w) == (j == (i+1) % n)
            checked += 1
        assert normalize((row([pack([0]*n)]*n),)) == (pack([0]*n),)
    print(checked, "two-letter checks and five open diagonal families")


def guards():
    # A finite prefix of a guard. Each word is in chronological order.
    # With two more supplied letters a new rejection can become visible.
    table = {2: ("00",), 3: ("00", "11")}
    def build(back):
        if any(w in back[::-1] for w in table.get(len(back), ())):
            return "(λs x y.y)"
        if len(back) == 3:
            return "(λs x.x)"
        return "(λs.s (λx.x) " + build(back+"0") + " " + build(back+"1") + ")"
    guard = parse(build(""))
    bits = [parse("λs n l r.l s"), parse("λs n l r.r s")]
    nil = parse("λn l r.n")
    identity = parse("λx.x")
    tested = 0
    for n in range(1, 4):
        for word in product(range(2), repeat=n):
            text = "".join(map(str, word))
            def state(t):
                for i in word:
                    t = (bits[i], t)
                return t
            def rejected():
                return any(w in text[-r:] for r, ws in table.items()
                           if r <= n for w in ws)
            # Open payload under two binders. The optional tail is free too.
            if rejected():
                assert normalize(((apply(guard, state(1), 0),),)) == ((identity,),)
            want = identity if rejected() else 0
            assert normalize((apply(guard, state(nil), 0),)) == (want,)
            tested += 1
    print(tested, "Scott guard words, including open tails on rejection")
    # Unroll the selected observation using weak head steps. Leave the
    # other branch unevaluated. Include z at BOTH children of the diagonal.
    pair = parse("λx y k.k x y")
    proj = [parse("λx y.x"), parse("λx y.y")]
    def layer(x, y):
        def field(i, v):
            st = (bits[i], 0)
            return ((guard, st), (lift(v, 1), st))
        return (apply(pair, field(0, x), field(1, y)),)
    read = 0
    for n in range(1, 4):
        for path in product(range(2), repeat=n):
            if any(a == b for a,b in zip(path, path[1:])):
                continue
            u, w = 0, nil
            for i in path:
                u, w = layer(u, u), (bits[i], w)
            u = apply(u, nil, *(proj[i] for i in path))
            for _ in range(140):
                if isinstance(u, tuple) and len(u) == 2 and u[0] == 0:
                    break
                u = head((u,), (0,))[0]
            assert u[0] == 0 and normalize((u,)) == normalize(((0, w),))
            read += 1
    print(read, "legal open observations with two reducers")


def avoid():
    # Prefixes of ten computable streams are forbidden. Count legal words
    # directly and compare to the lower bound, also for shorter lengths.
    forbidden = {"".join(str((i % (j+1)) % 2) for i in range(6+j))
                 for j in range(10)}
    assert len(forbidden) == 10
    counts = [1]
    for n in range(1, 17):
        words = (format(i, f"0{n}b") for i in range(1 << n))
        actual = sum(not any(w in s for w in forbidden) for s in words)
        bound = 2*counts[-1]-sum(counts[n-len(w)] for w in forbidden
                                  if len(w) <= n)
        assert actual >= bound >= Fraction(3, 2)*counts[-1]
        counts.append(actual)
    assert 3*Fraction(2, 3)**5 < Fraction(1, 2)
    print(counts[-1], "legal length-16 words in finite control, infinite case UNKNOWN by search")


if __name__ == "__main__":
    test_tables()
    tests()
    rotate()
    guards()
    avoid()
