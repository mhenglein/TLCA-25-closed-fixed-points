"""Finite countertests for the state and list guards. See route-c-dormant.md."""
from itertools import product
from beta import parse, steps
import reference


def nf(src):
    t = parse(src)
    for _ in range(500):
        hit = next(steps(t), None)
        assert hit == next(reference.steps(t), None)
        if hit is None:
            return t
        t = hit[1]
    raise AssertionError("normalization budget")


def literal():
    # Normal Scott cells, no eta. A truncated rebuilding test at every depth.
    I = "(λx.x)"
    R = "(λp.p (λa b.b))"

    def push(x, d):
        for _ in range(d):
            x = f"(λh.h {I} {x})"
        return x

    def drop(x, d):
        return f"({R} {drop(x, d-1)})" if d else x

    count = 0
    for d, j in product(range(9), repeat=2):
        x = push("n", d)
        assert (nf("λn." + push(drop(x, j), j)) == nf("λn." + x)) == (j <= d)
        count += 1
    # Distinguishing adjacent word kernels by dropping d cells then reading.
    for d in range(9):
        for k in (d, d+1):
            head = drop(push("n", k), d)
            assert (nf(f"λn.{head} (λa b.a)") == nf(f"λn.{I}")) == (k > d)
    # Opposite front and back expansions with a state operand. The
    # front and back raw programs here are stubs of different arity.
    t0 = f"(λh.h {I})"
    nxt = f"(λh.t h {I})"
    fg = f"(λp q c b t w v.p p q c b t (c (t b)) ((p p q c b {nxt} w (q p q c b {nxt})) v))"
    gg = f"(λp q c b t.p p q c b {nxt} (c (t b b)) (q p q c b {nxt}) (q p q c b t))"
    seed = f"λb c.{fg} {fg} {gg} c b {t0}"
    end = f"({gg} {fg} {gg} c b {t0})"
    left = parse(f"{seed} (c ({t0} b b)) {end}")
    right = parse(f"{seed} (c ({t0} b)) {end}")

    def fire(t, pos, arity):
        for i in reversed(range(arity)):
            path = pos+(0,)*i
            out = next(v for p, v in steps(t) if p == path)
            assert out == next(v for p, v in reference.steps(t) if p == path)
            t = out
        return t

    assert fire(left, (0, 0), 7) == fire(right, (0, 0, 1), 5)
    return count


def clocks():
    # Use arbitrary finite maps for the orbit argument only, independently
    # of the reset test on actual lambda terms.
    states = range(3)
    maps = list(product(states, repeat=3))
    ok = bad = endpoint_trap = 0
    for s, u, v in product(maps, repeat=3):
        update = (u, v)
        starts = list(product(range(2), states))

        def step(p):
            i, x = p
            return 1-i, update[i][x]

        def agrees(p):
            return step(p)[1] == s[p[1]]

        horizon = len(starts)
        images = set(starts)
        for k in range(horizon+1):
            if all(agrees(p) for p in images):
                break
            images = {step(p) for p in images}
        if not all(agrees(p) for p in images):
            bad += 1
            # At least one starting phase has a permanently recurring error.
            assert len(images) == len({step(p) for p in images})
            continue
        ok += 1
        for p in starts:
            q, expected = p, p[1]
            history = []
            for _ in range(k + 2*horizon):
                q = step(q)
                expected = s[expected]
                history.append(q[1] == expected)
            assert all(history[:k]) == all(history)
            if k and history[k-1] and not all(history):
                endpoint_trap += 1
    assert ok and bad and endpoint_trap
    return ok, bad, endpoint_trap


def links():
    # Two link pairs with independent via tags. A guard may fail, or
    # the proposed header may differ from the observed one.
    def connected(trials, fresh):
        edges = []
        for i, (header, guard, a, b) in enumerate(trials):
            via = i if fresh else 0
            edges.extend([(("base", header, a), ("via", via, 0)),
                          (("base", header, b), ("via", via, int(not guard)))])
        seen = {("base", 1, 0)}
        for _ in range(len(edges)):
            for a, b in edges:
                if a in seen or b in seen:
                    seen.update((a, b))
        return ("base", 1, 1) in seen

    trials = list(product(range(2), repeat=4))
    traps = 0
    for pair in product(trials, repeat=2):
        unsafe = any(h and g and a != b for h, g, a, b in pair)
        assert connected(pair, True) == unsafe
        traps += connected(pair, False) and not unsafe
    assert traps
    return len(trials)**2, traps



def sparse():
    """Compare graph cycles with direct generation of rotated block words."""
    cap, total, surviving = 12, 0, []
    for r in range(5):
        allowed = set()

        def extend(w):
            for j in range(1, 6):
                v = w + "0" + "1"*(r+j) + "0"
                if len(v) <= cap:
                    allowed.update(v[t:]+v[:t] for t in range(len(v)))
                    extend(v)
        extend("")
        # Nodes 0,1 are A,B. The next r delay cells precede the five C's.
        n = r+7
        edge = {"0": [1] + [None]*(1+r) + [0]*5,
                "1": [None] + list(range(2, n)) + [None]}
        for k in range(1, cap+1):
            for bits in product("01", repeat=k):
                current = list(range(n))
                for b in bits:
                    current = [edge[b][x] if x is not None else None for x in current]
                domain = set(range(n))
                for _ in range(n):
                    domain = {current[x] for x in domain if current[x] is not None}
                assert bool(domain) == ("".join(bits) in allowed)
                total += 1
        surviving.append(len(allowed))
    return total, surviving


def binary():
    # State 0 = A, 1 = B, j+1 = C_j.
    def path(source, word):
        log = []
        for bit in word:
            if source == 0 and bit == "0":
                source = 1
            elif 1 <= source < 6 and bit == "1":
                source += 1
            elif source >= 2 and bit == "0":
                log.append(source-1)
                source = 0
            else:
                return None
        return source, log

    for j in range(1, 6):
        w = "0" + "1"*j + "0"
        assert path(0, w) == (0, [j])
        assert all(path(x, w) is None for x in range(1, 7))
    for k in range(1, 3):
        for word in product("01", repeat=k):
            assert all(path(x, word*7) is None for x in range(7))

    # Actual two normal operators, testing one entire block on an open tuple.
    names = "a b c d e f g".split()
    sel = [f"(λ{' '.join(names)}.{name})" for name in names]
    x = [f"(p {t})" for t in sel]
    I, K, E, S = "(λu.u)", "(λu v.u)", "(λu v.v)", "(λu v w.u w (v w))"

    def pair(a, b):
        return f"(λh.h ({a}) ({b}))"

    def inst(y):
        a, t = f"({y} {K})", f"({y} {E})"
        return [pair(y, I), pair(a, pair(S, t)), pair(a, pair(K, t)),
                pair(a, pair(f"{t} {E} {K} ({t} {K})", f"{t} {E} {E}")),
                f"({t} {K} {a})"]

    def tup(items):
        return "(λp h.h " + " ".join(items) + ")"

    ops = [tup([x[1], I] + inst(x[0])), tup([I] + x[2:] + [I])]
    for op in ops:
        assert next(steps(parse(op)), None) is None
    for j in range(1, 6):
        arg = "p"
        for bit in reversed("0" + "1"*j + "0"):
            arg = f"({ops[int(bit)]} {arg})"
        assert nf("λp." + arg) == nf(tup([inst(x[0])[j-1], I] + inst(I)))

    # Postfix SKK denotes identity. Test stack alone on a free input.
    arg = "z"
    for j in [1, 2, 3, 4, 3, 4, 5]:
        arg = inst(arg)[j-1]
    assert nf("λz." + arg) == parse(I)
    return 5


if __name__ == "__main__":
    print("depth tests and one field link", literal())
    print("clock pairs: aligned, failing, last-only errors", clocks())
    print("link diagrams and errors with shared tags", links())
    print("binary blocks checked by both reducers", binary())
    print("word/padding tests and surviving words", sparse())
