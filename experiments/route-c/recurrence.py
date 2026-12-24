"""Controls for the polynomial reading. No installed printer or factorizer."""
from collections import Counter
from itertools import product

from beta import parse, steps


def positions(t, p=()):
    yield p
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from positions(u, p+(i,))


def mark(t, p=()):
    return Counter({(p, 0): 1}), (
        tuple(mark(u, p+(i,)) for i, u in enumerate(t))
        if isinstance(t, tuple) else t)


def erase(t):
    v = t[1]
    return tuple(map(erase, v)) if isinstance(v, tuple) else v


def prefix(t, a, b):
    return t[0] + a + Counter({(p, d+1): k for (p, d), k in b.items()}), t[1]


def contract(t, pos=()):
    if pos:
        p, v = t
        i = pos[0]
        return p, v[:i] + (contract(v[i], pos[1:]),) + v[i+1:]
    fn, arg = t[1]
    assert len(fn[1]) == 1
    # Only closed operands used in this check.
    def sub(u, depth=0):
        w, v = u
        if isinstance(v, tuple):
            return w, tuple(sub(x, depth+(len(v) == 1)) for x in v)
        if v == depth:
            return prefix(arg, w, fn[0])
        return w, v - int(v > depth)
    return prefix(sub(fn[1][0]), t[0], fn[0])


def at(t, path):
    for i in path:
        t = t[1][i]
    return t


def matrix(t):
    return {p: at(t, p)[0] for p in positions(erase(t))}


def apply(cols, vec):
    out = Counter()
    for (p, d), c in vec.items():
        for (q, h), e in cols[p].items():
            out[q, d+h] += c*e
    return out


def degree(v):
    return max((d for _, d in v), default=-1)


def register():
    omega = parse("(λv.v v) (λv.v v)")
    one = contract(mark(omega))
    assert erase(one) == omega
    b = matrix(one)
    inputs = {p: Counter({(p, 0): 1}) for p in b}
    active = set()
    y = mark(omega)
    for n in range(1, 41):
        y = contract(y)
        inputs = {p: apply(b, v) for p, v in inputs.items()}
        assert inputs == matrix(y)
        assert max(map(degree, inputs.values())) == n
        active = {p for p, v in inputs.items() if degree(v) > 0}
    assert active == {(), (0,), (1,)}
    silent = [p for p in b if p not in active]
    # Exhaust all subsets of passive positions. After one step all
    # images are fixed. Even repeated identical origins keep multiplicity.
    for bits in product((0, 1), repeat=len(silent)):
        w = Counter({(p, j): 1 for j, p in enumerate(silent) if bits[j]})
        assert apply(b, apply(b, w)) == apply(b, w)
    print("40 register powers, 64 passive subsets, max degree", n)


def exposed():
    # Stub for two field slots. Use the same datum in the sibling and
    # in the indicated child. The restriction b only unfolds Ω.
    r = "(λr v h a.a v (r r v h))"
    omega = "(λv.v v) (λv.v v)"
    x = parse(f"{r} {r} ({omega}) ({omega})")
    register_path = (0, 1)
    a = mark(x)
    for pos in [(0, 0), (0,), ()]:
        before = erase(a)
        a = contract(a, pos)
        assert dict(steps(before))[pos] == erase(a)
    old = at(a, (0, 1))
    assert erase(old) == x
    cols = matrix(old)
    b = contract(mark(x), register_path)
    assert erase(b) == x
    reg = {p for p in cols if p[:2] == register_path}
    for p, v in cols.items():
        sub = Counter({(q, d): c for (q, d), c in v.items() if q in reg})
        if p in reg:
            assert sub == Counter({(p, 0): 1})
        else:
            assert not sub and v
            assert matrix(b)[p] == Counter({(p, 0): 1})
    # A register step survives in both copies. Its root in the child
    # carries a controller prefix too, so do not drop that contribution.
    x1 = b
    for pos in [(0, 0), (0,), ()]:
        x1 = contract(x1, pos)
    a1 = contract(contract(a, (0, 0, 1)), (0, 1)+register_path)
    assert a1 == x1
    assert len(cols[register_path]) > 1
    print("Two-copy substitution square passed for", len(cols), "sites")


def slopes():
    # q_0=2, q_1=2z+2, q_(n+1)=(2z+2)q_n-q_(n-1).
    # Store coefficient lists from the constant term upwards.
    seq = [[2], [2, 2]]
    for n in range(1, 80):
        u, v = seq[-2:]
        nxt = [2*x+2*y-w for x, y, w in zip(v+[0], [0]+v, u+[0, 0])]
        assert min(nxt) > 0 and len(nxt) == n+2
        seq.append(nxt)
    for n in range(-79, 80):
        u, v, w = [seq[abs(j)] for j in (n-1, n, n+1)]
        def get(t, j):
            return t[j] if 0 <= j < len(t) else 0
        for j in range(82):
            assert get(u, j)+get(w, j) == 2*get(v, j)+2*get(v, j-1)
    # B(v_n)=(k p_n,p_n+p_(n+2)), A(v_n)=(p_n+p_(n+2),k p_(n+2)).
    def k(p):
        return [2*(x+y) for x, y in zip(p+[0], [0]+p)]

    def plus(p, q):
        return [get(p, j)+get(q, j) for j in range(max(len(p), len(q)))]

    def profile(total):
        # 1 + (1+z) times the counts of brackets opened at each depth.
        total = total.copy()
        total[0] += 1  # a synchronized passive coordinate
        prior = 1
        for i, val in enumerate(total):
            assert val >= prior and prior > 0
            prior = val - prior
        assert prior == 0 and sum(total[i]*(-1)**i for i in range(len(total))) == 1

    for start in range(2, 78):
        states = []
        for n in range(-start, 1):
            a, b, c = [seq[abs(n+j)] for j in range(3)]
            assert plus(a, c) == k(b)
            profile(plus(a, c))
            profile(plus(k(a), plus(a, c)))
            if states:
                assert states[-1] == (k(a), plus(a, c))
            states.append((plus(a, c), k(c)))
        assert max(map(len, states[0]))-max(map(len, states[-2])) == start-2

    # Passing example with signed inverse: r_(n+2)=r_(n+1)+z r_n.
    # The reverse recurrence bounds every past degree by any future pair.
    for initial in product(range(12), repeat=2):
        deg = list(initial)
        for _ in range(40):
            deg.append(max(deg[-1], 1+deg[-2]))
        assert all(max(deg[:j+1]) <= max(deg[j:j+2]) for j in range(41))
    print("159 two-sided recurrence identities and 144 reverse bounds passed")


if __name__ == "__main__":
    register()
    exposed()
    slopes()
