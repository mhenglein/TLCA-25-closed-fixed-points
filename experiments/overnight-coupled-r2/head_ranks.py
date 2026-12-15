"""Small labelled weak head observations for §37. Run with python3 -B.

Every node is (rank, contents), with contents the ordinary index or a
tuple of labelled children. This is independent of the bit representation.
No limit on an observation is used to infer a negative result.
"""
from check import ap, counts, fst, i, ident, k, normal, pair, parse, snd, spine, step
from event_paths import checked, drop_f, tick


def label(t):
    return (0, t if isinstance(t, int) else tuple(map(label, t)))


def erase(t):
    _, body = t
    return body if isinstance(body, int) else tuple(map(erase, body))


def mark(t, rank):
    return max(t[0], rank), t[1]


def lift(t, by, depth=0):
    rank, body = t
    if isinstance(body, int):
        return rank, body + by if body >= depth else body
    return rank, tuple(lift(u, by, depth + (len(body) == 1)) for u in body)


def subst(t, arg, depth=0):
    rank, body = t
    if isinstance(body, int):
        if body == depth:
            assert rank == 0  # Weak head computation never enters that binder.
            return mark(lift(arg, depth), rank)
        return rank, body - (body > depth)
    return rank, tuple(subst(u, arg, depth + (len(body) == 1)) for u in body)


def fire(t):
    here, (left, arg) = t
    rank, op = left
    if len(op) == 1:
        result = subst(op[0], mark(arg, rank + 1))
        return mark(result, max(here, rank + 1)), rank, 1
    fn, low, width = fire(left)
    return (here, (fn, arg)), low, width + 1


def observe(t, layers, fuel=150, visit=None):
    t = label(t)
    records = [[] for _ in range(layers)]
    layer = 0
    for _ in range(fuel):
        _, (left, v) = t
        if left[1] == 0:
            t = v
            layer += 1
            if layer == layers:
                return records
            continue
        old = erase(t)
        if visit is not None:
            visit(layer, len(records[layer]), old)
        t, rank, width = fire(t)
        assert erase(t) == step(old)
        records[layer].append((rank, width))
        counts["ranks"] += 1
    raise AssertionError("UNKNOWN: observation budget exhausted")


def sparse(n):
    # Only one event above rank zero per later layer. The argument is
    # delayed by a growing nest of applications of the identity.
    v = f"r ({ident} r)"
    for _ in range(n):
        v = f"(λw.{v}) x"
    d = parse(f"λx f r.f ({v})")[0][0]
    return (d, (i, d))


def dense():
    # Use two independent registers. Roots that advance one register
    # need not mark the corresponding event in the very next layer.
    a = parse(f"λf r x s.s {ident} (r r (f x))")[0]
    inside = f"(λs.s {ident} (λz.z {ident} t))"
    m = parse(f"λf r t u.f (u (r r {inside}))")[0]
    c = ap(a, a, 1)
    return m, c


def addresses():
    # Addresses for a traversal with many different records per layer.
    _, c = dense()
    doubling = f"(λn w.d (λp.p {ident} n) (d (λp.p {fst} n) w))"
    h = parse(f"λf r d t.f (d {ident} (r r {doubling} (λs.s {ident} t)))")[0]
    work = [[] for _ in range(7)]

    def visit(layer, index, state):
        if index >= 2 * (2**layer - 1) or index % 2:
            return
        op, args = spine(state)
        assert len(args) == 2 and normal(args[0])
        work[layer].append(args[0])

    def tree(depth, u):
        if not depth:
            return []
        return [u] + tree(depth-1, pair(i, u)) + tree(depth-1, pair(k, u))

    records = observe(ap(h, h, parse(snd), c), len(work), 320, visit)
    for j, row in enumerate(records):
        assert len(row) == 3 + 2 * (2**j - 1)
        assert row[-3:] == [(j, 3), (j+1, 2), (j+2, 1)]
        assert work[j] == tree(j, i)
        assert len(set(work[j])) == 2**j - 1
        for index, a in enumerate(work[j]):
            depth = 0
            while a != i:
                a = spine(a[0])[1][1]
                depth += 1
            assert row[2*index:2*index+2] == [(j+1-depth, 2), (j+2-depth, 1)]
        counts["addresses"] += len(work[j])


def run():
    for n in (0, 1, 3):
        records = observe(sparse(n), 10)
        for j, row in enumerate(records):
            pending = [(0, 1)] * n + [(0, 2)] * j if j else []
            assert row == pending + [(j, 1)]
        counts["sparse layers"] += len(records)
    m, c = dense()
    t = ap(m, m, c, ap(m, m, pair(i, c)))
    records = observe(t, 10)
    for j, row in enumerate(records):
        assert row == [(j // 2, 3), (j // 2 + 1, 2), (j + 2, 1)]
    first = ap(tick(m), m, c, ap(m, m, pair(i, c)))
    activations = []
    for _ in range(5):
        hits = []
        for _ in range(3):
            first, bit = checked(first)
            hits.append(bit)
        activations.append(hits[0])
        first = drop_f(first)
    assert activations == [True, False, True, False, True]
    counts["dense layers"] += len(records)


if __name__ == "__main__":
    run()
    addresses()
    print(dict(counts))
