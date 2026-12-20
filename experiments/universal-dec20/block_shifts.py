"""Direct checks for §§99–102. No search for a fixed-class count."""

from itertools import combinations_with_replacement, product
from math import gcd

from replay import app, at, lam, nodes, shift, step

F, X, Y = -1, -2, -3
I = lam(0)


def apps(head, *args):
    for arg in args:
        head = app(head, arg)
    return head


def power(n, t):
    return apps(F, power(n - 1, t)) if n else t


def pair(x, y):
    return lam(apps(0, shift(x, 1), shift(y, 1)))


def redex(t):
    return (isinstance(t, tuple) and len(t) == 2
            and isinstance(t[0], tuple) and len(t[0]) == 1)


def head(t, steps):
    for _ in range(steps):
        pos = ()
        while not redex(at(t, pos)):
            pos += (0,)
        t = step(t, pos)
    return t


def read(t, height=0):
    """Replace each maximal f^r x by a hole. Keep its source and r."""
    if t in (X, Y):
        return None, [(t, height)]
    if isinstance(t, int):
        return t, []
    if len(t) == 2 and t[0] == F:
        body, fields = read(t[1], height + 1)
        return (None if body is None else app(F, body)), fields
    children, records = zip(*(read(child) for child in t))
    return children, [slot for group in records for slot in group]


def edges(r, fq):
    assert fq[0] == F
    left, a = read(r)
    right, b = read(fq[1])
    assert left == right and left is not None
    return [(i, j, s - r) for (i, r), (j, s) in zip(a, b, strict=True)]


def examples():
    # f (d d (f^3 y) (f x)) with x,y the two arguments after d.
    d = lam(lam(lam(power(1, apps(2, 2, power(3, 0), power(1, 1))))))
    pos = apps(d, d, X, Y)
    assert edges(pos, head(pos, 3)) == [(X, Y, 3), (Y, X, 1)]
    # Also pack that same cycle into the two fields of a single stored tag.
    first = lam(lam(1))
    second = lam(lam(0))
    update = lam(pair(power(3, app(0, second)), power(1, app(0, first))))
    u = lam(lam(power(1, apps(1, 1, app(update, 0)))))
    start = apps(u, u, pair(X, Y))
    issued = head(start, 2)
    issued = step(issued, (1, 1))
    for posn in [(1, 1, 0, 0, 1, 1, 1, 1), (1, 1, 0, 1, 1)]:
        for shift_pos in [(), (0,), ()]:
            issued = step(issued, posn + shift_pos)
    assert edges(start, issued) == [(X, Y, 3), (Y, X, 1)]
    # Read Omega^i z as the residue i of an actual four-cycle.
    def advance(state):
        x, y = state
        return (3+y) % 4, (1+x) % 4

    assert advance((0, 1)) == (0, 1)
    assert advance((0, 3)) != (0, 3) == advance(advance((0, 3)))
    # The update belongs on the RHS *inside* the new outer f.
    # Distinguish the two signs at period eight, since mod four they coincide.
    for phase in range(8):
        source = apps(u, u, pair(power(phase, X), power(7 + phase, X)))
        after = step(head(source, 2), (1, 1))
        for posn in [(1, 1, 0, 0, 1, 1, 1, 1), (1, 1, 0, 1, 1)]:
            for tail in [(), (0,), ()]:
                after = step(after, posn + tail)

        def tag(t):
            shape, slots = read(t)
            return shape, [(i, n % 8) for i, n in slots]

        def candidate(q):
            return power(1, apps(u, u, pair(power(phase + q, X),
                                             power(phase + q + 7, X))))

        assert tag(after) == tag(candidate(2))
        assert tag(after) != tag(candidate(6))
    print("Oriented one-step comparison at all eight phases")
    # A reversal squared. Expose inner on the first arm and outer on the second.
    a = lam(lam(power(1, apps(1, 1, power(1, 0)))))
    neg = apps(a, a, apps(a, a, X))
    left = step(step(neg, (1, 0)), (1,))
    assert edges(left, head(neg, 2)) == [(X, X, -1)]
    # A nonzero loop lies in the unused operand of (lambda w.I).
    h = lam(lam(power(1, apps(1, 1, 0))))
    u = lam(lam(apps(1, 1, power(1, 0))))
    bad = apps(h, h, app(lam(I), apps(u, u, X)))
    right = head(bad, 2)
    right = step(step(right, (1, 1, 1, 0)), (1, 1, 1))
    assert edges(bad, right) == [(X, X, 1)]
    assert edges(step(bad, (1,)), step(right, (1, 1))) == []
    print("Direct beta: +4/2, -1, erasable loop")


L = lam(lam(pair(0, apps(1, 1, 0))))
D = lam(lam(lam(power(1, apps(2, 2, 1, pair(power(1, 1), pair(1, 0)))))))


def completed(n, m):
    last = apps(L, L, Y)
    for _ in range(m):
        last = pair(Y, last)
    for _ in range(n):
        last = pair(power(1, X), pair(X, last))
    return power(n, apps(D, D, X, last))


def stream(bound=9):
    v = completed(0, 0)
    r = step(step(v, (1, 0)), (1,))
    r = step(step(r, (1, 0, 1, 0)), (1, 0, 1))
    assert r == completed(0, 2)
    assert edges(r, head(v, 3)) == [(X, X, 0), (Y, X, 1), (Y, X, 0), (Y, Y, 0)]
    level = {v}
    seen = {}
    transitions = 0
    for distance in range(bound + 1):
        children = set()
        for t in level:
            seen[t] = distance
            _, fields = read(t)
            assert all(height <= 1 for _, height in fields)
            count = len(fields)
            if distance == bound:
                continue
            for path in nodes(t):
                if redex(at(t, path)):
                    child = step(t, path)
                    assert len(read(child)[1]) >= count
                    children.add(child)
                    transitions += 1
        level = children - seen.keys()
    nforms = 0
    for n, m in product(range(bound + 1), repeat=2):
        if 3*n + 2*m <= bound:
            assert seen[completed(n, m)] == 3*n + 2*m
            nforms += 1
    print("Stream: steps", bound, "terms", len(seen), "edges", transitions,
          "completed", nforms)


def potentials(n, edges, q, modulus):
    # Every graph is connected below. Solve u_j-u_i=q-d.
    vals = [None] * n
    vals[0] = 0
    for _ in range(n):
        for i, j, d in edges:
            if vals[i] is not None and vals[j] is None:
                vals[j] = (vals[i] + q - d) % modulus
            if vals[j] is not None and vals[i] is None:
                vals[i] = (vals[j] - q + d) % modulus
    if None in vals:
        return "disconnected"
    if all((d + vals[j] - vals[i] - q) % modulus == 0 for i, j, d in edges):
        return tuple(vals)
    return None


def small_graphs():
    tests = passed = 0
    for n, size in [(1, 2), (2, 3), (3, 3)]:
        possible = product(range(n), range(n), range(-1, 2))
        for ee in combinations_with_replacement(possible, size):
            if potentials(n, ee, 0, 1) == "disconnected":
                continue
            for m in range(1, 5):
                brute = set()
                for rest in product(range(m), repeat=n-1):
                    w = (0,) + rest
                    # Compare offsets by filling all aligned slots on a literal m-cycle.
                    diffs = {(w[j] + d - w[i]) % m for i, j, d in ee}
                    if len(diffs) == 1:
                        brute.add((diffs.pop(), w))
                for q in range(m):
                    p = potentials(n, ee, q, m)
                    ref = {w for step, w in brute if step == q}
                    assert ref == (set() if p is None else {p})
                    tests += 1
                    passed += bool(ref)
    print("Modular equations: cases", tests, "solvable", passed)


def period_test():
    cases = base_failures = 0
    for h in range(1, 11):
        for d in range(-14, 15):
            if not d:
                continue
            g = gcd(h, d)
            a, b = d // g, h // g
            r = abs(a)
            d0 = abs(d)
            while gcd(d0, r) > 1:
                d0 //= gcd(d0, r)
            bad_mod = abs(d) // d0
            # Starting at D itself can leave a proper period.
            if a % bad_mod:
                base_failures += 1
            if (h, d) == (2, 4):
                assert a % bad_mod == 2
            # Include positive and negative edges with the right total.
            weights = [(-1)**i * (i+1) for i in range(h-1)]
            weights.append(d-sum(weights))
            cycle = [(i, (i+1) % h, w) for i, w in enumerate(weights)]
            smaller = 1
            old = (0,) * h
            for n in range(6):
                j = r**(n+1)
                m = d0 * j
                q = (a * pow(b*d0, -1, j) % j) * d0
                u = potentials(h, cycle, q, m)
                assert 0 <= q < m and q * smaller % m == 0
                assert all((x-y) % smaller == 0 for x, y in zip(u, old, strict=True))
                assert (h*q - d) % m == 0
                for i, z, w in cycle:
                    assert (u[i] + q - w - u[z]) % m == 0
                cases += 1
                smaller, old = m, u
    assert base_failures
    print("Cycle levels", cases, "bad unadjusted bases", base_failures)


def colours():
    tests = 0
    for m in range(2, 6):
        # -1 denotes X, others Z_j.
        palette = range(-1, m)
        for n in range(4):
            for b, w, *v in product(palette, repeat=n+2):
                fb = -1 if b < 0 else (b+1) % m
                for k in range(1, 4):
                    delta = [fb, b] * k
                    # Enough letters on both sides to reach the constant tail.
                    word = v + [w] * len(delta)
                    assert (word == (delta + word)[:len(word)]) == (
                        b == w == -1 and all(z == -1 for z in v))
                    tests += 1
    print("Finite tail comparisons", tests)


if __name__ == "__main__":
    examples()
    stream()
    small_graphs()
    period_test()
    colours()
