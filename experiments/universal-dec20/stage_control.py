"""Finite controls for the waiting operator and two inspections in §§132–135.

This simulates a small bounded predicate. It does not give a test
for infinite waiting or for arbitrary X. A cap failure is UNKNOWN.
"""
from collections import Counter
from random import Random

from cuts import I, O, app, lam, redexes, visits
from frames import K, J, C, head, normal, normalize, stats
from replay import nodes, graft
from self_row import ski
from state_calls import Calls, code, leaf

counts = Counter()
false = lam(2, 0)
yes = K
# A driver whose three parameters are used by the first scan, then
# the numeral traversal, then the program read.
d, p, n = 2, 1, 0
driver = lam(3, app(p, J, I, I, I, app(n, I, I, app(p, J, C, K, I, d, p, n))))
successor = lam(3, (1, app(2, 1, 0)))


def numeral(j):
    body = 0
    for _ in range(j+1):
        body = 1, body
    return lam(2, body)


def pick(i, r):
    return lam(r, r-1-i)


def check(delay):
    # N_j=church(j+1). Stop iff j >= delay.
    a = delay + 2
    ring = [pick(i, a) for i in range(a)]
    step = lam(1, app(0, *ring[1:], ring[-1]))
    return lam(1, app(0, step, ring[0], *([false]*(a-1)), yes))


def op(delay, release):
    return lam(3, app(p, J, I, I, I,
                      app(n, I, I, app(check(delay), n, release,
                                       app(d, d, p, (successor, n))))))


def stage(program, j):
    return app(driver, driver, program, numeral(j))


def tests():
    assert normal(driver)
    for delay in range(4):
        for j in range(6):
            assert normalize((check(delay), numeral(j)), 100) == (
                yes if j >= delay else false)
            assert normalize((successor, numeral(j)), 12) == numeral(j+1)
            counts['steps'] += 1


def target(k):
    # Any normal field works. They are not used at the head.
    ds = list(range(k, 0, -1))
    c = app(0, *ds, 0)
    h = lam(k+1, (c, c))
    q = [lam(i+1, 0) for i in range(k)]
    c = app(0, *q, 0)
    ready = (lam(1, (c, c)), h)
    body = app(h, *q, h)
    assert normal(h) and normal(ready[0])
    assert head(body, k) == ready
    assert head(ready, 1) == (body, body)
    # Follow the left branch through four activations and check all the
    # untouched right children by syntax, then descend right instead.
    for turn in (0, 1):
        term, pos = ready, ()
        for _ in range(4):
            term = head(term, 1, pos)
            pos += (turn,)
            term = head(term, k, pos)
        r = ready
        for _ in range(4):
            r = (body, r) if turn else (r, body)
        assert term == r
        counts['directions'] += 1
    return body


def masked(t, qs):
    for i, pos in enumerate(qs):
        t = graft(t, pos, app(-1, *([-2]*(i % 3))))
    return t


def enter(t, want, extended=False):
    bound = 400000
    machine = Calls()
    machine.fuel = bound
    h, saved = machine.wh(leaf(t), ([leaf(-3)]*6 + [leaf(-4)]) if extended else [])
    counts['visits'] += bound-machine.fuel
    if want:
        assert h == -1
        counts['blocked'] += 1
        if extended:
            assert len(saved) >= 7
            counts['reserved'] += 1
    else:
        assert h == ("binder" if not extended else -4)
        counts['released'] += 1


def scan(delay, j, value, each=False, extended=False):
    # A stale pending operand at its use site must also cause rejection.
    program = code(ski(op(delay, value)))
    t = stage(program, j)
    assert list(redexes(t)) == [(0, 0)]
    all_pos = list(nodes(t))
    touched = set()
    for l, e in enumerate(visits(t, 400000), 1):
        touched.add(e.pos)
    assert e.kind == "display", "UNKNOWN traversal cap"
    counts['stages'] += 1
    counts['raw_visits'] += l
    counts['sites'] += len(all_pos)
    counts['unused'] += len(set(all_pos)-touched)
    missing = set(all_pos)-touched
    if j+1 < delay:
        assert not missing
    elif j < delay:
        # The second driver is active only on the release round.
        # Its saved driver is then erased.
        assert missing == {(0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1)}
    else:
        assert missing == {(0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1)} | {
            (0, 0, 1) + z for z in nodes(driver)}
    enter(t, False, extended)
    if each:
        for pos in all_pos:
            enter(masked(t, [pos]), pos in touched, extended)
            counts['single'] += 1
    rng = Random(250132+100*delay+j)
    for _ in range(48):
        ps = []
        for p in rng.sample(all_pos, 7):
            if all(p[:len(q)] != q and q[:len(p)] != p for q in ps):
                ps.append(p)
        enter(masked(t, ps), bool(touched.intersection(ps)), extended)
        counts['sets'] += 1


def power(g, x, n):
    for _ in range(n):
        x = g, x
    return x


def displays(k, z):
    # Direct (394) with a prescribed positive or zero depth. All
    # left siblings are copies of this same idempotent zero.
    for d in range(4):
        y = power(z, z, d)
        for m in (1, 2, 3):
            t = y
            for j in range(2*m):
                t = head(t, k+1, (1,)*(d+j))
                if j+1 in (m, 2*m):
                    assert t == power(z, y, j+1)
                    counts['paths'] += 1


def reject(k):
    # Stable Omega on the left in place of a permanent stage.
    # These test the exact application widths, not self-reference.
    r = k+5

    def prefix(j):
        return app(O, *([I]*j))

    g = prefix(r)
    driver_y = lam(1, (g, (0, 0)))
    x = driver_y, driver_y
    gx = g, x
    assert head(x, 1) == gx

    def run(q, args, v, rounds):
        m = lam(1, app(0, *args, v, x))
        assert head((m, q), 1+rounds) == gx

    fields = [I]*k
    for i in range(k+1):
        run(lam(i, prefix(r-k-1+i)), fields, I, i)
        counts['partial'] += 1
    run(lam(k+1, g), fields, 0, k+1)
    counts['bodies'] += 1
    q = lam(k+1, app(0, *fields, I, I))
    run(q, fields, prefix(r-k-2), k+1)
    counts['first_saved'] += 1
    if k:
        q = lam(k+1, app(0, *fields, k, I))
        run(q, [prefix(r-k-3)]+fields[1:], 0, 2*(k+1))
        counts['second_saved'] += 1


if __name__ == "__main__":
    tests()
    values = [target(k) for k in range(5)]
    for k, z in enumerate(values):
        displays(k, z)
        reject(k)
    scan(1, 0, lam(6, values[1]), True)
    scan(1, 1, lam(6, values[1]), True)
    scan(3, 0, lam(6, values[0]))
    scan(3, 3, lam(6, values[0]))
    scan(2, 0, lam(6, I), False, True)
    scan(2, 2, lam(6, I), False, True)
    print(dict(sorted(counts.items())), dict(stats))
