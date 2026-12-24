"""Attack the serial-cost claim in route-c-spine.md. No installed printer."""
from itertools import product
from beta import app, lam, parse, steps, subst
from adjacent import development
from normalization import erase

A = parse("λr u k.k (r r (λs.s u))")
U = parse("λr s.s (r r)")
I = parse("λx.x")
# A field stub with a permanent neutral parent and a dummy final exit.
L = parse("λv a.a v")
DROP = parse("λv a.a")


def wrap(u, n):
    # u closed
    for _ in range(n):
        u = ((0, u),)
    return u


def read(n, last=L, seed=(U, U)):
    w = ((A, A), seed)
    for _ in range(n):
        w = w, I
    return w, last


def front(t):
    stack = []
    while app(t):
        t, x = t
        stack.append(x)
    assert stack and lam(t)
    v = subst(t[0], stack.pop())
    while stack:
        v = v, stack.pop()
    return v


def exit_tests():
    for n in range(33):
        w = read(n)
        for _ in range(4*(n+1)):
            w = front(w)
        assert w == wrap(((A, A), wrap((U, U), n+1)), 1)
        # Independent expansion of the seed, then carry one more cell.
        seed = (U, U)
        for j in range(n):
            seed = next(steps(seed))[1]
        assert seed == wrap((U, U), n)
        other = read(0, seed=seed)
        for _ in range(4):
            other = front(other)
        assert w == other
        # Dropping the register allows one normalization at every length.
        v = read(n, DROP)
        for _ in range(4*(n+1)):
            v = front(v)
        assert v == I and not list(steps(v))
    print("33 exact joins, erasing control normalizes in one batch")


def full():
    for n in range(21):
        t = read(n)
        for j in range(4*n+9):
            if lam(t):
                break
            t = development(t)
        assert lam(t) and j >= n+1
    print("21 full-development races passed")


def count(t, leaf):
    if t == leaf:
        return 1
    return 0 if isinstance(t, int) else sum(count(v, leaf) for v in t)


def interleavings():
    # Replace seed by closed I. Track actual created constructors by
    # counting λs.s ... occurrences outside the unspent A halves.
    def cells(t):
        if isinstance(t, int) or t == A:
            return 0
        return (int(lam(t) and app(t[0]) and t[0][0] == 0)
                + sum(cells(v) for v in t))

    tested = binders = 0
    for n in range(4):
        seen = set()
        layer = {read(n, seed=I)}
        for depth in range(4*(n+1)+3):
            nxt = set()
            for t in layer:
                assert count(t, (A, A)) == 1
                if lam(t):
                    assert depth >= 4*(n+1)
                    assert cells(t) >= n+2  # includes L's λa.a v
                    binders += 1
                for _, v in steps(t):
                    if v not in seen:
                        nxt.add(v)
                tested += 1
            seen.update(layer)
            layer = nxt - seen
    assert binders
    print(tested, "distinct reducts,", binders, "binder endpoints")


def sum_binders(t, pos):
    depth = 0
    for i in pos:
        depth += lam(t)
        t = t[i]
    return depth


def blocked():
    # Actual box constructor uses free index 0, shifted under binders.
    def half(bits):
        x, y = ["(b r)" if v else "r" for v in bits]
        return f"(λr u k.k ({x} {y} (λs.s u)))"
    totals = [0]*5
    for p in product((0, 1), repeat=6):
        t = parse(f"λb.{half(p[:2])} {half(p[2:4])}")[0]
        if p[4]:
            t = (0, t[0]), t[1]
        if p[5]:
            t = t[0], (0, t[1])
        assert erase(t) == (A, A)
        opened = 0
        for _ in range(24):
            edge = next(steps(t), None)
            if edge is None:
                break
            pos, v = edge
            r = t
            for child in pos:
                r = r[child]
            if erase(r, sum_binders(t, pos)) == (A, A):
                opened += 1
            t = v
            if opened == 4:
                assert not any(p)
                break
        else:
            raise AssertionError(p)
        totals[opened] += 1
    assert all(totals)
    print("64 operator/argument guard patterns, 0/1/2/3/still live", totals)


# Run the same calculation with the actual D and a different normal code.
J = "(λu v.u v)"
C = "(λu v w.u w (v w))"
K = "(λu v.u)"
ID = "(λu.u)"
D = parse(f"λr q.q {J} {ID} {ID} {ID} (q {J} {C} {K} {ID} r (r r q))")
Q_ALT = parse(f"λj c k i.k {ID} (λu.{ID}) (λe r u h.h (r (λs.s e u)))")
CALL = ((D, D), Q_ALT)


def actual():
    assert not list(steps(D)) and not list(steps(Q_ALT))
    u = parse(f"λr s.s (λr q.q {J} {ID} {ID} {ID} (q {J} {C} {K} {ID} r (r r q))) (r r)")
    seed = u, u
    ns = 0
    for n in range(17):
        t = CALL, seed
        for _ in range(n):
            t = t, I
        t = t, L
        opened = 0
        for _ in range(48*(n+1)):
            if lam(t):
                break
            head = t
            while app(head[0]):
                head = head[0]
            opened += head == (D, D)
            t = front(t)
        assert opened == n+1
        cells = seed
        for _ in range(n+1):
            cells = (((0, D), cells),)
        assert t == wrap((CALL, cells), 1)
        ns += opened
    print("17 literal D runs,", ns, "activations and stored tags")


if __name__ == "__main__":
    exit_tests()
    full()
    interleavings()
    blocked()
    actual()
