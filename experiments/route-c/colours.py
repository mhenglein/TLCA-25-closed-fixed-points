"""Attack the finite feedback construction. Only finite tests, on the full shift."""
from itertools import product
from beta import parse, steps
from orbits import apply, reduce_at
from elimination import normalize

bits = (0, 1)


def words(d):
    return tuple(product(bits, repeat=d))


def run(step, q, w):
    for b in w:
        q = step(q, b)
    return q


def sections(rows, d):
    # Independent enumeration of tables on the last d bits, new states only.
    for values in product(range(2, len(rows)), repeat=2**d):
        h = dict(zip(words(d), values))
        if all(rows[h[w]][b] == h[(w+(b,))[1:]] for w in h for b in bits):
            yield h


def stationary(step, q):
    # A section taking value q on the all-zero past requires this loop.
    if step(q, 0) != q:
        return False
    # Its image would be precisely all states reachable from q. On every
    # sufficiently long common suffix, all pairs in the image must merge.
    image = {q}
    while True:
        more = {step(x, b) for x in image for b in bits} - image
        if not more:
            break
        image |= more
    pairs = {(x, y) for x in image for y in image if x != y}
    while pairs:
        more = {(step(x, b), step(y, b)) for x, y in pairs for b in bits
                if step(x, b) != step(y, b)}
        if more == pairs:
            return False
        assert more < pairs
        pairs = more
    return True


def check(rows, d, tables):
    def start(q):
        return q if q < 2 else (q, ())

    def step(state, b):
        if isinstance(state, int):
            return state
        q, history = state
        q = rows[q][b]
        if q < 2:
            return q
        w = (history + (b,))[-d:]
        if len(w) == d and any(q == h[w] for h in tables):
            return 0
        return q, w

    seen = set()
    early = 0
    for q in range(2, len(rows)):
        for w in words(d+1):
            for j in range(d+2):
                x = run(step, start(q), w[:j])
                seen.add(x)
                if j:
                    y = run(step, start(rows[q][w[0]]), w[1:j])
                    if j == d:
                        early += x != y
                    if j == d+1:
                        assert x == y
    assert all(step(x, b) in seen for x in seen for b in bits)
    return early, any(stationary(step, q) for q in seen if isinstance(q, tuple))


def machines():
    old = ((0, 0), (1, 1))
    hits = early = 0
    for a, b, c, e in product(range(4), repeat=4):
        rows = old + ((a, b), (c, e))
        tables = list(sections(rows, 2))
        assert len(tables) == sum(stationary(lambda u, i: rows[u][i], q)
                                  for q in (2, 3))
        hits += len(tables)
        failures, bad = check(rows, 2, tables)
        assert not bad
        early += failures
    assert early
    print("256 two-row systems,", hits, "new sections,", early,
          "differences before the last step")
    # A memory-one search misses the section storing the last two letters.
    rows = old + ((2, 3), (4, 5), (2, 3), (4, 5))
    assert not list(sections(rows, 1))
    assert check(rows, 1, [])[1]
    tables = list(sections(rows, 2))
    assert len(tables) == 1 and not check(rows, 2, tables)[1]
    print("Short-memory countertest and corrected reset passed")


def histories():
    checked = 0
    for n in range(1, 5):
        for r in range(2*n+2):
            # Unknown tail represented by formal tokens. Lookup is delayed.
            s = tuple("s"+str(i) for i in range(r))
            for b in bits:
                for v in words(max(n-r-1, 0)):
                    new = ((b,)+s)[:r+1][::-1]
                    old = s[:r][::-1]
                    assert (new+v)[:n] == (old+(b,)+v)[:n]
                    checked += 1
    print(checked, "history address identities")


def panels():
    # Finite control. Both guards pass, state updates overwrite the index
    # with a selector, and the state argument is retained unchanged.
    pair = "λx y s k.k (x s) (y s)"
    tags = ("λx y.x", "λx y.y")
    i = parse("λx.x")
    body = (f"i (λh.{pair}) i "
            f"(r r i (i (λh n.{tags[0]}) i n)) "
            f"(r r i (i (λh n.{tags[1]}) i n))")
    r = parse("λr i n."+body)
    seed = (r, r)
    assert len(list(steps(seed))) == 1
    # C0, under an extra binder for z. Each step is checked by two reducers.
    c = parse("λz i n.z n")
    for depth in range(1, 4):
        template = parse("λc z i n."+body.replace("r r", "(c z)"))
        c = reduce_at((template, c), ())
        for w in words(depth):
            term = (apply(c, 0, i, i, i, *(parse(tags[b]) for b in w)),)
            assert normalize(term) == (apply(0, parse(tags[w[-1]]), i),)
    print("Normal generator and cut projections passed with two reducers")


if __name__ == "__main__":
    machines()
    histories()
    panels()
