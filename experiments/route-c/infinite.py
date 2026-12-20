"""Finite controls for route-c-infinite.md. These are not beta models."""

from itertools import product


def converse(r):
    return {(y, x) for x, y in r}


def compose(r, s):
    return {(x, z) for x, y in r for t, z in s if y == t}


def star(r):
    # The inputs already contain all identities.
    while True:
        more = compose(r, r) - r
        if not more:
            return r
        r = r | more


def check_exchange():
    points = range(3)
    ids = {(x, x) for x in points}
    rest = sorted(set(product(points, repeat=2)) - ids)
    relations = [ids | {edge for edge, bit in zip(rest, bits) if bit}
                 for bits in product((False, True), repeat=len(rest))]
    good = failures = 0
    for r, s in product(relations, repeat=2):
        paths = star(r | converse(s))
        forks = compose(converse(star(s)), star(r))
        assert forks <= paths
        if compose(r, converse(s)) <= compose(converse(s), r):
            assert forks == paths
            good += 1
        elif paths != forks:
            failures += 1
    # A single pin, used with both signs, always connects the endpoints.
    fan = ids | {(0, 2), (1, 2)}
    assert (0, 1) in star(fan | converse(fan))
    assert (0, 1) not in compose(converse(star(fan)), star(fan))
    print(len(relations)**2, "pairs,", good, "pass exchange,",
          failures, "fail sorting without it")


def check_predecessor():
    # Generate K_t by all unary selfmaps preserving a preorder P.
    # Reachability is computed independently by expanding a frontier.
    points = range(4)
    ids = {(x, x) for x in points}
    free = sorted(set(product(points, repeat=2)) - ids - {(0, 1)})
    maps = list(product(points, repeat=4))
    tested = 0
    for bits in product((False, True), repeat=len(free)):
        p = ids | {edge for edge, bit in zip(free, bits) if bit}
        if compose(p, p) - p or not {(2, 0), (2, 1), (0, 3), (1, 3)} <= p:
            continue
        ops = [f for f in maps if all((f[x], f[y]) in p for x, y in p)]

        def steps(t):
            return {(f[i], f[t]) for i in (0, 1) for f in ops}

        allowed = steps(3) | converse(steps(2))
        seen = {0}
        for _ in points:
            seen |= {v for u, v in allowed if u in seen}
        assert 1 not in seen
        tested += 1
    assert tested
    print(tested, "predecessor cases checked")


if __name__ == "__main__":
    check_exchange()
    check_predecessor()
