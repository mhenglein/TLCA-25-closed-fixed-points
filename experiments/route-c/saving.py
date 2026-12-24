"""Directed joins. Check guard syntax, then compare two ordered forest searches."""
from functools import cache
from random import Random

from spine_growth import I, K, O, advance, num, parse, reducts

W = '(λx.x x)'
R = '(λd x.d x x)'
D = f'(λz.z {I} (z {I}))'
BACK = f'(λu w.w {D} {I} {R})'
# Invalid and valid stand-ins with a common protected default.
BAD = f'(λu w.w (u {I} {W} {W}) {I})'
GOOD = f'(λu w.w (u {I} {K} {I} (u {I} {W} {W})) {I})'


def contains(t, a):
    return t == a or isinstance(t, tuple) and any(contains(u, a) for u in t)


def guards():
    all_stops, all_ends = {}, {}
    for i in range(8):
        for code in (BACK, BAD, GOOD):
            x = parse(f'{num(i)} {I} {code} {num(i)} {K}')
            ends = reducts(x)
            stops = {advance(x, n) for n in range(i+2)}
            assert len(stops) == i+2
            assert parse(I if code == GOOD else O) in ends
            if code == BAD:
                assert all(contains(t, parse(W)) for t in ends)
            if code == BACK:
                assert all(not contains(t, parse(W)) for t in stops)
            all_stops[i, code] = stops
            all_ends[i, code] = ends
    checks = 0
    for (i, a), stops in all_stops.items():
        for (j, b), ends in all_ends.items():
            if BACK in (a, b) and (a, i) != (b, j):
                assert stops.isdisjoint(ends)
                checks += 1
    print(checks, "directed guard exclusions with two beta reducers")


def leaf(x):
    return (x, ())


def search(levels, limit, fits, short):
    """A tree is (current root, existing children). Right side starts bare."""
    @cache
    def ok(i, left, y):
        x, children = left
        if i == levels:
            return not children and fits(x, y)
        if short and i == limit:
            assert not children
            if fits(x, y):
                return True
            return any(fits(('v', j), y) and fits(x, ('u', j))
                       for j in range(i, levels))
        v, u = ('v', i), ('u', i)
        old = (leaf(x),) + children
        if short:
            # One new common front. Old target can go just outside either end.
            for r in range(len(old)+2):
                row = (leaf(v),) + old + (leaf(u),)
                if all(ok(i+1, s, v if k < r else u if k > r else y)
                       for k, s in enumerate(row)):
                    return True
            return False
        # Independent brute search. Try 0..3 additional children at each end,
        # including direct root comparisons and redundant insertions.
        for a in range(4):
            for b in range(4):
                row = (leaf(v),)*a + old + (leaf(u),)*b
                for r in range(len(row)):
                    if not fits(row[0][0], y if r == 0 else v):
                        continue
                    if all(ok(i+1, row[k], v if k < r else u if k > r else y)
                           for k in range(1, len(row))):
                        return True
        return False
    return ok


def controls():
    rng = Random(151)
    total = wins = 0
    # Random directed tables. Beyond the cut a fresh left back can meet
    # only its own back and a fresh left front cannot meet any back.
    for cut in range(1, 4):
        levels = cut + 3
        raw = [(name, i) for i in range(levels) for name in ('u', 'v')]
        old = list('abc')
        for _ in range(25):
            edges = {(x, x) for x in raw}
            for x in raw + old:
                for y in raw + ['P']:
                    if x in raw and x[1] >= cut:
                        if x[0] == 'u' or y == 'P' or y[0] == 'u':
                            continue
                    if rng.randrange(4) == 0:
                        edges.add((x, y))
            fits = lambda x, y: (x, y) in edges
            brute = search(levels, cut, fits, False)
            fast = search(levels, cut, fits, True)

            def tree(depth):
                return (rng.choice(old), tuple(tree(depth-1)
                        for _ in range(rng.randrange(4) if depth else 0)))

            for _ in range(30):
                t = tree(cut-1)
                for y in ['P'] + raw[:2*cut]:
                    # Only P is an initial query. Test earlier demands at the cut.
                    i, left = (0, t) if y == 'P' else (cut, leaf(t[0]))
                    answer = brute(i, left, y)
                    assert answer == fast(i, left, y), (cut, left, y, answer)
                    wins += answer
                    total += 1
    print(total, "ordered comparisons agree,", wins, "positive")


def fans():
    # L costs too much, H is already a common reduct. O is the old dark input.
    def fits(x, y):
        if x in ['H', 'L']:
            return y == 'P' and x == 'H' or y[0] == 'v'
        if x == 'O':
            return y[0] == 'u'
        return x == y

    for short in [False, True]:
        ok = search(4, 2, fits, short)
        for n in range(1, 9):
            for mask in range(1 << n):
                row = ['H' if mask >> k & 1 else 'L' for k in range(n)]
                t = row[0], tuple(map(leaf, row[1:]+['O']))
                assert ok(0, t, 'P') == (row[-1] == 'H')
    print("510 fan configurations in both searches")


if __name__ == '__main__':
    guards()
    controls()
    fans()
