"""Finite controls for notes/product-paths.md. No lambda-term search."""
from itertools import combinations, product
import sys


def subsets(seq):
    for n in range(len(seq) + 1):
        yield from combinations(seq, n)


def overlay():
    nodes = ["", "0", "1", "00", "01", "10", "11"]

    def meet(x, y):
        return x.startswith(y) or y.startswith(x)

    sides = [s for s in subsets(nodes)
             if not any(meet(x, y) for x, y in combinations(s, 2))]
    count = 0
    for left, right in product(sides, repeat=2):
        # Maximal possible forced sets. This overestimates both sets.
        first = {l for l in left if not any(l.startswith(r) for r in right)}
        second = {r for r in right if not any(r.startswith(l) for l in left)}
        for edges in subsets([(l, r) for l in left for r in right if meet(l, r)]):
            # Propagate the first colour without assuming the star lemma.
            red_l, red_r = set(first), set()
            while True:
                prev = len(red_l) + len(red_r)
                red_r.update(r for l, r in edges if l in red_l)
                red_l.update(l for l, r in edges if r in red_r)
                if len(red_l) + len(red_r) == prev:
                    break
            assert red_r.isdisjoint(second)
            assert all((l in red_l) == (r in red_r) for l, r in edges)
            for l, r in edges:
                assert (sum(x == l for x, _ in edges) == 1 or
                        sum(y == r for _, y in edges) == 1)
            count += 1
    print(f"tree overlays {count}")


# Lexicographic order, second entry the negative count.
BOTTOM = (-float("inf"), 0)
TOP = (0, 0)
VALUES = (BOTTOM, (-2, -1), (-1, -2), (-1, -1), TOP)


def mul(x, y):
    if x[0] != y[0]:
        return min(x, y)
    return (x[0], x[1] + y[1])


def top(grade):
    return (grade, 0 if grade in (-float("inf"), 0) else -1)


def middle(u, v, m):
    return sorted((u, v, m))[1]


def level(x, n):
    return max(-n, x[0]) + n


def grade(d):
    a, b, f, c = [v[0] for v in d[:4]]
    l = [v[0] for v in d[4:9]]
    r = [v[0] for v in d[9:]]
    return min(max(min(l), min(r)), max(l[4], c), max(r[0], a),
               max(min(a, b), min(l[1], f)), max(min(b, r[3]), min(f, c)))


def leq(xs, ys):
    return all(x <= y for x, y in zip(xs, ys, strict=True))


class Rules:
    def __init__(self, pins):
        i, j, k = pins
        self.l0 = (i, i, j, j, k)
        self.r0 = (i, j, j, k, k)
        self.m = mul(mul(i, j), k)

    def left(self, l):
        x, y, z, w, c = l
        value = mul(middle(mul(x, z), mul(y, w), self.m), c)
        return (x, z, w, c) + l + self.r0, value

    def right(self, r):
        a, x, y, z, w = r
        value = mul(a, middle(mul(x, z), mul(y, w), self.m))
        return (a, x, y, w) + self.l0 + r, value

    def extend(self, d):
        a, b, f, c = d[:4]
        u, v, w, x, y = d[4:9]
        upper = [top(grade(d))]
        if leq(d[9:], self.r0):
            upper.append(self.left((max(u, a), v, max(w, b), max(x, f), max(y, c)))[1])
        u, v, w, x, y = d[9:]
        if leq(d[4:9], self.l0):
            upper.append(self.right((max(u, a), max(v, b), max(w, f), x, max(y, c)))[1])
        return min(upper)


def check():
    for a, b, c in product(VALUES, repeat=3):
        assert mul(a, b) == mul(b, a)
        assert mul(a, mul(b, c)) == mul(mul(a, b), c)
        if a <= b:
            assert mul(a, c) <= mul(b, c)
        assert (mul(a, a) == a) == (a in (BOTTOM, TOP))
    count = 0
    for pins in product(VALUES, repeat=3):
        ops = Rules(pins)
        for entries in product(VALUES, repeat=5):
            for d, val in [ops.left(entries), ops.right(entries)]:
                assert grade(d) == val[0] and ops.extend(d) == val
                count += 1
    print(f"prescribed inputs {count}")


def brute():
    examined = edges = 0
    for lo, hi, pins in [
            (BOTTOM, TOP, (TOP, BOTTOM, TOP)),
            ((-1, -2), (-1, -1), ((-1, -1), (-1, -2), (-1, -1))),
            ((-2, -1), (-1, -1), ((-2, -1), (-2, -1), (-1, -1)))]:
        ops = Rules(pins)
        # Index by the input bits. Counts -1 and -2 collide as Python dict keys
        # under hashing, making whole inner-grade cubes needlessly expensive.
        values = []
        # Scan all prescribed upper inputs without the maximum construction.
        required = [f(e) for e in product((lo, hi), repeat=5)
                    for f in (ops.left, ops.right)]
        for d in product((lo, hi), repeat=14):
            ans = ops.extend(d)
            assert ans == min([top(grade(d))] + [v for q, v in required if leq(d, q)])
            assert ans[0] == grade(d)
            values.append(ans)
            examined += 1
        for mask, ans in enumerate(values):
            for j in range(14):
                if mask & (1 << j):
                    continue
                upper = values[mask | (1 << j)]
                assert ans <= upper
                for n in range(1, 5):
                    assert level(upper, n) - level(ans, n) <= level(hi, n) - level(lo, n)
                edges += 1
    print(f"brute extensions {examined}, directed edges {edges}")


def distances():
    # Each finite sample contains a representative of every level.
    for n in range(1, 12):
        sample = [BOTTOM, TOP] + [(-k, -j) for k in range(1, n+2) for j in (1, 2)]
        for low in (-1, 0):
            visited = {BOTTOM}
            for depth in range(1, n + 1):
                visited = {v for v in sample for u in visited
                           if low <= level(v, n) - level(u, n) <= 1}
                assert (TOP in visited) == (depth == n)
    print("directed and symmetric distances 1..11")


LEAN = r"""import Std
namespace ProductPaths

def med (a b c : Bool) := (a && b) || (c && (a || b))

def G (a d f c l1 l2 l3 l4 l5 r1 r2 r3 r4 r5 : Bool) :=
    ((l1 && l2 && l3 && l4 && l5) || (r1 && r2 && r3 && r4 && r5)) &&
    (l5 || c) && (r1 || a) &&
    ((a && d) || (l2 && f)) && ((d && r4) || (f && c))

set_option maxRecDepth 2048
set_option maxHeartbeats 400000 in
theorem left : ∀ (i j k a b c d e : Bool),
    G a c d e a b c d e i j j k k =
    (med (a && c) (b && d) (i && j && k) && e) := by decide

set_option maxHeartbeats 400000 in
theorem right : ∀ (i j k a b c d e : Bool),
    G a b c e i i j j k a b c d e =
    (a && med (b && d) (c && e) (i && j && k)) := by decide

#print axioms left
#print axioms right
end ProductPaths
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        assert not sys.argv[1:]
        overlay()
        check()
        brute()
        distances()
