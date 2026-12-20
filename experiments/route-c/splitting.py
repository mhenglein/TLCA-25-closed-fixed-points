"""Finite countertests for route-c-splitting.md. No unbounded verdict."""
from itertools import product
from beta import parse
from elimination import normalize
from orbits import apply


def words(n):
    return [''.join(bits) for bits in product('01', repeat=n)]


def nodes(n):
    return [w for j in range(n + 1) for w in words(j)]


def paths(n):
    # A bit at i is forbidden once its computation has halted by the stage.
    bans = [(0, '1', 3), (1, '0', 5), (3, '0', 6)]
    return {w for w in nodes(n)
            if all(len(w) < stage or w[i] != bit for i, bit, stage in bans)}


def redirects():
    # All ternary tables with a two-sided unit 0, no other equations.
    total = 0
    for n in range(7):
        tree = paths(n)
        assert all(w[:-1] in tree for w in tree)
        targets = [None] + sorted(w for w in tree if len(w) == n)
        assert len(targets) >= 2
        for other in product(range(3), repeat=4):
            table = ((0, 1, 2), (1, *other[:2]), (2, *other[2:]))
            for v, t in product(targets, range(3)):
                val = {}
                for w in reversed(nodes(n)):
                    if w not in tree or len(w) == n:
                        val[w] = t if w == v else 0
                    else:
                        val[w] = table[val[w+'0']][val[w+'1']]
                    assert val[w] == (t if v is not None and v.startswith(w) else 0)
                total += 1
    print(total, "blank or single-path replies on 81 ternary tables")
    # Two selected leaves would fail for XOR, even though both axes hold.
    xor = parse("λp q.p (q (λx y.y) (λx y.x)) q")
    a, b = parse("λx y.x"), parse("λx y.y")
    for i,j in product(range(2), repeat=2):
        assert normalize(apply(xor, (b,a)[i], (b,a)[j])) == (b,a)[i ^ j]
    assert normalize(apply(xor, a, a)) == b
    print("XOR refutes a two-leaf reply, checked by both beta reducers")


def covers():
    # Finite model: terminal vertices stand for infinite unary continuations.
    # Test every marked subset of the seven nodes through depth two.
    # A parent equation alone does not imply a child equation by this rule.
    # XOR(1,1)=0 witnesses the gap.
    assert (1 ^ 1) == 0 and (1 ^ 0) != 0
    count = 0
    for n in range(2, 7):
        tree = paths(n)
        for mask in product(range(2), repeat=7):
            marked = {w for w, hit in zip(nodes(2), mask) if hit}
            # Forward proof from dead nodes and the two-child rule.
            # An assumption about an open set includes ALL nodes inside it.
            closure = {w for w in nodes(n)
                       if w not in tree or any(w.startswith(u) for u in marked)}
            for w in reversed(nodes(n-1)):
                if w+'0' in closure and w+'1' in closure:
                    closure.add(w)
            # Independent falsification by one surviving terminal.
            survivors = [u for u in words(n) if u in tree
                         and not any(u.startswith(w) for w in marked)]
            for w in nodes(n):
                assert (w in closure) == (not any(u.startswith(w) for u in survivors))
                count += 1
    assert '1' in paths(2) and not any(w.startswith('1') for w in paths(3) if len(w)==3)
    print(count, "finite cover comparisons including delayed deaths")


if __name__ == "__main__":
    redirects()
    covers()
