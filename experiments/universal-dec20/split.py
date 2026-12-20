"""Check §§20–22 on finite equations and the actual index changes.

All gate applications are uninterpreted. Congruence on the finite ground
subterms tests the algebraic step. It does not simulate waits or beta search.
"""
from collections import Counter
from itertools import combinations, product

stats = Counter()


def circuit(shared=True, crossed=False):
    """Two projections of P. X and Z use the same selector only if shared."""
    a, b, t, r, v, w = "abtrvw"
    rules = {}
    for gate, i, j in (("T", t, r), ("U", r, t), ("V", v, w), ("W", w, v)):
        rules[gate+"1"] = ((gate, a, i, b, j), a)
        rules[gate+"2"] = ((gate, i, b, j, a), b)

    for name, i, j in (("X", a, b), ("Z", t, r)):
        z = ("P" if shared else name, i, j)
        first, second = ("1", z), ("2", z)
        h = ("V", first, b, second, a)
        k = ("W", a, second, b, first)
        rules[name+"1"] = (first, ("T", i, h, j, k))
        rules[name+"2"] = (second, ("U", k, j, h, i))
        if name == "X":
            rules["t"], rules["r"] = (t, h), (r, k)
        else:
            rules["v"], rules["w"] = (v, first), (w, second)
            if crossed:
                rules["v"], rules["w"] = (v, second), (w, first)
    return rules


def subterms(t):
    yield t
    if isinstance(t, tuple):
        for c in t[1:]:
            yield from subterms(c)


def collide(eqs):
    """Saturate ground equalities by congruence, without injectivity."""
    terms = sorted({u for sides in eqs.values() for t in sides
                    for u in subterms(t)} | {"a", "b"}, key=str)
    cls = dict(zip(terms, range(len(terms))))
    while True:
        before = len(set(cls.values()))
        def merge(l, r):
            lo, hi = sorted((cls[l], cls[r]))
            if lo != hi:
                for t in terms:
                    if cls[t] == hi:
                        cls[t] = lo
        for l, r in eqs.values():
            merge(l, r)
        seen = {}
        for t in terms:
            if isinstance(t, tuple):
                key = (t[0], tuple(cls[x] for x in t[1:]))
                merge(seen.setdefault(key, t), t)
        if len(set(cls.values())) == before:
            return cls["a"] == cls["b"]


def diagonal():
    eqs = circuit()
    assert collide(eqs)
    assert not collide(circuit(shared=False))
    assert not collide(circuit(crossed=True))
    for omit in eqs:
        assert not collide({k: v for k, v in eqs.items() if k != omit}), omit
        stats["single_law_deletions"] += 1
    # A non-shared fixed point argument could wrongly force equality here.
    for t, r in product("ab", repeat=2):
        args = [("a", t, "b", r), (t, "b", r, "a")]
        assert args[0] != args[1]
        stats["separate_inputs"] += 1


def diff(left, right):
    return {(x, y) for x, y in zip(left, right) if x != y}


def rev(edges):
    return {(y, x) for x, y in edges}


def patterns():
    left, right = "apbp", "pbpa"
    four = diff(left, right)
    assert len(four) == 4
    rows = {}
    for k in range(1, 4):
        for js in combinations(range(4), k):
            name = "".join(str(j+1) for j in js)
            row = "".join(right[j] if j in js else left[j] for j in range(4))
            assert diff(left, row) < four and diff(row, right) < four
            rows[name] = row
    assert len(set(rows.values())) == 14
    # Test all directed proper omissions, including the single empty list.
    for bits in product((0, 1), repeat=4):
        if all(bits):
            continue
        edges = [e for e, flag in zip(sorted(four), bits) if flag]
        leftover = [diff([x.replace("p", pin) for x, _ in edges],
                         [y.replace("p", pin) for _, y in edges]) for pin in "ab"]
        assert any(len(es) <= 1 for es in leftover)
        stats["proper_subsets"] += 1

    fall = {}
    for name, row in rows.items():
        for pin, target in product("ab", (left, right)):
            if row.replace("p", pin) == target.replace("p", pin):
                fall[name] = (pin, target)
    expected = {"13": "pppp", "24": "abba", "12": "pbbp", "34": "appa"}
    assert {s: v for s, v in rows.items() if s not in fall} == expected
    for first, second in product(rows, repeat=2):
        if first in fall or second in fall:
            i, j = (first, second) if first in fall else (second, first)
            pin, target = fall[i]
            assert rows[i].replace("p", pin) == target.replace("p", pin)
            needed = diff(rows[j], right) if target == left else diff(left, rows[j])
            assert needed < four
            stats["endpoint"] += 1
            continue
        l = diff(left, rows[first]) | diff(right, rows[first])
        r = diff(rows[second], left) | diff(rows[second], right)
        assert len(l) == len(r) == 2
        if first != second:
            assert l | r < four
            stats["common_reply"] += 1
            continue
        assert l | r == four and rev(l) == r
        split = l | {(i.replace("p", "q"), j.replace("p", "q")) for i, j in r}
        if first in ("13", "24"):
            base = {("a", "p"), ("b", "p"), ("q", "a"), ("q", "b")}
            stats["inward_outward"] += 1
        else:
            base = {("a", "p"), ("p", "b"), ("b", "q"), ("q", "a")}
            stats["two_paths"] += 1
        assert split == base or split == rev(base)

    # At one shared pin the two directions really are all present.
    assert all(diff(left, row) | diff(row, right) == four for row in rows.values())
    assert sum(stats[k] for k in ("endpoint", "common_reply",
               "inward_outward", "two_paths")) == 14**2


if __name__ == "__main__":
    diagonal()
    patterns()
    print(dict(sorted(stats.items())))
