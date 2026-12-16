"""§78. Exact controls for masses on binary paths and a finite prefix test.

No approximate comparisons. An inconsistent code is an arithmetic
obstruction to the proposed costs, not an example realizing these joins.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product

from check import ap, counts, fields, ident, normal, pair, parse, spine, step
from direct_words import gate, p, sides
from shared_gate import enter, verify
from single_gate import label


stats = Counter()


def words(n):
    return map("".join, product("01", repeat=n))


def weight(c, k):
    return Q(2**len(c), 4**k)


def code_scores(cost):
    assert "" not in cost
    short = {w[:j] for w in cost for j in range(len(w))}
    assert not short.intersection(cost)
    assert all((w+b in cost or w+b in short) for w in short for b in "01")
    assert sum(weight(w, k) for w, k in cost.items()) == 1
    return {w: len(w)-2*k for w, k in cost.items()}


def read(state, b, scores):
    v = state+b
    if v in scores:
        return "", scores[v]
    return v, 0


def cycle_test(cost):
    """Every reachable directed cycle of the paired parser must have sum 0."""
    score = code_scores(cost)
    reached = set()
    todo = [("", read("", i, score)[0]) for i in "01"]
    edges = {}
    while todo:
        u, v = a = todo.pop()
        if a in reached:
            continue
        reached.add(a)
        edges[a] = []
        for i in "01":
            r, p = read(u, i, score)
            s, q = read(v, i, score)
            edges[a].append(((r, s), p-q))
            todo.append((r, s))
    # Every nonzero cycle contains a nonzero simple cycle. Check
    # shortest and longest closed walks through the number of states.
    for a in reached:
        chain = {a: (0, 0)}
        for _ in reached:
            nxt = {}
            for s, (lo, hi) in chain.items():
                for t, d in edges[s]:
                    l, h = nxt.get(t, (lo+d, hi+d))
                    nxt[t] = (min(l, lo+d), max(h, hi+d))
            if a in nxt and nxt[a] != (0, 0):
                return False
            chain = nxt
    return True


def cylinder(w, scores):
    s, z = "", 0
    for b in w:
        s, n = read(s, b, scores)
        z += n
    return Q(2)**z * sum(Q(2)**e for k, e in scores.items() if k.startswith(s))


@lru_cache(None)
def trees(h):
    if not h:
        return (("",),)
    return (("",),) + tuple(tuple("0"+s for s in l) + tuple("1"+s for s in r)
                            for l in trees(h-1) for r in trees(h-1))


def mass(tree, u):
    return sum(2**len(s) if s.startswith(u) else
               Q(2**len(s), 2**(len(u)-len(s))) if u.startswith(s) else 0
               for s in tree)


def read_prices():
    # A full display, with no distinguished choice after it stops,
    # carries equal fractions to each continuation below a stopped leaf.
    for t in trees(3):
        for n in range(4):
            for u in words(n):
                m = mass(t, u)
                assert m == mass(t, u+"0")+mass(t, u+"1")
                if u and t != ("",):
                    sub = tuple(s[1:] for s in t if s[0] == u[0])
                    assert m == 2*mass(sub, u[1:])
                stats["cylinder checks"] += 1
        for i in range(len(t)):
            w = t[i]
            a = t[:i]+(w+"0", w+"1")+t[i+1:]
            for u in words(4):
                expected = 4 if u.startswith(w) else 1
                assert mass(a, u) == expected * mass(t, u)
                stats["opening checks"] += 1


def term_check():
    labels = [parse("λx."+label(ident, "x", side)) for side in sides]

    def fork(a, b):
        return pair(step(ap(labels[0], a)), step(ap(labels[1], b)))

    def children(t):
        for lab, template in zip(fields(t), labels):
            h, args = spine(step(lab[0]))
            assert len(args) == 5 and normal(h) and h == args[0]
            assert args[3][0] == 0
            y = args[3][1]
            assert lab == step(ap(template, y))
            yield y

    def shape(t):
        if t == p:
            assert enter(t, 2) == gate
            stats["gate leaves"] += 1
            return ("",)
        return tuple(str(j)+s for j, x in enumerate(children(t)) for s in shape(x))

    for lab, g in zip(fields(fork(p, p)), fields(gate)):
        h, args = spine(step(lab[0]))
        args[4] = step(args[4])
        assert enter(g[0], 3) == ap(h, *args)
        stats["exposed fields"] += 1
    t = shape(fork(p, fork(p, p)))
    assert t == ("0", "10", "11")
    assert [mass(t, u) for u in ("", "0", "1")] == [10, 2, 8]
    assert mass(t, "0") / Q(mass(t, "")) == Q(1, 5)


def paired_check():
    bad = {"000", "001", "01", "100", "1010", "1011", "11"}
    assert not cycle_test(dict.fromkeys(bad, 3))
    assert cycle_test({w: len(w) for w in bad})
    costs = code_scores(dict.fromkeys(bad, 3))
    for n in range(1, 13):
        u, v = "10"*(2*n), "01"*(2*n)
        assert cylinder(v, costs) == Q(1, 256)**n
        assert cylinder(u, costs) == Q(1, 4)**n
        assert ("0"+u).startswith(v)
        assert cylinder("0"+u, costs) <= cylinder(v, costs)
        assert cylinder(v, costs) < weight("0", n)*cylinder(u, costs)
        stats["ratio witnesses"] += 1
    # All ordered full binary trees with 2 leaves at length 2,
    # 3 at length 3 and 2 at length 4.
    cases = set()
    for split in combinations(list(words(2)), 2):
        grown = {w+b for w in split for b in "01"}
        for w in grown:
            c = (set(words(2))-set(split)) | (grown-{w}) | {w+"0", w+"1"}
            cases.add(tuple(sorted(c)))
    assert len(cases) == 24
    for c in cases:
        assert cycle_test({w: len(w) for w in c})
        result = cycle_test(dict.fromkeys(c, 3))
        stats["cycle passes" if result else "cycle failures"] += 1
        score = code_scores(dict.fromkeys(c, 3))
        for n in range(6):
            for u in words(n):
                assert cylinder(u, score) == sum(cylinder(u+b, score) for b in "01")
                for w in c:
                    assert cylinder(w+u, score) == weight(w, 3)*cylinder(u, score)
    assert stats["cycle passes"] == stats["cycle failures"] == 12


if __name__ == "__main__":
    verify()
    stats["standard and diagonal probes"] = counts["standard and diagonal probes"]
    assert stats["standard and diagonal probes"] == 6
    term_check()
    read_prices()
    paired_check()
    print(dict(stats))
