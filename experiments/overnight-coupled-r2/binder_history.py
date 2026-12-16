"""§92. Carry the entire binder history, including the argument.

At a contraction mark the two transmissions by ordered A and R
brackets with the complete current binder word inside. Test a pair
with the same origins but different histories at every late I.
"""
from collections import Counter
from itertools import count

from box_words import bind, number, plain, prefix, words
from check import ap, counts, i, lam, normal, step, sub
from direct_words import find
from late_width import build, probe
from origin_cycles import at

stats = Counter()


def fire(t, path, records):
    a, u = t
    if path:
        return a, tuple(fire(c, path[1:], records) if k == path[0] else c
                        for k, c in enumerate(u))
    (b, (m,)), v = u
    records.append((a, b))
    arg = prefix((("A", b),), v)
    out = prefix(a+(("R", b),), bind(m, arg))
    assert plain(out) == sub(plain(m), plain(v))
    stats["steps"] += 1
    return out


def sources(w):
    names = set()
    for x in w:
        if isinstance(x, int):
            names.add(x)
        else:
            names.update(sources(x[1]))
    return names


def carry(w, inputs):
    ans = []
    for x in w:
        if isinstance(x, int):
            ans.extend(inputs[x])
        else:
            ans.append((x[0], carry(x[1], inputs)))
    return tuple(ans)


def top_args(w):
    return sum(not isinstance(x, int) and x[0] == "A" for x in w)


def turn(t, pending, bit):
    op = []
    pair = fire(t, (), op)
    locs = list(find(plain(pair), pending))
    assert len(locs) == 2
    child = at(pair, locs[bit])
    child = fire(child, (0, 0), op)
    child = fire(child, (0,), op)
    assert plain(child) == plain(t)
    return child, op


def regenerate(d):
    # Under the outer r and q, put a new free t at just the last operand.
    edits = []

    def go(t, n):
        if isinstance(t, int):
            return t
        if n >= 2 and t == ap(n-2, n-1, n-1, n-2):
            edits.append(n)
            return t[0], n
        return tuple(go(k, n+lam(t)) for k in t)

    body = go(d, 0)
    assert len(edits) == 2 and normal(body)
    return body


def active(rotations, pending, gate):
    table = []
    for j in rotations:
        nxt, rec = turn(number(gate, count()), pending, j)
        read = set().union(*(sources(w) for _, w in rec))
        table.append((read, list(words(nxt))))
    sites = [set() for _ in rotations]
    for depth in range(1, 15):
        bigger = []
        for idx, (read, out) in enumerate(table):
            old = sites[(idx+1) % len(table)]
            bigger.append(read.union(*(sources(out[k]) for k in old)))
        if sites == bigger:
            stats["active phases"] += len(table)
            return table, sites, depth-1
        sites = bigger
    raise AssertionError("unfinished closure")


def trial(copies, directions, fresh):
    p, gate = build(copies)
    d = p[0][1]
    if fresh:
        d = regenerate(d)
    g = sub(d[0], d)
    let = ap((ap(g, 0),), i)
    # Both variants use one source for all identities.
    v = fire(number(let, count()), (), [])
    pending = ap(i, sub(d, i), sub(d, i), i)
    assert plain(v) == step(let)
    table, sites, n = active(directions, pending, plain(v))
    assert 1 <= n <= len(directions)+4
    if not fresh:
        assert all(len(u) == 29 for u in sites)
    all_names = []
    for k in range(6):
        j = k % len(directions)
        t, rec = turn(v, pending, directions[j])
        all_names.extend((a[-1], b[-1]) for a, b in rec)
        q, ident, half = (b for a, b in rec)
        assert ("A", q) in ident
        assert ("R", ident) in half and ("A", ident) in half
        assert ("R", half) in at(t, (0,))[0]
        assert top_args(ident) == (2 if fresh else k+2)
        stats["ordered tests"] += 1

        # Evaluation by substitution uses exactly the active letters.
        inputs = {s: w for s, w in enumerate(words(v)) if s in sites[j]}
        images = table[j][1]
        actual = tuple(words(t))
        for s in sites[(j+1) % len(table)]:
            assert carry(images[s], inputs) == actual[s]
            stats["restricted evaluations"] += 1
        v = t
    return all_names


if __name__ == "__main__":
    for m in (1, 2):
        probe(m)
        for route in ((0, 1), (0, 1, 1)):
            names = trial(m, route, False)
            assert names == trial(m, route, True)
            stats["identical origin pairs"] += len(names)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
