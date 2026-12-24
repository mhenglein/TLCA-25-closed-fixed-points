"""Finite probes for notes/resolution/copied-arguments.md.

Run with Python 3.12 and assertions enabled. Use the walk_words machine
and check the ordinary wait trees and the signed words separately. Also
look for a head use of the external name by ordinary reductions of the
operand *in isolation*, with the surrounding binders represented by names.
"""

import random
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import (Limit, binder, blocks, contract, expand, kind, path, positions,
                        random_term, redexes, run)


def open_operand(nodes, root):
    def go(r):
        t = nodes[r]
        if isinstance(t, tuple):
            return tuple(go(r + str(i)) for i in range(len(t)))
        if isinstance(t, int):
            b = binder(nodes, r)
            if not b.startswith(root):
                return "@" + b
        return t
    return go(root)


def head_use(n, name, budget=2000):
    """Breadth first. None means incomplete, -1 means exhausted."""
    seen, todo = {n}, [n]
    for d in range(10):
        more = []
        for t in todo:
            if any(kind(u) == "a" and u[0] == name for _, u in positions(t)):
                return d
            for r in redexes(t):
                v = contract(t, r)
                if v not in seen:
                    if len(seen) >= budget:
                        return None
                    more.append(v)
                    seen.add(v)
        if not more:
            return -1
        todo = more
    return None


def units(events):
    """Cut the signed word at the actual chronological visits."""
    word, _ = expand(events)
    start, result, pops, i = [], {}, {}, 0
    for j, e in enumerate(events):
        start.append(i)
        assert word[i] == ("+", e.address)
        i += 1
        if e.action == "l":
            pops[e.owner] = j
        if e.action == "x":
            i += start[pops[e.owner]] + 1 - start[e.owner]
            assert word[i - 1] == ("<", events[e.owner].address)
            result[j] = tuple(word[start[j]:i])
    assert i == len(word)
    return result, pops


def local_read(old, root, ev, pop, a, end, counts):
    """Interpret a mixed wait up to the external lookup, using only
    the earlier intervals certified as internal. Keep external names.
    Use '*' for all the other omitted internal bindings."""
    envs, env = [], ()
    for e in ev:
        envs.append(env)
        if e.action == "l" or (e.action == "s" and kind(old[e.address]) == "l"):
            env = (e.owner,) + env
        elif e.action == "x":
            assert env[old[e.address]] == e.owner
            env = envs[e.owner]

    @cache
    def good(p):
        return p >= 0 and all(e.address.startswith(root) and
                              (e.action != "x" or good(e.owner))
                              for e in ev[p:pop[p] + 1])

    @cache
    def read(r, env, d=0):
        v = old[r]
        if isinstance(v, tuple):
            return tuple(read(r + str(i), env, d + (len(v) == 1)) for i in range(len(v)))
        if not isinstance(v, int) or v < d:
            return v
        b = binder(old, r)
        if not b.startswith(root):
            return "@" + b
        p = env[v - d]
        if not good(p):
            return "*"
        return read(ev[p].address + "1", envs[p])

    # Inspect the complete ordinary prefix of the run. At every pop
    # inside N either open the binder with '*' or contract a redex.
    for i, e in enumerate(ev[:end]):
        r = e.address
        if not r.startswith(root) or e.action != "l":
            continue
        u = read(r, envs[i])
        if good(e.owner):
            arg = read(ev[e.owner].address + "1", envs[e.owner])
            counts["internal substitutions"] += 1
        else:
            arg = "*"
            counts["opened parameters"] += 1
        assert contract((u, arg), "") == read(r + "0", envs[i + 1])

    stack = []
    t = read(ev[a].address, envs[a])
    for i in range(a, end):
        e = ev[i]
        if e.action == "a":
            stack.append(t[1])
            t = t[0]
        elif e.action == "l":
            assert good(e.owner)
            t = contract((t, stack.pop()), "")
        else:
            assert e.action == "x" and good(e.owner)
        assert t == read(ev[i + 1].address, envs[i + 1])
    assert stack and t == "@" + binder(old, ev[end].address)


def one_step(s, r, events, counts):
    t = contract(s, r)
    old, new = dict(positions(s)), dict(positions(t))
    ev = run(s, target=events, deleted=r)
    src, pop = units(ev)
    dst, _ = units(events)
    code = blocks(s, r, t)
    # Delete by syntax. This makes no reference to the allocation test
    # used in run(). Pair the survivors in increasing order.
    gone = {r, r + "0"}
    gone.update(x for x, v in old.items()
                if isinstance(v, int) and binder(old, x) == r + "0")
    kept = [i for i, e in enumerate(ev) if e.address not in gone]
    assert len(kept) == len(events)
    ix = {i: j for j, i in enumerate(kept)}
    for j, i in enumerate(kept):
        z, e = events[j], ev[i]
        assert z.action == e.action and code["+", z.address][-1] == ("+", e.address)
        assert z.owner == (ix[e.owner] if e.owner >= 0 else -1)
        if i in src:
            # Drop the prelude before the first positive anchor.
            back = [u for v in dst[j][1:] for u in code[v]]
            assert tuple(back) == src[i][1:]
            counts["surviving lookups"] += 1

    @cache
    def tree(a):
        return tuple((ev[i].address, tree(ev[i].owner) if i in src else ())
                     for i in range(a, pop[a] + 1))

    def different(i, j):
        assert ev[i].address == ev[j].address and (i in ix) == (j in ix)
        d = i in ix and events[ix[i]].address != events[ix[j]].address
        if d:
            assert ev[i].address.startswith(r + "1")
        return d

    @cache
    def inspect(a, b):
        """Return the size, bits and subintervals of one pair of waits."""
        assert tree(a) == tree(b)
        row = list(zip(range(a, pop[a] + 1), range(b, pop[b] + 1), strict=True))
        bits = [different(i, j) for i, j in row]
        sub, size = {}, len(row)
        for k, (i, j) in enumerate(row[:-1]):
            e, f = ev[i], ev[j]
            assert e.action == f.action
            if e.action != "x":
                assert e.action in "al" and bits[k] == bits[k + 1]
                continue
            child = inspect(e.owner, f.owner)
            sub[k] = child
            size += child[0]
            below = child[1]
            assert bits[k + 1] == below[0]
            assert not below[-1] or bits[k]
            if bits[k] and not below[-1]:
                y = binder(old, e.address)
                assert r.startswith(y) and r != y
        return size, bits, sub, row

    def all_waits(w):
        yield w
        for child in w[2].values():
            yield from all_waits(child)

    def verify(i, j):
        assert tree(ev[i].owner) == tree(ev[j].owner)
        w = inspect(ev[i].owner, ev[j].owner)
        assert not w[1][-1]
        assert len(gone) >= 4
        m = min((z for z in all_waits(w) if len(set(z[1])) > 1),
                key=lambda z: z[0])
        _, bits, sub, row = m
        k = bits.index(False) - 1
        assert k >= 1 and not any(bits[k + 1:]) and k in sub
        for a, child in sub.items():
            if a < k:
                assert all(all(z[1]) for z in all_waits(child))
                counts["earlier internal calls"] += 1
        assert not any(sub[k][1])
        x = ev[row[k][0]].address
        y = binder(old, x)
        assert r.startswith(y) and r != y
        for h in range(2):
            local_read(old, r + "1", ev, pop, row[0][h], row[k][h], counts)
        n = open_operand(old, r + "1")
        depth = head_use(n, "@" + y)
        assert depth != -1
        counts["isolated reduction " + str(depth)] += 1
        if m is not w:
            counts["strict subwait"] += 1
        # Independently follow the first difference of the signed units.
        left, right = dst[ix[i]], dst[ix[j]]
        u = next(h for h, (a, b) in enumerate(zip(left, right)) if a != b)
        p, q = left[u], right[u]
        assert p[0] == q[0] == "-" and binder(new, p[1]) == binder(new, q[1])
        assert code[p][0] == code[q][0]
        v = binder(old, code[p][0][1])
        assert r.startswith(v) and v != r
        for a, b in zip(left[u:], right[u:]):
            assert a[0] == b[0] and code[a][0] == code[b][0]
            assert a[1] != b[1] and code[a][0][1].startswith(r + "1")
            if a[0] in "<>":
                counts["first turn " + a[0]] += 1
                break
            assert a[0] == "-" and len(code[a]) == len(code[b]) == 1
        else:
            raise AssertionError("no turn")
        counts["lost equalities"] += 1

    by_unit = defaultdict(list)
    for i, j in ix.items():
        if j in dst:
            by_unit[events[j].address, src[i]].append(i)
    for group in by_unit.values():
        for h, i in enumerate(group):
            for j in group[h + 1:]:
                counts["equal source pairs"] += 1
                if dst[ix[i]] != dst[ix[j]]:
                    verify(i, j)
    counts["steps"] += 1
    return ev


I = (0,)
Y = ((("f", (1, 0)),),)


def example(n, uses, m=2, y=Y):
    """(lambda y. (lambda z. M) N) Y with m calls of z."""
    body = I
    for _ in range(m):
        z = 0
        for _ in range(uses):
            z = (z, I)
        body = (z, body)
    s = ((((body,), n),), y)
    r = "00"
    final = run(contract(s, r), choices=["1"] * m)
    c = Counter()
    one_step(s, r, final, c)
    return c


def controls():
    direct = (0, I)
    delayed = (((0, I),), 0)
    # The internal d is consulted during a wait inside N. A further
    # detour through another identity makes support itself nontrivial.
    nested = ((((I, 0), I),), 0)
    passive = ((0, 1),)
    head_only = ((1,), I)
    for name, n, uses in [("direct", direct, 0), ("delayed", delayed, 0),
                          ("nested", nested, 0), ("passive", passive, 2),
                          ("head only", head_only, 1)]:
        c = example(n, uses, y=((("f", (I, (1, 0))),),) if uses else Y)
        print(name, dict(sorted(c.items())))
        assert c["equal source pairs"]
        if uses:
            assert not c["lost equalities"]
        else:
            assert c["lost equalities"]
            if name != "direct":
                assert c["earlier internal calls"]

    c = example(((1, 0),), 1)
    print("open parameter", dict(sorted(c.items())))
    assert c["lost equalities"] and c["opened parameters"]
    # A replay nested inside another present-day wait changes.
    c = example(delayed, 0, y=((("f", ((1, I), 0)),),))
    print("deeper", dict(sorted(c.items())))
    assert c["strict subwait"]


def two_paths():
    """Check the exact boundary in the independent review example."""
    counts = Counter()

    def bind(v, body):
        return ((body,), v)

    s = bind(Y, bind(((1, 0),), bind((0, I), (0, (0, I)))))
    p, q = path(s, ["00", "001", "00"]), path(s, ["", "10", "00"])
    t = p[-1][2]
    assert t == q[-1][2] == bind(Y, ((0, I), ((0, I), I)))
    final = run(t, choices=["1", "1"])

    def origins(script):
        h, orig = final, list(range(len(final)))
        for src, r, _ in reversed(script):
            h = one_step(src, r, h, counts)
            kept = [k for k, e in enumerate(h) if e.address != r and
                    (e.owner < 0 or h[e.owner].address != r)]
            orig = [kept[k] for k in orig]
        return h, orig

    old, early = origins(p)
    other, late = origins(q)
    assert old == other
    w, cuts = expand(old)
    a, _ = units(old)
    b, _ = units(final)
    short, long = [], []
    for pos in [i for i, e in enumerate(final) if e.address == "10010"]:
        i, j = early[pos], late[pos]
        k = next(m for m in reversed(range(i)) if old[m].action == "s")
        assert k + 2 == i < j == i + 1 and len(a[i]) == 6
        short.append(a[i])
        long.append(b[pos])
    assert len(short) == 2 and short[0] == short[1] and long[0] != long[1]
    assert w[cuts[0]:cuts[0] + 8] == w[cuts[1]:cuts[1] + 8]
    assert w[cuts[0] + 1:cuts[0] + 7] == list(short[0])
    assert any(early[i] == late[i] for i, e in enumerate(final) if e.action == "a")
    print("two paths", "offsets 1 and 7", "unit length", len(short[0]))


def weak_condition():
    """A pending call with all its own visits inside N does not suffice.
    The supply of a goes through a lambda outside N."""
    n = (((0, ((0, I),)), 1),)
    t = (((((0, I),), n),), ((0,),))
    h = run(t, choices=[])
    u = dict(positions(t))
    root = "001"
    assert u[root] == n and not redexes(n)
    assert head_use(open_operand(u, root), "@0") == -1
    i = next(i for i, e in enumerate(h) if e.address == root + "0010")
    assert [e.action for e in h[i:i + 3]] == ["a", "x", "x"]
    assert all(e.address.startswith(root) for e in h[i:i + 3])
    assert binder(u, h[i + 2].address) == "0"
    owner = h[i + 1].owner
    _, pops = units(h)
    assert h[owner].address.startswith(root) and h[pops[owner]].address.startswith(root)
    assert any(not e.address.startswith(root) for e in h[owner:pops[owner] + 1])
    print("weaker premise", "external support needed")


def families():
    """Generate an occurrence of y under a varying number of binders,
    with I detours on the operator path and around the whole argument."""
    counts = Counter()
    for internal in range(4):
        for external in range(4 - internal):
            for bind in range(3):
                n = (0, I)
                for _ in range(internal):
                    n = ((I, n[0]), I)
                for _ in range(bind):
                    n = ((n,), 0)
                for _ in range(external):
                    n = (I, n)
                for y in [Y, ((("f", ((1, I), 0)),),)]:
                    for m in range(2, 6):
                        c = example(n, 0, m, y)
                        assert c["lost equalities"] >= m * (m - 1) // 2
                        counts.update(c)
    assert not counts["isolated reduction None"]
    print("families", dict(sorted(counts.items())))


def random_paths():
    rng = random.Random(2514926)
    counts = Counter()
    for _ in range(15000):
        s = random_term(rng, 6)
        script = []
        for _ in range(rng.randrange(1, 6)):
            rs = redexes(s)
            if not rs:
                break
            r = rng.choice(rs)
            script.append((s, r))
            s = contract(s, r)
        if not script:
            counts["no steps"] += 1
            continue
        c = Counter()
        try:
            events = run(s, rng=rng)
            for t, r in reversed(script):
                events = one_step(t, r, events, c)
        except Limit:
            counts["unfinished"] += 1
            continue
        counts["scripts"] += 1
        counts.update(c)
    print("random", dict(sorted(counts.items())))


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    controls()
    two_paths()
    weak_condition()
    families()
    random_paths()


if __name__ == "__main__":
    main()
