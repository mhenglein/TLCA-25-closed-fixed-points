"""Finite tests for notes/resolution/backwards-paths.md.

Use Python 3.12 without -O. The visits come from walk_words. The first
algorithm stores a forest along the lexical path of the focused node.
The second computes which lookups carry that node backwards by the
pending-stack rule, without any syntax or forest calculation.
"""

import random
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import (Limit, binder, blocks, contract, kind, path, positions,
                        random_term, redexes, run)


def pairs(forest, parent=None):
    for x, children in forest:
        if x >= 0:
            yield x, parent
            yield from pairs(children, x)


def project(forest, keep):
    ans = []
    for x, children in forest:
        inside = project(children, keep)
        if x < 0:
            assert -1 - x in keep and not inside
            ans.append((-1 - keep[-1 - x], inside))
        elif x in keep:
            ans.append((keep[x], inside))
        else:
            ans.extend(inside)
    return tuple(ans)


class Trace:
    def __init__(self, t, ev):
        self.nodes = dict(positions(t))
        self.walk = ev
        self.forest, self.stack, self.pops = [], [], {}
        active, f = [], ()
        for i, e in enumerate(ev):
            self.stack.append(tuple(active))
            self.forest.append(f)
            if e.action == "s":
                assert not active
                if e.child == "1":
                    f += ((-1 - i, ()),)
            elif e.action == "a":
                active.append(i)
            elif e.action == "l":
                assert e.owner == active.pop()
                self.pops[e.owner] = i
            else:
                p = e.owner
                b = self.pops[p]
                start = self.forest[b]
                assert f[:len(start)] == start
                assert ev[b].address == binder(self.nodes, e.address)
                f = self.forest[p] + ((i, f[len(start):]),)

            # Recompute selections by backwards transfer using times only.
            chosen, frames = set(), set()
            for u in range(i - 1, -1, -1):
                if ev[u].action == "x":
                    pending = frames.intersection(self.stack[u])
                    assert len(pending) <= 1
                    if not pending:
                        assert ev[u].owner not in frames
                        frames.add(ev[u].owner)
                        chosen.add(u)
            rel = list(pairs(self.forest[i]))
            assert len(rel) == len(chosen)
            assert chosen == {v for v, _ in rel}
            # A parent is exactly the closest strict enclosing transfer.
            for x, y in rel:
                a = ev[x].owner
                up = [v for v in chosen if ev[v].owner < a and x < v]
                assert y == min(up, default=None)
                if y is not None:
                    assert self.pops[ev[y].owner] < a < x < y
                    assert ev[y].address.startswith(ev[a].address + "1")
        assert not active

    def edge(self, x, y):
        """x is the older owner's use. y is the chosen use of its child."""
        return self.walk[x].address, self.walk[self.walk[y].owner].address

    def check_call(self, x, y, counts):
        """Test the height restriction at a change of bottom argument."""
        if not self.stack[x] or not self.stack[y]:
            return
        if self.stack[x][0] == self.stack[y][0]:
            counts["shared bottom"] += 1
            return
        v, a = self.edge(x, y)
        root = a + "1"
        assert v.startswith(root)
        assert any(kind(self.nodes[v[:j]]) == "a" for j in range(len(root), len(v)))
        counts["different bottoms"] += 1
        if "1" in v[len(root):]:
            counts["via operand"] += 1
            return
        # Start with just one pending argument. A chosen operator at a
        # stop can overestimate the height after it first reaches zero.
        h = 1
        zero = False
        for j in range(len(root), len(v)):
            h = h + 1 if kind(self.nodes[v[:j]]) == "a" else max(0, h - 1)
            zero |= not h
        assert zero and h >= len(self.stack[x])
        if h > len(self.stack[x]):
            counts["overestimate"] += 1
        assert x == y + 1 + len(v) - len(root)
        counts["via spine"] += 1


def split(edge, r, code):
    """Use only the two target addresses and the single-step syntax."""
    v, a = edge
    x = code["+", v][-1][1]
    b = code["+", a][-1][1]
    if x.startswith(b + "1"):
        return [(x, b)]
    assert x.startswith(r + "1") and b.startswith(r + "00")
    suffix = len(x) - len(r) - 1
    entry = v[:len(v) - suffix]
    z = code["+", entry][-4][1]
    assert z.startswith(b + "1")
    return [(x, r), (z, b)]


def cross(s, r, t, old, new, counts):
    code = blocks(s, r, t)
    ev, out = old.walk, new.walk
    left = [i for i, e in enumerate(ev) if e.address != r and
            (e.owner < 0 or ev[e.owner].address != r)]
    assert len(left) == len(out)
    kept = {i: j for j, i in enumerate(left)}
    for j, i in enumerate(left):
        assert code["+", out[j].address][-1] == ("+", ev[i].address)
        assert tuple(kept[a] for a in old.stack[i]) == new.stack[j]
        assert project(old.forest[i], kept) == new.forest[j]
        counts["projected cuts"] += 1
        up = dict(pairs(old.forest[i]))
        for y, x in pairs(new.forest[j]):
            if x is None:
                continue
            u, v = left[x], left[y]
            edges = []
            at = v
            while at != u:
                p = up[at]
                assert p == u or p not in kept
                edges.append(old.edge(p, at))
                old.check_call(p, at, counts)
                at = p
            assert split(new.edge(x, y), r, code) == edges[::-1]
            counts["split" if len(edges) == 2 else "kept"] += 1
    counts["steps"] += 1
    return left


def lift(script, final, counts):
    new = Trace(script[-1][2], final)
    idx = list(range(len(final)))
    for s, r, t in reversed(script):
        ev = run(s, target=new.walk, deleted=r)
        old = Trace(s, ev)
        left = cross(s, r, t, old, new, counts)
        idx = [left[i] for i in idx]
        new = old
    return new, idx


def chain(n):
    d = ((1, (0, 0)),)
    t = (d, d)
    for i in reversed(range(n + 1)):
        t = ((t,), ((1, 0),) if i else (("f", 0),))
    return t


def example(n, k, counts):
    """Two paths that shift a row of n+1 nested bindings by k."""
    t = chain(n)
    first, last = [], []
    for i in range(k):
        first.extend(["", "10"])
        r = "00" * (n - i)
        last.extend([r, r + "00", r + "10"])
    p, q = path(t, first), path(t, last)
    assert p[-1][2] == q[-1][2] == chain(n - k)
    final = run(p[-1][2], choices=["1"] * 3)
    a, left = lift(p, final, counts)
    b, right = lift(q, final, counts)
    assert a.walk == b.walk
    # Compare one actual selected-use chain at the last display.
    uses = sorted((x for x, _ in pairs(a.forest[-1]) if a.walk[x].owner <= 2*n),
                  key=lambda x: a.walk[x].owner)
    assert [a.walk[x].owner for x in uses] == list(range(0, 2*n + 1, 2))
    assert len({a.stack[x][0] for x in uses}) == len(uses)
    matches = dict(zip(left, right, strict=True))
    assert [x for x in uses if x in matches] == uses[k:]
    assert [matches[x] for x in uses[k:]] == uses[:-k]
    for u, v in zip(uses, uses[k:]):
        assert matches[a.stack[v][0]] == a.stack[u][0]
    counts["pairs"] += 1


def random_cases(counts):
    rng = random.Random(2514927)
    for _ in range(6000):
        s = random_term(rng, 6)
        script = []
        for _ in range(rng.randrange(1, 6)):
            rs = redexes(s)
            if not rs:
                break
            r = rng.choice(rs)
            t = contract(s, r)
            script.append((s, r, t))
            s = t
        if not script:
            counts["no steps"] += 1
            continue
        local = Counter()
        try:
            lift(script, run(s, rng=rng), local)
        except Limit:
            counts["unfinished"] += 1
        else:
            counts["scripts"] += 1
            counts.update(local)


def hidden_choice():
    """A surviving push-pop pair becomes adjacent for either cut."""
    i = (0,)
    s = ((i, i), "v")
    t = contract(s, "0")
    final = run(t)
    old = Trace(s, run(s, target=final, deleted="0"))
    new = Trace(t, final)
    assert old.pops[0] > 1 and new.pops[0] == 1
    for g in [old, new]:
        x = g.pops[0] + 1
        assert g.walk[x].action == "x" and g.walk[x].owner == 0
        assert x not in dict(pairs(g.forest[x]))
        assert (x, None) in pairs(g.forest[x + 1])
    print("choice", "wait", old.pops[0] - 1, "to", new.pops[0] - 1)


def chosen_operator():
    """A direct operator choice after the bottom frame has gone."""
    class Choose:
        def __init__(self):
            self.calls = 0

        def randrange(self, n):
            if n == 5:
                self.calls += 1
                return 0 if self.calls == 4 else 1
            return 0

    i = (0,)
    operand = (((1, i), "u"),)
    s = (((((0, i),), operand),), i)
    g = Trace(s, run(s, rng=Choose()))
    x = next(j for j, e in enumerate(g.walk) if e.address == "001000")
    y = next(j for j, e in enumerate(g.walk) if e.address == "00000")
    assert (y, x) in pairs(g.forest[x + 1])
    c = Counter()
    g.check_call(x, y, c)
    assert c["via spine"] == 1 and c["overestimate"] == 1
    print("operator choice", "static height 2, actual height 1")


def check_orders():
    """Enumerate increasing partial matches, including either sign.
    Group zero may already have occurred in the preceding segment."""
    counts = Counter()
    for m in range(2, 10):
        for t in range(1, m):
            sets = list(combinations(range(m), t))
            for domain in sets:
                for image in sets:
                    h = dict(zip(domain, image, strict=True))
                    if any(i == j for i, j in h.items()):
                        continue
                    counts["matches"] += 1
                    g, k = h, 1
                    while g:
                        assert all(abs(i - j) >= k for i, j in g.items())
                        assert m - len(g) >= k
                        lost = [sum(i not in part for i in range(1, m))
                                for part in (g, g.values())]
                        assert min(lost) >= k - 1 and max(lost) >= k
                        counts["powers"] += 1
                        if sorted(lost) == [k - 1, k]:
                            counts["tight"] += 1
                        g = {i: h[j] for i, j in g.items() if j in h}
                        k += 1

    # Consecutive birth segments can overlap at one group. This shows
    # why the order argument alone cannot remove the single loss.
    for n in range(1, 21):
        for k in range(1, n + 1):
            shift, start = {}, 0
            for width in range(n, n + 6):
                segment = list(range(start, start + width + 1))
                for i, j in zip(segment[1:], segment[:-1], strict=True):
                    assert i not in shift
                    shift[i] = j
                start = segment[-1]
                late, early = segment[k:], segment[:-k]
                assert [v - k for v in late] == early
                assert len(set(segment[1:]) - set(late)) == k - 1
                assert len(set(segment[1:]) - set(early)) == k
                counts["overlap tests"] += 1
            assert all(shift[i] == i - 1 for i in range(1, start + 1))
    print("order", dict(sorted(counts.items())))


def main():
    if not __debug__:
        raise SystemExit("assertions required")
    hidden_choice()
    chosen_operator()
    c = Counter()
    for n in range(1, 10):
        for k in range(1, n + 1):
            example(n, k, c)
    print("nested", dict(sorted(c.items())))
    c.clear()
    random_cases(c)
    print("random", dict(sorted(c.items())))
    check_orders()


if __name__ == "__main__":
    main()
