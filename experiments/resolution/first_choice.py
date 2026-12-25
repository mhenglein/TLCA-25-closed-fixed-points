"""First choices between visits to one raw address, on finite walks.

Python 3.12 without -O. Recover the first difference from the lexical
tree, then compare with selected intervals computed by pending stacks.
The paired family grows with the requested depth. No infinite conclusion
is drawn from the bounded run.
"""

import random
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import (Limit, binder, contract, path, positions,
                        random_term, redexes, run)


class Walk:
    def __init__(self, t, ev):
        self.nodes = dict(positions(t))
        self.ev = ev
        self.prev, self.pending, self.pop = [], [], {}
        stack = []
        for i, e in enumerate(ev):
            self.pending.append(tuple(stack))
            if i and ev[i-1].action == "x":
                parent = ev[i-1].owner
            else:
                parent = i-1
            self.prev.append(parent)
            if i:
                assert ev[parent].address == e.address[:-1]
            if e.action == "a":
                stack.append(i)
            elif e.action == "l":
                assert stack.pop() == e.owner
                self.pop[e.owner] = i
            elif e.action == "s":
                assert not stack
        assert not stack
        # The independent backward rule does not read the lexical paths.
        self.selected = []
        for i in range(len(ev)):
            copy = {}
            for x in range(i-1, -1, -1):
                if ev[x].action != "x":
                    continue
                count = sum(p in copy for p in self.pending[x])
                assert count <= 1
                if not count:
                    assert ev[x].owner not in copy
                    copy[ev[x].owner] = x
            self.selected.append(copy)

    def fork(self, a, b):
        """Follow actual parents. Return triples (push, use on a, use on b)."""
        ev = self.ev
        assert a != b and ev[a].address == ev[b].address
        spine = []
        while True:
            while self.prev[a] != self.prev[b]:
                a, b = self.prev[a], self.prev[b]
                assert min(a, b) >= 0
            d = self.prev[a]
            x, y = a-1, b-1
            assert d >= 0 and x != y and ev[d].action == "a"
            assert ev[x].action == ev[y].action == "x"
            assert ev[x].owner == ev[y].owner == d
            assert not spine or self.pop[spine[-1][0]] < d
            spine.append((d, x, y))
            if ev[x].address != ev[y].address:
                break
            a, b = x, y
        return tuple(spine)

    def test(self, a, b, count):
        ev = self.ev
        spine = self.fork(a, b)
        left, right = self.selected[a], self.selected[b]
        c = spine[-1][0]
        assert {d for d in left if d <= c} == {d for d in right if d <= c}
        common = []
        for d in sorted(set(left) | set(right)):
            if d > c:
                break
            x, y = left[d], right[d]
            assert (ev[x].address != ev[y].address) == (d == c)
            if x != y:
                assert self.pop[c] < min(x, y)
                if common:
                    p, u, v = common[-1]
                    assert self.pop[p] < d and x < u and y < v
                    assert ev[u].address.startswith(ev[d].address + "1")
                    assert ev[v].address.startswith(ev[d].address + "1")
                common.append((d, x, y))
            else:
                assert x < c
        assert tuple(common) == spine
        count["tested pairs"] += 1
        count["reversed times"] += spine[0][1] > spine[0][2]
        count["nontrivial"] += len(spine) > 1
        return spine

    def equal_pairs(self):
        same = defaultdict(list)
        for i, e in enumerate(self.ev):
            same[e.address].append(i)
        for times in same.values():
            yield from combinations(times, 2)


def carry(chain, new, idx, count):
    """No condition on the images of the two targets themselves."""
    result = []
    for p, x, y in chain:
        if p in idx:
            result.append((idx[p], idx[x], idx[y]))
    assert len(chain) <= 2*len(result)+1
    if not result:
        return
    _, x, y = result[-1]
    assert new.ev[x].address != new.ev[y].address
    for (p, x, y), (q, u, v) in zip(result, result[1:]):
        assert new.pop[p] < q
        for a, b in ((x, u), (y, v)):
            assert b in new.selected[a].values()
            assert new.ev[a].address.startswith(new.ev[q].address+"1")
    count["surviving chains"] += 1


def pull(script, out, count):
    cur = out
    lift = list(range(len(out.ev)))
    for t, r, _ in reversed(script):
        ev = run(t, target=cur.ev, deleted=r)
        old = Walk(t, ev)
        kept = [i for i, e in enumerate(ev)
                if e.address != r and (e.owner < 0 or ev[e.owner].address != r)]
        idx = {x: j for j, x in enumerate(kept)}
        for a, b in old.equal_pairs():
            chain = old.fork(a, b)
            # Even a deleted target can have surviving lookup pairs.
            carry(chain, cur, idx, count)
        assert len(kept) == len(cur.ev)
        keep = set(kept)
        for i, j in cur.equal_pairs():
            a, b = kept[i], kept[j]
            before = old.test(a, b, count)
            after = cur.test(i, j, count)
            got = tuple((kept[p], kept[x], kept[y]) for p, x, y in after)
            restricted = tuple(z for z in before if z[0] in keep)
            assert got == restricted[:len(got)]
            d, x, y = got[-1]
            if d != before[-1][0]:
                # Two uses of one and the same external variable gain
                # different addresses at this very contraction.
                assert ev[x].address == ev[y].address
                name = ev[x].address
                assert name.startswith(r+"1")
                assert binder(old.nodes, name) == ev[old.pop[d]].address
                assert r.startswith(binder(old.nodes, name)+"0")
                count["earlier split"] += 1
                count["truncated surviving tail"] += len(got) < len(restricted)
            count["removed first"] += before[0][0] not in keep
            count["removed last"] += before[-1][0] not in keep
        lift = [kept[i] for i in lift]
        cur = old
        count["steps"] += 1
    # Transport in one go, even when the targets have no images.
    to = {x: j for j, x in enumerate(lift)}
    for a, b in cur.equal_pairs():
        chain = cur.fork(a, b)
        carried = [z for z in chain if z[0] in to]
        assert len(chain) + 1 <= (2**len(script)) * (len(carried) + 1)
        if carried:
            _, u, v = carried[-1]
            assert out.ev[to[u]].address != out.ev[to[v]].address
            count["whole paths"] += 1
            count["lost target"] += a not in to or b not in to
    return cur, lift


def family(d, n, m):
    """d groups with one principal term and n forwarders per group."""
    def fan(j, body):
        for _ in range(m-1):
            body = ("f", (j, body))
        return j, body
    t = fan(0, "v")
    ps, qs = [], []
    for group in reversed(range(d)):
        a = "00" * (group*(n+1))
        b = a + "00"*n
        for _ in range(n):
            t = ((t,), ((1, 0),))
        value = (fan(1, 0),) if group else (("f", 0),)
        t = ((t,), value)
        ps.extend([a, a+"10"])
        offset = "10" if group < d-1 else ""
        qs.append(b)
        for k in range(m):
            qs.append(b+offset+"11"*k)
    return t, ps, qs


def fronts(w):
    roots = {}
    seg = 0
    for i, e in enumerate(w.ev):
        if e.action == "s":
            seg += 1
        if e.action == "a":
            roots.setdefault(seg, i)
    return roots


def test_fronts(src, dst, l, r, c):
    """Use all frames in the finite family. Check eligibility directly."""
    a, b = fronts(src), fronts(dst)

    def positive(w, i):
        return {x for x in w.selected[i].values() if w.pending[x]}

    for j in b:
        for lift in (l, r):
            assert ({lift[x] for x in positive(dst, b[j])} ==
                    positive(src, a[j]).intersection(lift))
    for i, j in combinations(b, 2):
        if (src.ev[a[i]].address != src.ev[a[j]].address or
                dst.ev[b[i]].address != dst.ev[b[j]].address):
            continue
        f, g = src.fork(a[i], a[j]), dst.fork(b[i], b[j])
        for w, sp in ((src, f), (dst, g)):
            assert all(w.pending[x] and w.pending[y] for e, x, y in sp)
        for lift in l, r:
            assert ([(lift[p], lift[x], lift[y]) for p, x, y in g] ==
                    [z for z in f if z[0] in lift][:len(g)])
        assert len(f) > len(g)
        assert a[i] != l[b[i]] or a[i] != r[b[i]]
        c["fronts"] += 1


def check_family(d, n, m, count):
    t, ps, qs = family(d, n, m)
    p, q = path(t, ps), path(t, qs)
    u = p[-1][2]
    assert u == q[-1][2]
    dst = Walk(u, run(u, choices="1"*(3*m**d)))
    src, left = pull(p, dst, count)
    other, right = pull(q, dst, count)
    assert src.ev == other.ev
    test_fronts(src, dst, left, right, count)
    for i, e in enumerate(dst.ev):
        assert (left[i] == right[i]) == (e.action == "s")
    if (d, n, m) == (1, 1, 2):
        # Replacing just the source mark by a later push fails.
        assert fronts(src)[0] == fronts(dst)[0] == 0 and left[0] == 2
        assert not src.selected[0] and not dst.selected[0]
        assert src.ev[7].action == "a" and 7 not in left
        assert {x for x in src.selected[7].values()
                if src.pending[x] and x in left} == {5}
    choices = defaultdict(set)
    for i, j in dst.equal_pairs():
        if dst.ev[i].action != "s" or dst.ev[j].action != "s":
            continue
        a, b = left[i], left[j]
        before = src.test(a, b, count)
        after = dst.test(i, j, count)
        assert len(before) > len(after)
        for k, x, y in after:
            for z in (left, right):
                assert (z[k], z[x], z[y]) in before
            f, g = (left, right) if left[k] < right[k] else (right, left)
            assert f[x] > g[x] and f[y] > g[y]
            assert src.ev[f[x]].address == src.ev[f[y]].address
            assert src.pending[f[x]] and src.pending[f[y]]
            assert src.pending[f[x]][0] != src.pending[g[x]][0]
            assert src.pending[f[y]][0] != src.pending[g[y]][0]
        choices[i].add(after[-1][0])
        choices[j].add(after[-1][0])
        count["strict pairs"] += 1
        count["tight"] += len(before) == len(after)+1
    assert len(choices) >= m**d
    count["family"] += 1
    count["max choices"] = max(count["max choices"], max(map(len, choices.values())))


def random_checks():
    rng = random.Random(2514928)
    c = Counter()
    for _ in range(5000):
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
            continue
        local = Counter()
        try:
            w = Walk(s, run(s, rng=rng))
            for a, b in w.equal_pairs():
                w.test(a, b, local)
            pull(script, w, local)
        except Limit:
            c["unfinished"] += 1
        else:
            c["complete"] += 1
            c.update(local)
    return c


def short_control():
    # b = λk.f k.  c = λa.(λe.a e e) b.  Body c K (c K' v).
    k, kp = ((1,),), ((0,),)
    body = ((0, k), ((0, kp), "v"))
    c = ((((1, 0), 0),), 1)
    t = ((((body,), (c,)),), (("f", 0),))
    r = "0010"
    assert dict(positions(t))[r] == c
    s = contract(t, r)
    out = Walk(s, run(s, choices="111"))
    count = Counter()
    orig, l = pull([(t, r, s)], out, count)
    i, j = [a for a, e in enumerate(out.ev) if e.action == "s" and e.child]
    a, b = l[i], l[j]
    before, after = orig.fork(a, b), out.fork(i, j)
    assert before == ((0, 17, 34), (2, 6, 23)) and after == ((0, 14, 28),)
    assert 2 in l and count["truncated surviving tail"]
    return before, after


def main():
    print("truncation", short_control())
    c = Counter()
    for d in range(1, 4):
        for n in range(1, 4):
            for m in ((2, 3) if d < 3 else (2,)):
                check_family(d, n, m, c)
    print("matched", dict(c))
    print("random", dict(random_checks()))


if __name__ == "__main__":
    assert __debug__
    main()
