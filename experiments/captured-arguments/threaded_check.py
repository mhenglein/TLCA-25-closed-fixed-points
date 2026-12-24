"""Three tests of the occurrence history. Full terms use de Bruijn indices."""
from collections import Counter, defaultdict
from functools import cache
import json

from directed_check import (I, O, DUP, ap, bind, lam, names, raw, sites,
                            step, vr)
from shifted_check import F, J, K, STOP, Run, backtrack, value


def repeat(x, b, y):
    for _ in range(b):
        y = ap(x, y)
    return y


def driver(f, b, t):
    tag = ap(O, O, t)

    def gate(x):
        return ap("h", tag, ap(ap("w", I, I), ap("w", I, x)))

    def guarded(x):
        if x[0] == "v":
            return gate(x)
        return gate((x[0], *(guarded(y) for y in x[1:])))

    op = repeat("w", b, "r")
    arg = repeat(ap("w", I), b, "x")
    update = lam("r x", ap("h", tag, ap(op, arg)))
    d = lam("d h w", gate(ap(guarded(f), ap("d", "d", "h", update))))
    return d, ap(d, d, K, J)


def calls(n, b):
    d, x = driver(F, b, I)
    root = ap(x, *([I]*n), STOP, "end")
    r = Run(root)
    address_set = {p for p, a in raw(root) if a == d}
    ds = [j for j, p in enumerate(r.addr) if p in address_set]
    assert len(ds) == n+1
    ws = {v+2: i for i, v in enumerate(ds)}
    assert all(r.rank[v] == i+2 for v, i in ws.items())
    workers = {}
    for u, v in r.owner.items():
        if v in ws:
            assert len(r.live[u]) >= 2
            f, a = (r.pop[q] for q in r.live[u][-1:-3:-1])
            assert len(r.uses[a]) == len(r.uses[f]) == 1
            workers[u] = (ws[v], f, a, r.uses[a][0])
    start = min(r.uses[ds[n]+2])
    _, f0, x0, stop = workers[start]
    block = [w for u, w in workers.items() if start <= u <= stop]
    assert len(block) == sum((2*b)**j for j in range(n+1))
    z = r.pop[r.live[stop][-1]]
    assert r.uses[z] == [z+1]
    return r, block, z, ds, ws

def reverse(r, end):
    # The mark is waiting in one frame from its push to its consumption.
    # Else it is in the operator, via a chain of open binding references.
    stack, asleep, triples = [], None, []
    for j in reversed(range(end)):
        if asleep is not None:
            if asleep == j:
                asleep = None
            continue
        if j in r.owner:
            owner = r.owner[j]
            assert not stack or stack[-1][0] < owner
            stack.append((owner, j))
        if j in r.frame and stack and stack[-1][0] == j:
            _, u = stack.pop()
            asleep = r.frame[j]
            triples.append((asleep, j, u))
    assert asleep is None and not stack
    triples.reverse()
    return triples


def lexical(r, end):
    # Independent construction. Recover the path in the starting syntax,
    # recursively expanding just its argument edges at their actual binders.
    nodes = []

    def collect(start, v):
        moves = []
        while v > start:
            code = r.addr[v]
            if v-1 in r.owner:
                b = r.owner[v-1]
                p = r.frame[b]
                moves.append((p, b, v-1))
                v = p
                assert code == r.addr[v]+(1,)
            else:
                v -= 1
                assert code == r.addr[v]+(0,)
        assert v == start
        for p, b, u in reversed(moves):
            nodes.append((p, b, u))
            collect(b, u)

    collect(0, end)
    return nodes


def intervals(triples):
    active, peak, frontier = [], 0, -1
    for p, b, u in triples:
        assert frontier < p < b < u
        frontier = b
        while active and active[-1] < p:
            active.pop()
        assert not active or u < active[-1]
        active.append(u)
        peak = max(peak, len(active))
    return peak


def first_segment(a, budget):
    # Finite prefixes also for divergent terms. No unsupported choice at a
    # display. Stop at the first bare binder or rigid head.
    r = type("History", (), {})()
    r.addr, r.owner, r.frame, r.pop = [], {}, {}, {}
    env, pending, here, at = (), [], a, ()
    for v in range(budget):
        r.addr.append(at)
        if here[0] == "@":
            pending.append((v, here[2], at+(1,), env))
            here, at = here[1], at+(0,)
        elif here[0] == "L" and pending:
            push, arg, pos, rho = pending.pop()
            r.frame[v], r.pop[push] = push, v
            env = ((v, arg, pos, rho),) + env
            here, at = here[1], at+(0,)
        elif here[0] == "v" and isinstance(here[1], int):
            b, here, at, env = env[here[1]]
            r.owner[v] = b
        else:
            break
    return r


def coloured(a, r):
    # Substitute without environments. Stamp every node of the copied
    # operand. At the head the surviving stamps must be exactly its carriers.
    def label(t):
        if t[0] == "v":
            return (*t, frozenset())
        return (t[0], *(label(s) for s in t[1:]), frozenset())

    def stamp(t, i):
        args = t[1:-1] if t[0] == "v" else [stamp(s, i) for s in t[1:-1]]
        return (t[0], *args, t[-1] | {i})

    def subst(t, arg, k):
        if t[0] == "v":
            if t[1] == k:
                return arg  # the ambient argument has no free offsets
            assert not isinstance(t[1], int) or t[1] < k
            return t
        return (t[0], *(subst(s, arg, k+(t[0] == "L")) for s in t[1:-1]), t[-1])

    t, stack, result = label(a), [], {}
    for j, _ in enumerate(r.addr):
        if j in r.owner:
            continue
        result[j] = t[-1]
        if t[0] == "@":
            stack.append(t[2])
            t = t[1]
        elif j in r.frame:
            assert t[0] == "L"
            t = subst(t[1], stamp(stack.pop(), j), 0)
        else:
            assert j+1 == len(r.addr)
    return result


@cache
def syntax(n, h):
    if n == 1:
        return [vr(i) for i in range(h)]+[vr("end")]
    return ([bind(b) for b in syntax(n-1, h+1)] +
            [ap(x, y) for k in range(1, n-1) for x in syntax(k, h)
             for y in syntax(n-1-k, h)])


def histories(a, budget, counts):
    r = first_segment(a, budget)
    ink = coloured(a, r)
    for end, marks in ink.items():
        path = reverse(r, end)
        assert path == lexical(r, end)
        assert marks == {b for _, b, _ in path}
        intervals(path)
        counts["heads"] += 1
    return r


def scan():
    counts = Counter()
    extras = [O, ap(lam("x", ap("x", "x")), ap(I, I)),
              ap(lam("z", ap(I, ap(I, "z"))), ap(I, "end")),
              ap(lam("z", ap(ap(I, lam("x", ap("x", "z"))), I)), I),
              ap(lam("w", ap("w", "w", "w")), lam("w", ap("w", "w", "w"))),
              ap(ap(lam("x y", ap("y", "x", "x")), O), lam("x y", I))]
    for a in [t for n in range(1, 9) for t in syntax(n, 0)] + extras:
        counts["terms"] += 1
        src = histories(a, 96, counts)
        for p in sorted(sites(a)):
            counts["reductions"] += 1
            q, words, _ = step(a, names(a), {p})
            out = histories(q, 24, counts)
            keep, start = {}, 0
            for j, address in enumerate(out.addr):
                word = words[address]
                assert tuple(src.addr[start:start+len(word)]) == word
                start += len(word)
                keep[j] = start-1
            live = set(keep.values())
            for j, v in keep.items():
                if j in out.owner:
                    continue
                old = reverse(src, v)
                new = reverse(out, j)
                assert [(p, b, u) for p, b, u in old if p in live] == [
                    (keep[p], keep[b], keep[u]) for p, b, u in new]
                counts["correspondences"] += 1
                counts["retained"] += len(new)
                counts["lost"] += len(old)-len(new)
    return counts

def five(k):
    # Both literal five-step paths from returning-supplies, section 6.
    def sides(t):
        return [ap(t, *([I]*j)) if j else vr(t) for j in range(k-2)]

    args = [I]+sides("p")+[ap(I, *([I]*(k-1)))]+sides("q")[::-1]+[I]
    row = vr("t")
    for a in reversed(args):
        row = ap(a, row)
    m = lam("t", ap(lam("p q", row), ap(I, I), ap(I, I)))
    whole = ap(m, I, I)
    top = (0, 0, 0)
    left = top+(0, 0, 0, 0)
    mid = left+(1,)*(k-1)
    source = Run(ap(whole, "end"))
    central = source.pop[source.addr.index((0,)+mid)]
    answer = source.pop[1]
    assert source.rank[central] >= k-1 and (central, "result") in source.edges[answer]
    old = reverse(source, answer)
    assert any(b == central for _, b, _ in old)
    ends, common, indices = [], [], []
    for side in (0, 1):
        code, labels = ap(whole, "end"), names(ap(whole, "end"))
        for p in [top+((0, 1) if not side else (1,)), mid+(0,)*(k-1),
                  left+(1,)*((2*k-2)*side), top+(0,), top]:
            code, labels, _ = step(code, labels, {(0,)+p})
        r = Run(code)
        common.append(code)
        retained, offset = [], 0
        for a in r.addr:
            route = labels[a]
            assert tuple(source.addr[offset:offset+len(route)]) == route
            offset += len(route)
            retained.append(offset-1)
        assert offset == len(source.addr)
        keep = set(retained)
        end = retained.index(answer)
        assert [z for z in old if z[0] in keep] == [
            tuple(retained[x] for x in z) for z in reverse(r, end)]
        ends.append(end)
        indices.append(retained.index(central))
    assert common[0] == common[1] and ends[0] == ends[1]
    assert indices[0] != indices[1]
    return dict(cells=k, end=ends[0], incoming=indices, rank=source.rank[central])

def shape(j, b, rest=()):
    if j == 0:
        return ((0,)+rest+(-1,))
    tail = rest
    for _ in range(b):
        tail = shape(j-1, b, tail)
    return (j,)+tail+shape(j-1, b)*b+(-1,)


def check_shape(n, b):
    r, w, z, ds, ws = calls(n, b)
    first, last = w[0][1], w[0][3]
    assert r.rank[z] == n+5
    assert max(r.heights[first:last+1]) == r.heights[z]+2
    assert min(r.heights[first:last+1]) == r.heights[z]
    path = reverse(r, z)
    assert path == lexical(r, z)
    assert {p: k for p, k, _ in path} == backtrack(r, z)
    actual = set(path)
    peaks = []
    incoming = Counter()
    for dest, arrows in r.edges.items():
        for src, role in arrows:
            incoming[src, role] += 1
    for i, f, x, u in w:
        assert (r.frame[x], x, u) in actual
        assert r.live[x][:-1] == r.live[u] == r.live[z]
        assert r.rank[f] == i+3 and r.rank[x] == i+4
        assert (ds[i]+2, "insert") in r.edges[f] and (f, "result") in r.edges[x]
        assert (x, "insert") in r.edges[z] and (x, "result") in r.edges[z]
        assert incoming[x, "insert"] == incoming[x, "result"] == 1
    for threshold in range(n+1):
        chosen = [(i, v, u) for i, _, v, u in w if i >= threshold]
        visits = sorted([(v, i-threshold) for i, v, _ in chosen]+
                        [(u, -1) for _, _, u in chosen])
        assert tuple(t for _, t in visits) == shape(n-threshold, b)
        first_use = min(u for _, _, u in chosen)
        early = [(i, v, u) for i, v, u in chosen if v < first_use]
        assert [u for _, _, u in early] == sorted(u for _, _, u in early)[::-1]
        assert Counter(i for i, _, _ in early) == {
            i: b**(n-i) for i in range(threshold, n+1)}
        peak = intervals((r.frame[v], v, u) for _, v, u in chosen)
        assert peak == len(early)
        peaks.append(peak)
    return dict(b=b, level=n, visits=len(r.addr), recipient_rank=r.rank[z],
                distinct=len(w), pending=peaks, height_overhead=2)


def check_clear():
    # Inlined w's, no reliance on the rank computation in the unshared run.
    from directed_check import advance, full

    def update(b, w):
        # w is closed so it passes freely under both binders.
        return lam("r x", ap(K, O, ap(repeat(w, b, "r"), repeat(ap(w, I), b, "x"))))

    sizes = []
    for b, n in ((2, 5), (3, 4), (4, 3)):
        a = J
        for _ in range(n):
            a = update(b, a)
            s = advance(a, {p for p, u in raw(a) if u[0] == "@" and u[1] == K})[0]
            s = advance(s, {p for p, u in raw(s) if u[0] == "@" and u[1] == I})[0]
            assert full(full(s)) == J
        sizes.append(sum(1 for _ in raw(a)))
    examples = 0
    for f in [I, F, O, DUP, ap(O, I), lam("m", ap("m", "m", O))]:
        for t in [I, O, ap(O, DUP)]:
            d, x = driver(f, 2, t)
            # The half is inert except in the two components of its tags.
            assert all(any(p[:len(q)] == q for q, a in raw(d) if a == ap(O, O, t))
                       for p in sites(d))
            s = x
            for p in [(0, 0), (0,), ()]:
                s = advance(s, {p})[0]
            # Clear both J calls per payload while all syntax is guarded.
            while True:
                heads = {p for p, u in raw(s) if u[0] == "@" and u[1] == ap(J, I, I)}
                if not heads:
                    break
                p = max(heads)
                for rel in ((0, 0), (1, 0), (0,), (1,), (0,), (1,), ()):
                    s = advance(s, {p+rel})[0]
            for g in (K, I):
                s = advance(s, {p for p, u in raw(s) if u[0]=="@" and u[1] == g})[0]
            arg = value(s, (1, 1))
            while arg != J:
                s = advance(s, {(1, 1)+min(sites(arg))})[0]
                arg = value(s, (1, 1))
            assert s == ap(f, x)
            examples += 1
    return dict(sizes=sizes, unfolding=examples)


def main():
    tests = [check_shape(n, b) for b, peak in ((2, 5), (3, 4), (4, 3))
             for n in range(peak+1)]
    print(json.dumps(dict(histories=scan(), five_step=[five(k) for k in [4, 9, 32]],
                          clearing=check_clear(), blocks=tests), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
