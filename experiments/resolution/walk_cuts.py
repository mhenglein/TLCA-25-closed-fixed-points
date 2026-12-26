"""Finite controls for notes/resolution/nonfixed-walk.md. Python 3.12.

The same terms are reduced on two actual paths. Within each walk, literal
copy stamps and a backward calculation on pending slots must agree. Grouping
uses by use time and by their owners at later cuts are separate checks.
The 500-visit guard raises an error. No infinite conclusion is tested.
"""
from bisect import bisect_left
from collections import Counter, defaultdict

# Named constructors for the examples. Operations on reductions use indices.

def app(t, *args):
    for u in args:
        t = (t, u)
    return t


def lam(xs, t):
    for x in reversed(xs.split()):
        t = ('L', x, t)
    return t


def let(x, v, b):
    return app(lam(x, b), v)


def index(t, env=()):
    if isinstance(t, str):
        return env.index(t) if t in env else t
    if len(t) == 2:
        return (index(t[0], env), index(t[1], env))
    return (index(t[2], (t[1],) + env),)


def shift(t, k=1, j=0):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        return t + (k if t >= j else 0)
    return tuple((shift(q, k, j + (len(t) == 1)) for q in t))


def sub(t, n, j=0):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        if t == j:
            return shift(n, j)
        return t - int(t > j)
    return tuple((sub(a, n, j + (len(t) == 1)) for a in t))


def beta(t, p):
    if not p:
        assert len(t) == 2 and isinstance(t[0], tuple) and (len(t[0]) == 1)
        (m,), n = t
        return sub(m, n)
    assert isinstance(t, tuple) and 0 <= int(p[0]) < len(t)
    return tuple((beta(a, p[1:]) if i == int(p[0]) else a for i, a in enumerate(t)))


def example():
    return let('a', lam('x', app('f', 'x')), let('b', lam('y', app('a', 'y')), app('f', app('b', 'z'))))


def switches(repeat=False):
    K, H = (lam('p q', 'p'), lam('p q', 'q'))
    A = lam('x k', app('x', app('f', 'k'), app('f', 'k')))
    C = lam('x k', app('x', app('a', K, 'k'), app('b', H, 'k')))
    t = app('f', app('c', K, app('c' if repeat else 'd', K if repeat else H, 'z')))
    return let('a', A, let('b', 'a', let('c', C, let('d', 'c', t))))


def stack_switch():
    K, H = (lam('p q', 'p'), lam('p q', 'q'))
    A = lam('k x', app('x', app('f', 'k'), app('f', 'k')))
    C = lam('k x', app('x', app('a', 'k', K), app('b', 'k', H)))
    t = app('f', app('c', app('d', 'z', H), K))
    return let('a', A, let('b', 'a', let('c', C, let('d', 'c', t))))


def path(n):

    def Z(i):
        if i == 0:
            return 'z'
        if i == 1:
            return lam('r1', app('f', 'r1'))
        return lam('r' + str(i), app('f', app('r' + str(i), Z(i - 2))))

    def E(i, a):
        if i == 0:
            return a
        v = 'v' + str(i)
        return lam(v, app(a, E(i - 1, v)))
    return let('a', Z(n), let('b', E(n, 'a'), app('f', app('b', Z(n - 1)))))


def omitted():
    return let('a', lam('x', app('f', 'x')), let('b', lam('y', let('e', 'y', app('a', 'e'))), app('f', app('b', 'z'))))


def dip():
    return let('b', lam('y k', app('k', 'y')), app('b', 'z', lam('d', app('f', 'd'))))


def decorate(term, address=''):
    if not isinstance(term, tuple):
        return 'v', term, address, (), frozenset()
    args = tuple(decorate(t, address + str(i)) for i, t in enumerate(term))
    return 'L' if len(term) == 1 else 'a', None, address, args, frozenset()


def install(node, owner, saved, depth=0):
    tag, value, address, args, stamps = node
    if tag == 'v' and value == depth:
        return 'R', owner, address, (saved,), stamps
    if tag == 'R':
        return node
    # In these walks every supplied operand is closed except for f and z
    # and references already installed. No index beyond depth can occur.
    if tag == 'v' and isinstance(value, int):
        assert value < depth
    body = tuple(install(t, owner, saved, depth + (tag == 'L')) for t in args)
    return tag, value, address, body, stamps


def stamp(node, x):
    tag, value, address, args, stamps = node
    return tag, value, address, tuple(stamp(t, x) for t in args), stamps | {x}


def selected(events, cut):
    """Solve (1) downwards without reading any stamps."""
    by_owner = {}
    for x in reversed(range(cut)):
        tag, owner, stack = events[x]
        if tag == 'use' and all(b not in by_owner for b in stack):
            assert owner not in by_owner
            by_owner[owner] = x
    return set(by_owner.values())


def walk(term):
    node = decorate(term)
    events, marks, pushes, stack = [], [], {}, []
    for i in range(500):
        tag, value, address, args, stamps = node
        marks.append(stamps)
        assert stamps == selected(events, i)
        pending = tuple(b for b, _ in stack)
        if tag == 'v':
            assert not stack and value in ('z', 'f')
            events.append(('stop', None, ()))
            return events, marks, pushes
        if tag == 'a':
            op, arg = args
            if op[:2] == ('v', 'f') and not stack:
                events.append(('stop', None, ()))
                node = arg
            else:
                events.append(('push', i, pending))
                pushes[i] = address
                stack.append((i, arg))
                node = op
        elif tag == 'L':
            b, arg = stack.pop()
            events.append(('pop', b, pending))
            node = install(args[0], b, arg)
        else:
            assert tag == 'R'
            events.append(('use', value, pending))
            node = stamp(args[0], i)
    raise RuntimeError("walk exceeded 500 visits")


def project(term, script):
    events, marks, pushes = walk(term)
    survivors = list(range(len(events)))
    for address in script:
        remove = {b for b in pushes if pushes[b] == address}
        keep = [i for i, (_, b, _) in enumerate(events) if b not in remove]
        term = beta(term, address)
        later, stamps, pushes = walk(term)
        assert len(later) == len(keep)
        for i, (tag, b, stack) in enumerate(later):
            prev = keep[b] if b is not None else None
            assert (tag, prev, tuple(keep[j] for j in stack)) == events[keep[i]]
        # Include cuts whose next event disappears.
        kept = set(keep)
        for v, bits in enumerate(marks):
            image = bisect_left(keep, v)
            assert bits & kept == {keep[x] for x in stamps[image]}
        survivors = [survivors[j] for j in keep]
        events, marks = later, stamps
    return term, survivors


def spans(h):
    rows = []
    for x, y in sorted(h.items()):
        if x == y:
            continue
        a, b = sorted((x, y))
        sign = 1 if x < y else -1
        if rows and a <= rows[-1][1]:
            assert rows[-1][2] == sign
            rows[-1][1] = max(rows[-1][1], b)
        else:
            rows.append([a, b, sign])
    return rows


def check(term, left, right, stats):
    t = index(term)
    events, marks, _ = walk(t)
    slots = [b for _, b, _ in events]
    pop = {b: i for i, (tag, b, _) in enumerate(events) if tag == 'pop'}
    uses = [i for i, (tag, _, _) in enumerate(events) if tag == 'use']
    u, p = project(t, left)
    v, q = project(t, right)
    assert u == v and len(p) == len(q)
    h = dict(zip(p, q))
    inverse = dict(zip(q, p))
    for x, y in h.items():
        tx, a, sx = events[x]
        ty, b, sy = events[y]
        assert tx == ty and (x == y) == (tx == 'stop')
        if x != y:
            assert h[a] == b and tuple(h[i] for i in sx) == sy
    moves = set(h) | set(inverse)
    blocks = spans(h)
    loc = {x: j for j, (a, b, _) in enumerate(blocks) for x in range(a, b+1)}
    ends = [b+1 for a, b, _ in blocks]
    for a, b, _ in blocks:
        assert not events[a][2] and not events[b+1][2]

    def bit(x, cut):
        return int(x in marks[cut])

    def jump(x, b):
        return bit(x, pop[b]) - bit(x, b)

    def crossing(cut, witness):
        return {slots[x] for x in marks[witness] if slots[x] < cut <= x}

    for cut in range(len(events)):
        for w in range(cut, len(events)):
            owners = crossing(cut, w)
            if any(pop[b] >= cut for b in owners):
                continue
            for x in uses:
                if x >= cut:
                    break
                assert bit(x, cut) - bit(x, w) == sum(jump(x, b) for b in owners)
                stats['crossings'] += 1

    # Build the graph from use blocks. Recover groups separately in birth
    # order at each cut below, including cuts with a nonempty stack.
    acts = defaultdict(dict)
    for j, end in enumerate(ends):
        visible = {x for x in marks[end] & moves if loc[slots[x]] < loc[x] == j}
        for a, b, _ in spans({x: h[x] for x in visible if x in h}):
            activation = tuple(sorted((x for x in visible if a <= x <= b), reverse=True))
            group = tuple(slots[x] for x in activation)
            assert list(group) == sorted(group)
            assert len({loc[c] for c in group}) == 1 and j not in acts[group]
            acts[group][j] = activation

    def live(i, cut):
        use = {slots[x]: x for x in marks[cut] & moves if loc[slots[x]] == i < loc[x]}
        for b in use:
            for g in (h, inverse):
                if b in g:
                    assert use[g[b]] == g[use[b]]
        present = {}
        for a, b, _ in spans({c: h[c] for c in use if c in h}):
            group = tuple(c for c in sorted(use) if a <= c <= b)
            activation = tuple(use[c] for c in group)
            assert acts[group][loc[activation[0]]] == activation
            present[group] = activation
        return present

    def special(group):
        return group[0], pop[group[-1]] + 1

    def later(i):
        return [v for g in acts if loc[g[0]] > i for v in special(g)]

    edges = defaultdict(list)
    for g, labels in acts.items():
        i = loc[g[0]]
        for cut in special(g):
            stats['special'] += 1
            stats['pending'] += bool(events[cut][2])
            for w in map(ends.__getitem__, labels):
                owners = crossing(cut, w)
                assert all(pop[b] < cut for b in owners)
                for x in uses:
                    if x not in moves or loc[slots[x]] >= i:
                        continue
                    if x in h:
                        assert bit(x, cut) == bit(h[x], cut)
                    if loc[x] <= i:
                        assert bit(x, cut) == bit(x, w) + sum(jump(x, b) for b in owners)
        for j, activation in labels.items():
            for cut in ends + later(i):
                assert bool(set(activation) & marks[cut]) == (live(i, cut).get(g) == activation)
            for d in acts:
                if loc[d[0]] != j:
                    continue
                q0, r = special(d)
                changes = {bit(x, r) - bit(x, q0) for x in activation}
                sums = {sum(jump(x, b) for b in d) for x in activation}
                assert sums == changes and len(sums) == 1 and sums <= {0, 1}
                if 1 in sums:
                    edges[g].append((j, d))
            for cut in ends[j:] + later(j):
                paid = sum(d in live(j, cut) for k, d in edges[g] if k == j)
                assert bit(activation[0], cut) + paid == 1

    def paths(g):
        yield (g,)
        for _, d in edges[g]:
            for path_ in paths(d):
                yield (g,) + path_

    def reaches(g, j, d):
        return any(p[-1] == d for k, u in edges[g] if k == j for p in paths(u))

    for g, labels in acts.items():
        i = loc[g[0]]
        for k in range(i+1, len(blocks)):
            sign = -blocks[i][2] * blocks[k][2]
            diff = int(g in live(i, ends[k])) - int(g in live(i, ends[k-1]))
            assert sign * diff == sum(k in acts[p[-1]] for p in paths(g)) <= 1
        for d in acts:
            if loc[d[0]] <= i:
                continue
            q0, r = special(d)
            sign = -blocks[i][2] * blocks[loc[q0]][2]
            diff = int(g in live(i, r)) - int(g in live(i, q0))
            assert sign * diff == sum(p[-1] == d for p in paths(g)) <= 1
            stats['path_counts'] += 1
            for j, a in labels.items():
                if bit(a[0], q0) != bit(a[0], r):
                    assert reaches(g, j, d)
                if bit(a[0], q0):
                    for _, child in edges[d]:
                        stats['inheritance'] += 1
                        if not bit(a[0], child[0]):
                            stats['losses'] += 1
                            assert reaches(g, j, child)

    stats.update(walks=1, visits=len(events), groups=len(acts),
                 edges=sum(map(len, edges.values())))
    return acts, edges


def redexes(t, address=''):
    if not isinstance(t, tuple):
        return
    if len(t) == 2 and isinstance(t[0], tuple) and len(t[0]) == 1:
        yield address
    for i, x in enumerate(t):
        yield from redexes(x, address + str(i))


def inside(t, first, prefix):
    script = [first]
    t = beta(index(t), first)
    while True:
        candidates = [p for p in redexes(t) if p.startswith(prefix)]
        if not candidates:
            return script
        address, = candidates
        script.append(address)
        t = beta(t, address)


def bridge_test(bridge, stats):
    """Compile a linear example. In the second one a sibling pays the loss."""
    code = []

    def bind(name, read=None):
        code.append(('push', name))
        if read:
            code.append(('use', read))
        code.append(('pop', name))

    def stop():
        code.append(('stop', None))

    bind('A0')
    bind('A1')
    stop()
    bind('B1', 'A1')
    bind('B0', 'A0')
    stop()
    if bridge:
        bind('P1')
        bind('P0')
        stop()
        bind('Q0', 'P0')
        bind('D0')
        bind('Q1', 'P1')
        bind('R0', 'B0')
        bind('D1')
        bind('R1', 'B1')
        order = ['Q0', 'D0', 'Q1', 'R0', 'D1', 'R1']
    else:
        bind('P0', 'B0')
        bind('P1', 'B1')
        stop()
        bind('Q1', 'P1')
        bind('Q0', 'P0')
        order = ['Q1', 'Q0']
    stop()
    code.extend(('use', x) for x in reversed(order))
    stop()

    born = {name: i for i, (op, name) in enumerate(code) if op == 'push'}
    used = {name: i for i, (op, name) in enumerate(code) if op == 'use'}
    seen = set()

    def build(i):
        assert i not in seen
        seen.add(i)
        op, name = code[i]
        if op == 'push':
            return app(build(i + 1), build(used[name] + 1))
        if op == 'pop':
            return lam(name, build(i + 1))
        if op == 'use':
            return name
        return 'z' if i + 1 == len(code) else app('f', build(i + 1))

    source = build(0)
    assert len(seen) == len(code)
    events, stamps, _ = walk(index(source))
    assert [(op, born.get(name)) for op, name in code] == [e[:2] for e in events]

    def arm(digit):
        term = index(source)
        rest = code.copy()
        script = []
        while True:
            now, _, addresses = walk(term)
            assert len(now) == len(rest)
            site = next((i for i in addresses if rest[i][1].endswith(digit)
                         and rest[i + 1] == ('pop', rest[i][1])), None)
            if site is None:
                assert 2 * len(script) == len(born)
                return script
            script.append(addresses[site])
            term = beta(term, addresses[site])
            rest = [e for e in rest if e[1] != rest[site][1]]

    groups, edges = check(source, arm('1'), arm('0'), stats)

    def group(char):
        return next(g for g in groups if born[char+'0'] in g)

    a, b, p, q = map(group, 'ABPQ')
    graph = {(src, dst) for src in groups for _, dst in edges[src]}
    assert graph == {(a, b), (b, q if bridge else p), (p, q)}
    r = next(i+1 for i, e in enumerate(events) if e[:2] == ('pop', q[-1]))
    bits = tuple(int(used['A0'] in stamps[v]) for v in (p[0], q[0], r))
    assert bits == ((1, 1, 0) if bridge else (1, 0, 1))
    print("A at q(P), q(Q), r(Q)", bits)


def main():
    stats = Counter()

    def four(address):
        return [address+'0', address, address+'0', address]

    right = ['', ''] + four('10001') + four('1001')
    for f, target in [(switches, '000011'), (stack_switch, '0000101')]:
        left = ['000000', '0000'] + four(target) + four('00001')
        groups, _ = check(f(), left, right, stats)
        # One owner belongs to two possible groups.
        assert set(groups[(0, 4)].values()) == {(22, 11)}
        assert set(groups[(0, 2, 4, 6)].values()) == {(49, 48, 37, 36)}

    left = ['000000', '0000'] + four('000011') + four('00001')
    groups, edges = check(switches(True), left, right, stats)
    assert set(groups[(0, 4)].values()) == {(22, 11), (47, 36)}
    assert len(edges[(0, 4)]) == 2
    assert beta(index(omitted()), '0010') == index(example())
    groups, _ = check(omitted(), ['0010'] + inside(example(), '', '1'),
                      ['0010'] + inside(example(), '00', '001'), stats)
    assert set(groups[(5, 10)].values()) == {(16, 14)}

    # Individual jumps need not be positive.
    events, stamps, _ = walk(index(dip()))
    assert len(events) == 14 and stamps[13] == {11, 12}
    assert [int(4 in stamps[v]) for v in (3, 5, 7, 9)] == [0, 1, 1, 0]
    for n in range(1, 10):
        t = path(n)
        assert n > 1 or index(t) == index(example())
        p, q = inside(t, '', '1'), inside(t, '00', '001')
        assert len(p) == len(q) == n + 1
        groups, edges = check(t, p, q, stats)
        assert len(groups) == n + 1 and sum(map(len, edges.values())) == n
    bridge_test(False, stats)
    bridge_test(True, stats)
    assert stats['pending'] and 0 < stats['losses'] < stats['inheritance']
    print(dict(stats))
    print("Separate control with jumps +1 and -1 passed.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    main()
