"""Direct test of the head-chain containment assertion. Python 3.12."""
from collections import Counter
from itertools import count, product
from random import Random

# Named terms. Every contraction starts with pairwise distinct binder names.
def app(a, b):
    return ('A', a, b)


def lam(x, u):
    return ('L', x, u)


def fresh(t):
    supply = count()
    def visit(a, env):
        if not isinstance(a, tuple):
            return env[a]
        if a[0] == 'A':
            return app(visit(a[1], env), visit(a[2], env))
        x = next(supply)
        return lam(x, visit(a[2], env | {a[1]: x}))
    return visit(t, {})


def positions(t, p=''):
    yield p, t
    if isinstance(t, tuple):
        if t[0] == 'A':
            yield from positions(t[1], p+'l')
            yield from positions(t[2], p+'r')
        else:
            yield from positions(t[2], p+'b')


def is_redex(t):
    return (isinstance(t, tuple) and t[0] == 'A' and
            isinstance(t[1], tuple) and t[1][0] == 'L')


def replace(t, x, a):
    if not isinstance(t, tuple):
        return a if t == x else t
    if t[0] == 'L':
        return lam(t[1], replace(t[2], x, a))
    return app(replace(t[1], x, a), replace(t[2], x, a))


def step(t, p):
    if not p:
        assert is_redex(t)
        _, x, body = t[1]
        return replace(body, x, t[2])
    if p[0] == 'l':
        return app(step(t[1], p[1:]), t[2])
    return (t[0], t[1], step(t[2], p[1:]))


def run(t, cap):
    stack, events = [], []
    env, pos, parent, jump = {}, '', None, None
    for i in range(cap):
        if not isinstance(t, tuple):
            a, e, p, owner = env[t]
            events.append((pos, 'lookup', parent, jump, owner))
            t, env, pos, parent, jump = a, e, p, owner, i
        elif t[0] == 'A':
            events.append((pos, 'push', parent, jump, None))
            stack.append((t[2], env, pos+'r', i))
            t, pos, parent, jump = t[1], pos+'l', i, None
        elif stack:
            events.append((pos, 'pop', parent, jump, None))
            env = env | {t[1]: stack.pop()}
            t, pos, parent, jump = t[2], pos+'b', i, None
        else:
            events.append((pos, 'display', parent, jump, None))
            break
    return events


def intervals(events, times, i):
    out = set()
    while i is not None:
        p, _, parent, jump, _ = events[i]
        if jump is not None:
            assert p == events[parent][0]+'r'
            assert events[jump][4] == parent
            out.add((times[parent], times[jump]))
        i = parent
    return out


stats = Counter()


def project(state, pos):
    term, events, times = state
    keep = []
    for i, (p, kind, _, _, owner) in enumerate(events):
        if p in (pos, pos+'l') or (owner is not None and events[owner][0] == pos):
            continue
        keep.append(i)
    term = fresh(step(term, pos))
    later = run(term, len(keep))
    assert len(later) == len(keep)
    for j, i in enumerate(keep):
        assert events[i][1] == later[j][1]
        if events[i][1] == 'lookup':
            assert keep[later[j][4]] == events[i][4]
    return term, later, [times[i] for i in keep]


def records(state, limit):
    term, events, times = state
    # The first retained visit after the cut can be beyond the original
    # trace budget. Its ancestors are inside. Obtain this one visit in the
    # current run. Its exact later timestamp is never used as an endpoint.
    if not times or times[-1] < limit:
        more = run(term, len(times)+1)
        assert len(more) == len(times)+1 and more[:-1] == events
        events, times = more, times+[limit]
    for i, stop in enumerate(times):
        start = times[i-1] if i else 0
        pairs = intervals(events, times, i)
        assert all(a < b <= start for a, b in pairs)
        for cut in range(start, stop):
            yield cut, pairs, stop


def check(t, cap=75, levels=4):
    t = fresh(t)
    tr = run(t, cap)
    root = t, tr, list(range(1, len(tr)+1))
    chain = [set() for _ in tr]
    current = root
    while any(e[1] == 'lookup' for e in current[1]):
        for cut, pairs, _ in records(current, len(tr)):
            chain[cut].update(pairs)
        term = current[0]
        if sum(1 for _ in positions(term)) > 800:
            assert cap > 10
            stats['shorter_prefix'] += 1
            return check(t, cap//2, levels)
        p = ''
        while not is_redex(term):
            assert term[0] == 'A'
            p, term = p+'l', term[1]
        current = project(current, p)
    stats['starts'] += 1
    stats['cap_'+str(cap)] += 1
    stats['truncated'] += tr[-1][1] != 'display'
    for pairs in chain:
        for (a,b), (c,d) in product(pairs, repeat=2):
            assert not a < c < b < d

    def walk(state, left):
        stats['paths'] += 1
        for cut, pairs, stop in records(state, len(tr)):
            stats['cuts'] += 1
            assert pairs <= chain[cut], (t, cut, pairs, chain[cut])
            stats['intervals'] += len(pairs)
            if stop > cut+1 and pairs:
                stats['next_deleted_'+tr[cut][1]] += 1
        if not left:
            return
        if sum(1 for _ in positions(state[0])) > 1100:
            stats['omitted_successors'] += 1
            return
        for p, node in positions(state[0]):
            if is_redex(node):
                walk(project(state, p), left-1)
    walk(root, levels)
    return chain


def controls():
    I = lam('x', 'x')
    D = lam('x', app('x', 'x'))
    E = lam('x', app(app('x','x'),app('x','x')))
    O = app(D, D)
    for a, b, c in product([I, D, E, O], repeat=3):
        yield app(app(a,b),c)
        yield app(a,app(b,c))
        yield app(lam('u', app(app('u', a), 'u')), app(b,c))
        yield app(lam('u', app(lam('v', app('v','u')), app(a,'u'))), app(b,c))
    rng = Random(25012026)
    def gen(n, depth):
        if n <= 0 and depth:
            return rng.randrange(depth)
        if depth == 0 or rng.randrange(4) == 0:
            return lam(depth, gen(n-1, depth+1))
        k = rng.randrange(n)
        return app(gen(k, depth), gen(n-1-k, depth))
    for _ in range(600):
        yield app(gen(rng.randrange(1, 8), 0), gen(rng.randrange(1, 6), 0))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    for index, trial in enumerate(controls()):
        chain = check(trial)
        if index == 135:
            assert (10, 73) in chain[74]
    for kind in ['push', 'pop', 'lookup']:
        assert stats['next_deleted_'+kind] > 0
    print(dict(sorted(stats.items())))
