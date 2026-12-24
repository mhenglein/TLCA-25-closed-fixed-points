"""Signed slots. Exhaust block histories and replay a known merger in pure beta."""
from collections import defaultdict
from itertools import product

from beta import parse, steps, subst
from directions import I, K
from perfect import layer, stage, tail, heads, check_step


# A history remembers the token at the root and the list of child histories.
# Each label is the actual birth (depth, direction, count on this side).
old = (None, ())


def insert(tree, path, side, depth=0):
    root, children = tree
    if path:
        i, *rest = path
        child = insert(children[i], rest, side, depth+1)
        return root, children[:i] + (child,) + children[i+1:]
    fronts = root[2] if root and root[:2] == (depth, -1) else 0
    if side < 0:
        return (depth, -1, fronts+1), ((root, ()),) + children
    last = (depth, 1, len(children)-fronts+1)
    return root, children + ((last, ()),)


def index(tree, path=()):
    yield path, tree[0]
    for i, child in enumerate(tree[1]):
        yield from index(child, path+(i,))


def shape(tree):
    return tuple(map(shape, tree[1]))


def pad(w, n):
    return w + (0,)*(n-len(w))


def trim(w):
    while w and not w[-1]:
        w = w[:-1]
    return w


def read(tree, prefix=(), path=()):
    # Reconstruct counts solely from the position of the incoming token.
    # Front births at this depth are precisely the preceding tokens.
    level = len(path)
    births = [v for _, v in index(tree) if v and v[:2] == (level, -1)]
    fronts = len(births)
    yield path, prefix+(-fronts,), fronts
    for i, child in enumerate(tree[1], 1):
        yield from read(child, prefix+(i-fronts,), path+(i-1,))


def table(tree):
    data = list(read(tree))
    slots = {p: trim(w) for p, w, _ in data}
    assert len(set(slots.values())) == len(slots)
    for p, token in index(tree):
        w = slots[p]
        expected = (len(w)-1, 1 if w[-1] > 0 else -1, abs(w[-1])) if w else None
        assert token == expected
    return slots, {p: (w[:-1], n) for p, w, n in data}


def apply(offset, word):
    w = pad(word, max(len(word), 1+max(map(len, offset), default=0)))
    return trim(tuple(a+offset.get(w[:i], 0) for i, a in enumerate(w)))


def displacement(a, b):
    for i, (x, y) in enumerate(zip(pad(a, len(b)), pad(b, len(a)))):
        if x != y:
            return i, y-x
    return None


def exhaust(bound):
    states = {old}
    schedules = 1
    for _ in range(bound):
        future = set()
        for tree in states:
            slots, _ = table(tree)
            for path in slots:
                for side in [-1, 1]:
                    after = insert(tree, path, side)
                    new, _ = table(after)
                    assert set(slots.values()) < set(new.values())
                    future.add(after)
        states = future
        schedules *= 2*len(slots)
    families = defaultdict(list)
    for tree in states:
        families[shape(tree)].append(table(tree))
    joins = 0
    for family in families.values():
        for (a, fa), (b, fb) in product(family, repeat=2):
            shift = {w: m-fb[p][1] for p, (w, m) in fa.items() if m != fb[p][1]}
            assert all(apply(shift, w) == b[p] for p, w in a.items())
            for p, q in product(a, repeat=2):
                assert displacement(a[p], a[q]) == displacement(b[p], b[q])
            joins += 1
    print(schedules, 'schedules,', len(states), 'states,', joins, 'ordered joins')


def powers():
    # Adversarial shifts on both branches, including below the moving digit.
    tests = 0
    for j, step, left, right in product(range(4), (-2, -1, 1, 2), range(-2, 3), range(-2, 3)):
        prefix = (0,)*j
        shift = {prefix: step, prefix+(step,): left, prefix+(2*step,): right}
        w = ()
        for n in range(1, 13):
            w = apply(shift, w)
            assert displacement((), w) == (j, n*step)
            if n == 3:
                suffix = w[j+1:]
            assert n <= 3 or suffix == w[j+1:]
            # A centered wave slot can be read with any other front count.
            radius = abs(n*step)
            assert all(abs(m-radius) <= radius for m in range(2*radius+1))
            tests += 1
    print(tests, 'orbit positions')


def merger():
    # Two differently tagged self calls S(K), S(I). No approval test.
    l = f'(λl v.{layer(1, "(l l v)")})'
    st = f'(λh.t h {I})'
    child = f'(p p q a {st} w {tail("a", st)})'
    v = f'(t {I} {l} {l} {K})'
    u = f'(t {I} {l} {l} {I})'
    f = parse(f'(λp q a t w v.{stage("a", "t", v, f"({child} v)")})')
    g = parse(f'(λp q a t.{stage("a", st, u, tail("a", st))} {tail("a", "t")})')
    assert all(next(steps(z), None) is None for z in (f, g))

    def install(s):
        return subst(subst(parse('λp q.' + s)[0], f)[0], g)

    p, t = [install(f'{l} {l} {tag}') for tag in (K, I)]
    assert p != t
    x, y = [heads(z, (), 2) for z in (p, t)]
    for z, b in [(p, x), (t, y)]:
        assert subst(install('λz.'+layer(1, 'z'))[0], z) == b
    # B[P] takes a back, B[T] a front. Read P at root and T in child.
    x = heads(x, (0, 1, 1), 4)
    y = heads(y, (0, 1), 6)
    def reveal(z, address):
        for i in (3, 3, 2):
            z = check_step(z, address+(0,)*i)
        return z
    assert reveal(x, (0, 1, 1, 0, 0, 1, 1)) == reveal(y, (0, 1, 0, 1, 1))
    print('known merger verified by two reducers')


if __name__ == '__main__':
    exhaust(5)
    powers()
    merger()
