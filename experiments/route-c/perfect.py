"""Literal back blocks, n-ary fixed point and tag readings. Dummy front."""
from beta import parse, steps, subst
from copy_patterns import fire, get
from directions import D, I, tag
from recurrence import at, mark, erase
from return_cut import tracked
import reference


def num(j):
    return '(λh.h ' + ' '.join([I]*(j+1)) + ')'


def tail(a, t):
    return f'(q p q {a} {t})'


def stage(a, t, x, v):
    return f'(p p q {a} {t} ({a} {x}) {v})'


def layer(r, arg):
    t0, t1 = num(0), num(1)
    v = tail('b', t0)
    for _ in range(r-1):
        v = f"({stage('b', t1, arg, tail('b', t1))} {v})"
    return f"(λb.b {D} {stage('b', t0, arg, v)})"


def literal(r):
    l = f"(λl v.{layer(r, '(l l v)')})"
    successor = f'(λh.t h {I})'
    newborn = tail('a', successor)
    # A normal dummy front ending in I, at the variable t.
    front = f'(t {I})'
    child = f'(p p q a {successor} w {newborn})'
    f = parse(f"(λp q a t w v.{stage('a', 't', front, f'({child} v)')})")
    raw = f'(t {I} {l} {l} {I})'
    back = stage('a', successor, raw, newborn)
    g = parse(f"(λp q a t.{back} {tail('a', 't')})")
    assert all(next(steps(v), None) is None for v in (f, g))

    def install(s):
        return subst(subst(parse('λp q.' + s)[0], f)[0], g)
    t = install(f'{l} {l} {I}')
    b = subst(install('λz.' + layer(1, 'z'))[0], t)
    c = subst(install('λz.' + layer(r, 'z'))[0], t)
    return t, b, c


def check_step(t, p):
    named, _ = reference._named(t, [], 0)
    expected = reference._debruijn(reference._contract(named, p), [])
    out = fire(t, p)
    assert out == expected
    return out


def heads(t, pos, n):
    for j in reversed(range(n)):
        t = check_step(t, pos+(0,)*j)
    return t


def check(r, depth):
    t, b, c = literal(r)
    assert heads(t, (), 2) == c
    tail_pos = (0, 1, 1)
    slots = [(0, 1, 0, 1, 1)]
    for _ in range(r-1):
        b = heads(b, tail_pos, 4)
        child = tail_pos + (0,)
        for stage_index in [(0, 0, 1), (1, 1)]:
            b = check_step(b, child+stage_index+(0, 0))
        u = child + (0, 1, 1)
        # N0 I -> I I -> I, then I L -> L.
        for size in (3, 3, 2):
            b = check_step(b, u+(0,)*size)
        slots.append(u)
        tail_pos += (1,)
    assert b == c
    assert all(get(c, p) == t for p in slots)
    for j in range(12):
        l = t[0][0]
        raw = ((((parse(num(j)), parse(I)), l), l), parse(I))
        raw = check_step(raw, (0,)*3)
        for size in range(j+3, 2, -1):
            raw = check_step(raw, (0,)*size)
        assert check_step(raw, (0,)*2) == t

    # Reuse only one continuation after verifying the whole proper L
    # interior at every child. All fields have the same bare syntax.
    current = mark(t)
    # The root f in H and the t0 index are outside the recursive
    # children. Their heights must stay cold at each possible exit.
    root_f = (0, 1)+(0,)*6
    index = (0, 1, 0, 0, 1)
    assert get(c, index) == parse(num(0))
    seen = set()
    for k in range(depth):
        field = tracked(tracked(current, (0,), 1), (), 1)
        assert erase(field) == c
        assert all(h == 0 for _, h in at(field, (0, 0, 1)+tag)[0])
        for address in (root_f, index):
            assert all(h == 0 for _, h in at(field, address)[0])
        for p in slots:
            sub = at(field, p)
            for pos in [(0, 0), (0, 1)]:
                assert at(sub, pos)[1] == at(current, (0, 1))[1]
            seen.add(p)
        current = at(field, slots[k % r])
    assert len(seen) == r
    # The head of a recursive copy itself heats up at every step.
    assert max(h for _, h in at(current, (0, 0))[0]) == depth
    print(f'arity {r}: {r-1} back blocks, 12 numerals, {depth} levels')


if __name__ == '__main__':
    for arity in (2, 3, 4):
        check(arity, 5)
