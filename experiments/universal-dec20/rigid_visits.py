"""Closed controls and finite visit comparisons for §§144–147.

Paths use a bounded stack check on terms whose permanent pushes are
proved in the note. No general test of divergence or permanence.
"""
from collections import Counter
from itertools import product

from cuts import I, D, O, app, change, lam, redexes, stats as transfer
from frames import K, J, fire, head, spine, stats
from supplied import choice

counts = Counter()


def block(start, bound):
    """Read actual visits, with input addresses, and record pending pushes."""
    (term, env, path), stack, events = start, [], []
    for i in range(bound):
        if isinstance(term, int):
            events.append(('v', path))
            term, env, path = env[term]
        elif len(term) == 2:
            events.append(('+', path))
            left = term[0], env, path+(0,)
            right = term[1], env, path+(1,)
            stack.append((i, left, right))
            term, env, path = left
        else:
            events.append(('-', path))
            if not stack:
                raise AssertionError("unexpected binder, check the example")
            env = (stack.pop()[2],) + env
            term, path = term[0], path+(0,)
    if not stack:
        raise AssertionError("no pending push in prefix, UNKNOWN")
    i, left, right = stack[0]
    return events[:i+1], left, right


def paths(term, levels):
    """Drop the untouched suffix on a left visit and start anew on a right."""
    def rec(start, w=()):
        short = block(start, 112)
        long = block(start, 224)
        assert short == long, "pending push changed, UNKNOWN"
        events, *children = short
        yield w, ''.join(c for c, _ in events), [p for _, p in events]
        if len(w)+1 < levels:
            for i, child in enumerate(children):
                yield from rec(child, w+(i,))
    yield from rec((term, (), ()))


def drivers(modify=None):
    # t,h,v,d have indices 3,2,1,0. W calls t on the left.
    def build(q):
        tail = app(0, 3, 2, 1, 0)
        if modify is None:
            body = (app(q, 3, 2, I, q), tail)
        else:
            n, p = modify
            if n == 0:
                body = app(p, app(q, 3, 2, I, q), tail)
            else:
                body = app(q, 3, 2, I, (p, q), tail)
        return lam(4, body)
    return build(0), build(3)


def samples():
    left, other = drivers()
    for h, v in ((O, K), (J, O), ((O, I), D)):
        z = app(left, left, h, I, left)
        for a in (left, other):
            y = app(a, left, h, v, a)
            assert head(y, 4) == (z, y)
            assert head(z, 4) == (z, z)
            counts['actual_returns'] += 2
            for w, word, _ in paths(y, 9):
                assert word == '++++'+'v'*len(w)+'----+'
                counts['trace_blocks'] += 1
            # Uniform p family on the unsplit promise
            for p in (I, O, lam(2, I), lam(1, O)):
                l, b = drivers((0, p))
                a0 = l if a == left else b
                y0 = app(a0, l, h, v, a0)
                z0 = app(l, l, h, I, l)
                assert head(y0, 4) == app(p, z0, y0)
                if p == I:
                    for original, code in zip((left, other), (l, b)):
                        assert fire(code, (0,)*5) == original
                counts['unsplit'] += 1
            # At the one-input end, the tuple itself depends on p.
            for b0, a0 in ((O, I), (K, O), (I, J)):
                p, actual, c = choice(3, b0, a0)
                l, b = drivers((1, p))
                top = l if a == left else b
                answer = app(top, l, h, v, top)
                term = head(answer, 4)
                assert term == (app(l, l, h, I, (p, l)), answer)
                term = head(term, 4, (0,))
                cost = 1+4+5+3
                term = head(term, cost, (0, 0, 1, 1))
                term = head(term, cost+1, (0, 0, 1))
                term = head(term, cost, (0, 0, 0, 0, 0, 0))
                assert term[0][0] == app(actual, l, h, I, c)
                term = head(term, 4+6, (0, 0))
                term = head(term, cost, (0, 1, 0, 0, 0, 0))
                term = head(term, cost, (0, 1, 1))
                term = head(term, 8+8, (0, 1))
                assert term == app(b0, a0, answer)
                counts['split'] += 1


def test_half(t):
    n = 0
    while isinstance(t, tuple) and len(t) == 1:
        t = t[0]
        n += 1
    assert n > 0
    d, vals = spine(t)
    assert d == 0 and len(vals) >= 2 and vals[-2] == 0
    e, rv = spine(vals[-1])
    assert e == 0 and len(rv)+1 == len(vals) and rv[-1] == 0
    return n-1, len(vals)-2


def parse(t):
    left, rights = spine(t)
    r, k = test_half(left)
    assert r <= k and r+1 <= len(rights)
    assert test_half(rights[r]) == (k, k)
    for child in rights[r+1:]:
        assert parse(child) == k
    return k


def single_replay(t, p, changed, origin):
    # Mark any single subtree. Replace it by a free name, and try the
    # specified step unless it is masked. Compare every uncovered node.
    from replay import nodes, graft, at

    def below(q, s):
        return q[:len(s)] == s

    for mark in nodes(t):
        dept = sum(len(at(t, mark[:j])) == 1 for j in range(len(mark)))
        src = graft(t, mark, dept)
        dst = src if below(p+(0,), mark) else fire(src, p)
        covered = set()
        for q, w in origin.items():
            if any(below(r, mark) for r in w):
                covered.add(q)
                continue
            if any(q[:i] in covered for i in range(len(q))):
                continue
            u, v = at(changed, q), at(dst, q)
            if isinstance(u, int):
                assert u == v
            else:
                assert len(u) == len(v)
        counts['open_replays'] += 1


def compare(term, k, levels):
    assert parse(term) == k
    before = list(paths(term, levels))
    for p in redexes(term):
        changed, origin = change(term, p)
        assert parse(changed) == k
        if k < 3 and levels == 5:
            single_replay(term, p, changed, origin)
        counts['grammar_steps'] += 1
        for (w, _, src), (v, _, dst) in zip(before, paths(changed, levels), strict=True):
            assert w == v and [r for q in dst for r in origin[q]] == src
            counts['visit_words'] += 1


def trees():
    def arm(j, k, back):
        # Loose terms include reducible expressions, free local variables
        # under another binder and data that use the saved parameter.
        a = [(I, 0), O, (1,), 0, j]
        b = a[::-1]
        if back:
            a, b = b, a
        return lam(j+1, (app(0, *a[:k], 0), app(0, *b[:k], 0)))

    for k in range(6):
        for r in range(k+1):
            front, rear = arm(r, k, False), arm(k, k, True)
            obj = app(front, *[I, D, J, O, K][:r], rear)
            compare(obj, k, 5)
            compare((obj, obj), k, 4)
    for drv in drivers():
        term = app(drv, drivers()[0], O, K, drv)
        for _ in range(4):
            try:
                value = parse(term)
            except AssertionError:
                value = None
            assert value == (3 if drv == drivers()[0] else None)
            counts['pending_tests'] += 1
            term = head(term, 1)


def pointwise():
    # G^i a applied to delta. Test the exact visits up to depth i+2.
    arm = lam(1, app(1, (0, 0)))
    a = lam(1, (arm, arm))
    g = lam(2, app(0, (1, 0)))
    assert head((g, a), 1) == lam(1, (0, (a, 0)))
    assert head(a, 1, (0,)) == head(lam(1, (0, (a, 0))), 1, (0, 1))
    t = a
    for i in range(7):
        mark = (0,) + (1,)*i
        for w, _, src in paths((t, D), i+3):
            hit = any(p[:len(mark)] == mark for p in src)
            assert hit == (len(w) >= i)
            counts['cut_controls'] += 1
        t = (g, t)


if __name__ == "__main__":
    samples()
    trees()
    pointwise()
    print(dict(sorted(counts.items())), dict(stats), dict(transfer))
