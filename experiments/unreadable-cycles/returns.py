#!/usr/bin/env python3
"""Search for a cycle of full developments after rotating two open factors.

A miss is unknown. All successes are replayed with a second representation.
Run with python3.12 -B experiments/unreadable-cycles/returns.py
"""

import collections
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
CENSUS = HERE.parent / 'small-census'
sys.path.insert(0, str(CENSUS))
import census as C
import selfcall as S

STEPS = 6
LIMIT = 160
X = ('v', 0)
QUESTIONS = (
    'λx y.y (x (λz.x) (λz.y)) y',
    'λx y.y (x (λz.x)) (λz.y y)',
    'λx y.y (y (λz u.y) (x x))',
)
CONTROLS = (
    'λx y.y (λz u.z z) (x x)',
    'λx y.y y (x (λz u.z z))',
)


def path(t, d=0):
    """Superterms of the first free input, from the input up to the body."""
    if t[0] == 'v':
        if t[1] == d:
            yield t, d
    elif t[0] == 'l':
        yield from path(t[1], d + 1)
        yield t, d
    else:
        yield from path(t[1] if C.free_in(t[1], d) else t[2], d)
        yield t, d


def collapse(t, c, d=0):
    if t == C.shift(c, d):
        return ('v', d + 1)
    if t[0] == 'v':
        return t
    if t[0] == 'l':
        return ('l', collapse(t[1], c, d + 1))
    return ('a', collapse(t[1], c, d), collapse(t[2], c, d))


def factors(body):
    # The extra outer binder makes this a test away from a first head x.
    if body[0] != 'l' or not C.free_in(body, 0):
        return
    for t, d in path(body):
        if t[0] != 'a' or C.relative_free(t, d) != {d}:
            continue
        c = C.shift(t, -d)
        if C.spine_of(c)[0] != X:
            continue
        b = collapse(body, c)
        if C.free_in(b, 0):
            continue
        b = C.shift(b, -1)
        assert C.subst(b, 0, c) == body
        yield b, c


class Cutoff(Exception):
    pass


def develop(t):
    if t[0] == 'v':
        return t
    if t[0] == 'l':
        return ('l', develop(t[1]))
    f, u = t[1:]
    if f[0] == 'l':
        r = C.beta(develop(f[1]), develop(u))
        if C.size(r) > LIMIT:
            raise Cutoff
        return r
    return ('a', develop(f), develop(u))


def find(t):
    seen = {}
    try:
        for i in range(STEPS + 1):
            if C.size(t) > LIMIT or t[0] == 'l' or not C.free_in(t, 0):
                return None
            if t in seen:
                return seen[t], i - seen[t]
            seen[t] = i
            if i < STEPS:
                t = develop(t)
    except Cutoff:
        return None
    return None


# Independent replay with named binders. Each abstraction introduces a fresh
# Python object. Re-read after a development, so duplicate binders get fresh
# names before any later round.
INPUT = object()


def named(t, ctx=(INPUT,)):
    if t[0] == 'v':
        assert 0 <= t[1] < len(ctx)
        return ctx[t[1]]
    if t[0] == 'l':
        name = object()
        return ('lambda', name, named(t[1], (name,) + ctx))
    return ('app', named(t[1], ctx), named(t[2], ctx))


def index(t, ctx=(INPUT,)):
    if not isinstance(t, tuple):
        return ('v', ctx.index(t))
    if t[0] == 'lambda':
        return ('l', index(t[2], (t[1],) + ctx))
    return ('a', index(t[1], ctx), index(t[2], ctx))


def replace(t, env):
    if not isinstance(t, tuple):
        return env.get(t, t)
    if t[0] == 'lambda':
        fresh = object()
        return ('lambda', fresh, replace(t[2], {**env, t[1]: fresh}))
    return ('app', replace(t[1], env), replace(t[2], env))


def sweep(t):
    if not isinstance(t, tuple):
        return t
    if t[0] == 'lambda':
        return ('lambda', t[1], sweep(t[2]))
    f, arg = t[1:]
    if isinstance(f, tuple) and f[0] == 'lambda':
        return replace(sweep(f[2]), {f[1]: sweep(arg)})
    return ('app', sweep(f), sweep(arg))


def live(t):
    if not isinstance(t, tuple):
        return t is INPUT
    return (t[0] == 'app' and live(t[1])) or live(t[2])


def replay(body, b, c, start, period):
    assert 0 <= start < start + period <= STEPS
    assert body == index(replace(named(b), {INPUT: named(c)}))
    t = index(replace(named(c), {INPUT: named(b)}))
    states = [t]
    for _ in range(start + period):
        u = index(sweep(named(t)))
        assert u == develop(t)
        states.append(u)
        t = u
    r = named(states[start])
    assert (not isinstance(r, tuple) or r[0] != 'lambda') and live(r)
    assert states[start] == states[-1]
    return states


def certify(f):
    for b, c in factors(f[1]):
        cycle = find(C.subst(c, 0, b))
        if cycle is not None:
            return cycle, replay(f[1], b, c, *cycle)
    return None


class Settings:
    # census.py defaults with --proposed. Only branches that can produce ONE.
    fuel, cap, iters = 400, 400, 6
    shape_steps, shape_states, shape_fuel, shape_cap = 12, 60, 2000, 600
    proposed = True


def old_one(f, depth=0):
    if not C.free_in(f[1], 0):
        return True
    if depth < 3:
        for make in (C.self_call, C.evaluation_closure, C.vacuous_transfer):
            g = make(f, Settings)
            if g is not None and g != f and old_one(g, depth + 1):
                return True
    for a in (C.c024(f, Settings.iters, Settings.fuel, Settings.cap),
              C.shape_test(f, Settings)):
        if a and a[0] == 'ONE':
            return True
    return False


def main():
    if not __debug__:
        raise SystemExit('Run without -O so the certificate checks are enabled.')
    questions = set(map(S.parse, QUESTIONS))
    controls = set(map(S.parse, CONTROLS))
    for q in QUESTIONS:
        cycle, states = certify(S.parse(q))
        print(q, cycle, [C.size(t) for t in states])
    for u in controls:
        assert certify(u) is None
        assert S.one_class(u) == 2
    listed = {S.parse(t) for t in (CENSUS / 'unsettled-13.txt').read_text().splitlines() if t.strip()}
    assert questions | controls <= listed and len(listed) == 126
    prior = {t for t in listed if S.certify(t, S.config([]))[0] != '-'}
    assert len(prior) == 33
    counts = collections.Counter()
    hits, known = set(), set()
    for size in range(1, 14):
        row = collections.Counter()
        for f in C.normals(size, 0):
            row['total'] += 1
            proof = certify(f)
            if proof is None:
                continue
            assert not old_one(f), C.show(f)
            cycle, _ = proof
            assert f not in hits
            hits.add(f)
            row['hits'] += 1
            row['outside GUARD'] += int(not C.guard_safe(f[1], 0))
            row['nontrivial cycles'] += int(cycle[1] > 1)
            if f in listed and f in prior:
                known.add(f)
        print(size, *[row[k] for k in ('total', 'hits', 'outside GUARD', 'nontrivial cycles')],
              flush=True)
        counts.update(row)
    assert (hits & listed) - prior == questions
    assert not hits & controls
    print('totals', dict(counts))
    print('listed, previously certified, new, remaining',
          len(hits & listed), len(known), len(questions), len(listed - hits - prior - controls))
    print('PASS')


if __name__ == '__main__':
    main()
