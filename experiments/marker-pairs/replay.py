"""Small independent tests for the marker calculation. Python 3.12, no libraries."""
from collections import Counter
from functools import cache
from itertools import permutations, product
import json
import sys


# Is every minimum unique? No decomposition into subtrees in this test.
def ranked(word):
    for i in range(len(word)):
        smallest = None
        for a in word[i:]:
            if a == smallest:
                return False
            if smallest is None or a < smallest:
                smallest = a
    return True


def wires():
    # A path of length 3 and one of length 2, in any order. A projected
    # sequence with <=2 distinct edges can have at most three traversals.
    checked = good = 0
    for order in permutations(range(5)):
        paths = [order[:3], order[3:]]
        for n in range(5):
            for seq in product(range(4), repeat=n):
                a = [paths[k // 2][::1 - 2 * (k % 2)] for k in seq]
                small = tuple(map(min, a))
                large = sum(a, ())
                assert ranked(small) == ranked(large)
                checked += 1
                good += ranked(large)
    return checked, good


# Tiny ordered expansions. Each root has at most two children, and address < 2.
# Compute matching and old positions directly, independent of walk generation.
def readings(t, i=0):
    yield (), (t,)
    if i < 2:
        for n in [1, 2]:
            for f in range(n + 1):
                line = [2*i] * f + [t] + [2*i+1] * (n-f)
                for kids in product(*(tuple(readings(u, i+1)) for u in line[1:])):
                    yield (tuple(s for s, _ in kids),
                           (line[0],) + sum((v for _, v in kids), ()))


def signature(left, right):
    a = left.index(4)
    b = right.index(5)
    signs = (a < b) - (a > b)
    mask = 0
    for u, v in zip(left, right, strict=True):
        if u != v:
            mask |= 1 << (u*6 + v)
    return signs, mask


def minimal(seen):
    return {(s, m) for s, m in seen if not any(
        t == s and n != m and n & m == n for t, n in seen)}


def direct():
    seen = set()
    n = 0
    a, b = list(readings(4)), list(readings(5))
    for s, u in a:
        for t, v in b:
            if t == s:
                n += 1
                seen.add(signature(u, v))
    predicted = {(0, 1 << 29)}
    for length in [1, 2, 3]:
        for word in product(range(4), repeat=length):
            if not ranked(tuple(c // 2 for c in word)):
                continue
            mask, u = 0, 4
            for v in word:
                if u != v:
                    mask |= 1 << (u*6 + v)
                u = v ^ 1
            mask |= 1 << (u*6 + 5)
            sign = 1 - 2*(min(word) % 2)
            predicted.add((sign, mask))
    assert minimal(seen) == minimal(predicted)
    return n, len(minimal(seen))


# A walk is a tree (front-entering branch, orientation, back-entering branch)
# or None. Both subwalks are in source-arm order, ignoring spatial order.
# Orientation 0 means left X faces the right front. Orientation 1 reverses it.
def walks(i, end):
    yield None
    if i < end:
        kids = list(walks(i+1, end))
        yield from (('pass', w) for w in kids if w)
        yield from product(kids, [0, 1], kids)


# A schedule for a stage consists of an instruction for its head and one for
# its terminal. A front says how many supplies, whether to fully reduce the
# raw term, and what to do at the child and at the renewed head.
def plans(w, side):
    if not w:
        return None, None
    if w[0] == 'pass':
        return (4, False, plans(w[1], side), None), None
    f, direction, b = w
    first = plans(f, side)
    last = plans(b, side)
    if direction == side:
        return ((4, False, first, None) if f else None), last
    return (5, True, last, (4, False, first, None) if f else None), None


def predicted(schedule, delay, depth=0, r=1, s=1):
    u, v = schedule
    time = 0
    delta = (2 + (depth > 0)) if delay else 0
    while u:
        n, active, child, u = u
        time = max(time, r+n-1, predicted(child, delay, depth+1, r+1, r+2))
        if active:
            time = max(time, r+2+delta)
        r += 1
    if v is not None:
        time = max(time, s+2+delta, predicted(v, delay, depth+1, s+1, s+2))
    return time


# De Bruijn terms with free a=-1 and a marked old I=-2. In an application
# (m,n,event), event ONLY prescribes which available redex to reduce.
# All selected redexes fire as soon as possible, independent of predicted().
A, OLD = -1, -2
I = (0,)
ZERO = ((1,),)


def apps(m, *args):
    for n in args:
        m = (m, n, None)
    return m


@cache
def shift(t, diff, cut=0):
    if isinstance(t, int):
        return t + diff if t >= cut else t
    if len(t) == 1:
        return (shift(t[0], diff, cut+1),)
    return (shift(t[0], diff, cut), shift(t[1], diff, cut), t[2])


@cache
def plug(t, arg, n=0):
    if isinstance(t, int):
        if t == n:
            return shift(arg, n)
        return t - 1 if t > n else t
    if len(t) == 1:
        return (plug(t[0], arg, n+1),)
    return (plug(t[0], arg, n), plug(t[1], arg, n), t[2])


def call(head, kind, plan, *args):
    for j, arg in enumerate(args):
        mark = None
        if plan is not None:
            if j == 0:
                mark = (kind, plan)
            elif j < (plan[0] if kind == 'F' else 3):
                mark = 'step'
        head = (head, arg, mark)
    return head


@cache
def generator(kind, delay, plan=None):
    if kind == 'F':
        f, g, t = 4, 3, 2
        active, child, after = plan[1:] if plan else (False, (None, None), None)
    else:
        f, g, t = 2, 1, 0
        active, child, after = plan is not None, plan or (None, None), None
    succ = ((apps(0, t+2),),)
    raw = apps(t, I, (I,)) if delay else I
    token = (A, raw, 'pay' if active else None)
    newg = call(g, 'G', child[1], f, g, succ)
    newf = call(f, 'F', child[0], f, g, succ, 1 if kind == 'F' else token, newg)
    if kind == 'F':
        body = call(f, 'F', after, f, g, t, token, apps(newf, 0))
    else:
        body = apps(newf, apps(g, f, g, t))
    for _ in range(f+1):
        body = (body,)
    return body


@cache
def erase(t, restore=False):
    if isinstance(t, int):
        return I if restore and t == OLD else t
    if len(t) == 1:
        return (erase(t[0], restore),)
    return (erase(t[0], restore), erase(t[1], restore), None)


def binder(t):
    return isinstance(t, tuple) and len(t) == 1


@cache
def advance(t, delay, develop=False):
    if isinstance(t, int):
        return t
    if binder(t):
        return (advance(t[0], delay, develop),)
    m, n, event = t
    u = advance(m, delay, develop)
    v = advance(n, delay, develop or event == 'pay')
    if binder(m) and (develop or event):
        assert event != 'pay'
        if isinstance(event, tuple):
            # Decorate a normal operator with the instructions for its body.
            # Erasing the annotations must leave EXACTLY that original operator.
            assert u == m
            u = generator(event[0], delay, event[1])
            assert erase(u) == m
        return plug(u[0], v)
    return u, v, event


# Cross-check the script of selected redexes on the erased source. This
# replay shares the substitution operations but adds no new annotations.
def replay(t, plain, pay=False):
    if isinstance(t, int):
        return plain
    if binder(t):
        return (replay(t[0], plain[0], pay),)
    x, y, ev = t
    u = replay(x, plain[0], pay)
    v = replay(y, plain[1], pay or ev == 'pay')
    if (ev or pay) and binder(plain[0]):
        return plug(u[0], v)
    return apps(u, v)


def old(t, path=()):
    if isinstance(t, int):
        return [path] if t == OLD else []
    return sum((old(u, path+(i,)) for i, u in enumerate(t[:2])), [])


def run(schedule, delay):
    f, g = generator('F', delay), generator('G', delay)
    end = call(g, 'G', schedule[1], f, g, ZERO)
    t = call(f, 'F', schedule[0], f, g, ZERO, apps(A, OLD), end)
    count = 0
    while (q := advance(t, delay)) != t:
        assert replay(t, erase(t)) == erase(q)
        count += 1
        assert count <= 60
        t = q
    assert predicted(schedule, delay) == count, (schedule, count, predicted(schedule, delay))
    [p] = old(t)
    return erase(t, True), p, count


def schedules():
    hist = Counter()
    ws = list(walks(0, 3))
    for i in [4, 7, 11, 19]:
        w = (None, 0, None)
        for _ in range(i):
            w = ('pass', w)
        ws += [w]
    for w, delay in product(ws, (False, True)):
        u, a, k = run(plans(w, 0), delay)
        v, b, l = run(plans(w, 1), delay)
        assert u == v and (a != b) == bool(w)
        hist['matches'] += 1
        hist['parallel_steps'] += k + l
    return hist


# Separate literal controls for §§5–8. A string is a variable, a pair is a
# binder, a list denotes application in ordinary left-associative order.
def db(term, context=()):
    if isinstance(term, str):
        return context.index(term)
    if isinstance(term, tuple):
        return (db(term[1], (term[0],) + context),)
    return apps(*(db(u, context) for u in term))


def bind(xs, body):
    for name in reversed(xs.split()):
        body = (name, body)
    return body


def redexes(t):
    if isinstance(t, int):
        return 0
    if binder(t):
        return redexes(t[0])
    return int(binder(t[0])) + redexes(t[0]) + redexes(t[1])


def develop(t, n, single=False):
    for _ in range(n):
        if single:
            assert redexes(t) == 1
        t = replay(t, t, True)
    return t


def literal_clocks():
    ident = ('u', 'u')
    ell = ('u', ['u', 'u'])
    rr = ('u', ['u', 'u', ident])
    w, z = [ell, ell], [ell, ell, ident]
    o = bind('b c', 'b')

    def succ(t):
        return bind('b c', ['c', t])

    def c(t):
        return [t, ident, ('h', ident)]

    def front(d, t):
        return [c(t), d, d, t, t]

    def back(t):
        return [t, rr, ('h', ell), ell]

    def field(d, old, guard=None, mask=False):
        g = bind('f g t', [['f', 'f', 'g', succ('t'), ['a', back('t')],
                            ['g', 'f', 'g', succ('t')]], ['g', 'f', 'g', 't']])
        f = bind('f g t y zz', ['f', 'f', 'g', 't', ['a', front(d, 't')],
             [['f', 'f', 'g', succ('t'), 'y', ['g', 'f', 'g', succ('t')]], 'zz']])
        def protected(op):
            return op if guard is None else [guard, op]
        if mask:
            old = [protected(ell), *old[1:]]
        return ('a', [protected(f), f, g, o, ['a', old], [protected(g), f, g, o]])

    trials = tags = 0
    for b in [0, 1, 4, 13]:
        kb = bind(' '.join(['unused'] * b + ['arg']), 'arg')
        # V uses d via normal f_d. H substituted for d leaves V normal.
        v = ('m', field('d', w, c('m'), True))
        u = ('n', [c('n'), kb, *([ident] * b), v, 'n'])
        positive = ('n', field('d', z, c('n'), True))
        hh = bind('d t', ['t', positive, ('p', u)])
        assert redexes(db(hh)) == 0
        num = o
        for i in range(7):
            q = db(back(num))
            assert develop(q, 3, True) == db(w if i else z)
            p = db(front(hh, num))
            released = develop(p, 16+b if i else 8, True)
            assert binder(released)
            assert redexes(released) == 3
            target = db(field(hh, w if i else z))
            assert develop(released, 4 if i else 3) == target
            trials += 1
            num = succ(num)
        for r in [1, 5, 14, 23]:
            ids = [ident] * (r-1)
            tag = ('tag', ['tag', ident, o])
            half = bind(' '.join(['unused']*(r-1) + ['dd', 'tt']),
                        field(hh, ['dd', *ids, 'dd', 'tt'], ['tt', o]))
            assert redexes(db(half)) == 0
            call = [half, *ids, half, tag]
            opened = develop(db(call), r, True)
            # Take the t supply at the root before work in the recursive call.
            assert binder(opened[0])
            assert plug(opened[0][0], opened[1]) == db(field(hh, call, [tag, o]))
            tags += 1
    return trials, tags


LEAN = r"""import FrontierResearch
namespace FrontierResearch.MarkerTest
open T
variable {A : Type} {p p' q q' g g' : T A}
  {h h' : T (Option (Option A))}

-- The second front takes its wrapper; the first takes its tail in the same round.
-- In (λz.(((λw.λu.h) p) (q z))) g both redexes pre-exist.
theorem tandem (hh : Par h h') (hp : Par p p') (hq : Par q q') (hg : Par g g') :
    Par (app (lam (app (ren some (app (lam (lam h)) p))
      (app (ren some q) (var none)))) g)
      (app (sub (plug p') (lam h')) (app q' g')) := by
  have a : Par (app (lam (lam h)) p) (sub (plug p') (lam h')) :=
    .root (.lam hh) hp
  have b := Par.root (.app (a.rename some) (.app (hq.rename some) (.var none))) hg
  have cancel (r v : T A) : sub (plug v) (ren some r) = r :=
    (subRen r some (plug v)).trans (subId r)
  rw [sub, cancel, sub, cancel] at b
  exact b

#print axioms tandem
end FrontierResearch.MarkerTest"""

if __name__ == '__main__':
    if sys.argv[1:] == ['--stdin']:
        print(LEAN, end='')
        sys.exit(0)
    if sys.argv[1:] or not __debug__:
        raise SystemExit("run with assertions and no arguments, or --stdin")
    print(json.dumps(dict(wires=wires(), direct=direct(), clocks=literal_clocks(), **schedules()), sort_keys=True))
