#!/usr/bin/env python3
"""Closed operators of size 13 with redexes (issue #168). See notes/redexes-13.md.

Size counts nodes: variables, abstractions and applications. The normal
operators of size 13 are the subject of notes/census-13.md. This script gives
every closed term of size 13 with a redex one fixed class (ONE) or countably
infinitely many (INF), with a certificate.

  transfer   complete developments, as in reviews/operator-twelve.md §2, reach
             a normal operator of size <= 13 within ten rounds. Its verdict
             comes from the simple tests and erasure at powers 1-3 (eleven.tag),
             and for a size-12 operator they leave, from erasure at power 4 as
             in twelve.front. Every operator the tests leave is INF by the
             audits through size 12. No term with a redex reaches a size-13
             operator that they leave.
  lambdaI    the term is a lambda-I term (C017): INF
  erase<k>   F^k z and F^k I have a common reduct, k <= 4: ONE
  nf-head    a normal form of at most 82 nodes within the developments with
  nf-safe    first head (Head.firstArgument) or Guard.Safe (C023): INF
  table      leftmost-outermost reduction reaches a normal operator of size
             <= 13 that the developments missed; its verdict as for transfer
  nf-path    a normal form with a protected route through local heads
             (twelve.protected, Address.infinite): INF
  head       head reduction reaches a head normal form lam x y.. . x M..
             (Head.firstArgument): INF
  zero       a pattern of twelve.divergent (Address.zeroFunction): INF
  cycle      weak head reduction cycles, so F has no abstraction reduct
             (Address.zeroFunction): INF
  route      a head reduct lam x.b with a route to x through binders and
             operators that stay inert for every value of x (Address.infinite)
  WIT        Theorem WIT of notes/witness-flow.md, through witness.py: INF
  tag        the tag lemma of notes/redexes-13.md §5, by hand: INF

Usage:
  python3 experiments/small-census/redexes13.py            # the census, with expected counts
  python3 experiments/small-census/redexes13.py --every    # every test where it could contradict
  python3 experiments/small-census/redexes13.py --controls # each mutation must be caught
  python3 experiments/small-census/redexes13.py --tags     # the grammars of the tag lemma
  python3 experiments/small-census/redexes13.py --list     # also print the 760 routine terms
"""
import argparse
import hashlib
import importlib.util
import pathlib
import random
import sys
import time
from collections import Counter
from functools import cache

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'operator-audit'))
import check as L    # noqa: E402  the raw grammar, developments and simple tests
import eleven as E   # noqa: E402  normality, erasure tags, lambda-I, basic tests
import twelve as T   # noqa: E402  protected routes and divergent patterns

sys.setrecursionlimit(200_000)
L.raw = cache(L.raw)            # the same grammar, memoized

ONE, INF = 'ONE', 'INF'
SIZE = 13
STEPS, CAP = 400, 4000          # weak head and head reduction: steps and node cap
NF_STEPS, NF_CAP = 3000, 3000   # leftmost-outermost normalization
MUTATION = None                 # set only by --controls and --tags


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ------------------------------------------------------------------ terms
# Terms are the tuples of check.py: an int is a de Bruijn index, (t,) an
# abstraction and (f, a) an application.

def is_lam(t):
    return isinstance(t, tuple) and len(t) == 1


def is_app(t):
    return isinstance(t, tuple) and len(t) == 2


def spine(t):
    args = []
    while is_app(t):
        args.append(t[1])
        t = t[0]
    args.reverse()
    return t, args


def rebuild(h, args):
    for a in args:
        h = (h, a)
    return h


NAMES = 'xyzuvwabcdefghijklmnopqrst'


def show(t, d=0):
    """Named syntax as census.py prints it."""
    if isinstance(t, int):
        return NAMES[d - 1 - t] if t < d else f'#{t - d}'
    if is_lam(t):
        vs = []
        while is_lam(t):
            vs.append(NAMES[d])
            d, t = d + 1, t[0]
        return 'λ' + ' '.join(vs) + '.' + show(t, d)
    h, args = spine(t)
    parts = []
    for i, a in enumerate([h] + args):
        s = show(a, d)
        if is_lam(a) or (i and not isinstance(a, int)):
            s = '(' + s + ')'
        parts.append(s)
    return ' '.join(parts)


def parse(s):
    """The named syntax of show, back to tuples."""
    toks = s.replace('(', ' ( ').replace(')', ' ) ').replace('.', ' . ').replace('λ', ' λ ').split()
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def term(env):
        if peek() == 'λ':
            take()
            names = []
            while peek() != '.':
                names.append(take())
            take()
            return L.lam(len(names), term(env + names))
        t = atom(env)
        while peek() not in (None, ')'):
            t = (t, atom(env))
        return t

    def atom(env):
        tok = take()
        if tok == '(':
            t = term(env)
            if take() != ')':
                raise ValueError(s)
            return t
        if tok not in env:
            raise ValueError(f'free variable {tok} in {s}')
        return env[::-1].index(tok)

    t = term([])
    if pos != len(toks):
        raise ValueError(s)
    return t


# ------------------------------------------------------------------ reduction

def wh_step(t):
    """One weak head step, or None at a weak head normal form."""
    h, args = spine(t)
    if is_lam(h) and args:
        return rebuild(L.inst(h[0], args[0]), args[1:])
    return None


def wh_run(t, steps=STEPS, cap=CAP):
    """Follow weak head reduction from t.

    ('whnf', s, n): a weak head normal form s after n steps.
    ('cycle', j, k, m): the k-th reduct is the j-th one applied to m further
        arguments (j < k). Since s -> s' gives s P -> s' P by a weak head step,
        weak head reduction then never ends.
    ('open', n): the budget ran out.
    """
    seen, heads = {t: 0}, {spine(t)[0]: 0}
    cur = t
    for k in range(1, steps + 1):
        nxt = wh_step(cur)
        if nxt is None:
            return ('whnf', cur, k - 1)
        if L.node(nxt) > cap:
            return ('open', k)
        if MUTATION == 'cycle':                 # a wrong test: compare heads only
            h = spine(nxt)[0]
            if h in heads:
                return ('cycle', heads[h], k, None)
            heads[h] = k
        p, m = nxt, 0
        while True:
            if p in seen:
                return ('cycle', seen[p], k, m)
            if not is_app(p):
                break
            p, m = p[0], m + 1
        seen[nxt] = k
        cur = nxt
    return ('open', steps)


def inert(m, x):
    """No reduct of m[X/x] is an abstraction, for every term X.

    Weak head reduction of m, with x and the local variables free, either
    cycles or stops at a variable head other than x. In both cases x is never
    the head on the way, so every step survives substitution for x, and the
    term has no weak head normal form that is an abstraction. By
    standardization it then has no abstraction reduct.
    """
    if MUTATION == 'inert':
        return True
    r = wh_run(m)
    if r[0] == 'cycle':
        return True
    if r[0] == 'whnf':
        h, _ = spine(r[1])
        return isinstance(h, int) and h != x
    return False


def route(t, x):
    """Turns to an occurrence of x through binders and inert operators, or None.

    This is At of formal/FrontierResearch/Address.lean: both turns at an
    application need its operator to be inert.
    """
    if isinstance(t, int):
        return [] if t == x else None
    if len(t) == 1:
        r = route(t[0], x + 1)
        return None if r is None else ['body'] + r
    m, n = t
    if not inert(m, x):
        return None
    for turn, child in (('right', n), ('left', m)):
        r = route(child, x)
        if r is not None:
            return [turn] + r
    return None


def head_step(t):
    lams = 0
    while is_lam(t):
        t, lams = t[0], lams + 1
    s = wh_step(t)
    if s is None:
        return None
    return L.lam(lams, s)


def head_run(t, steps=STEPS, cap=CAP):
    """Head reduction: the reducts in order, and the head normal form or None."""
    seq, seen = [t], {t}
    for _ in range(steps):
        nxt = head_step(seq[-1])
        if nxt is None:
            return seq, seq[-1]
        if L.node(nxt) > cap or nxt in seen:
            break
        seen.add(nxt)
        seq.append(nxt)
    return seq, None


def nf_step(t):
    """One leftmost-outermost step, or None if t is normal."""
    if isinstance(t, int):
        return None
    if len(t) == 1:
        s = nf_step(t[0])
        return None if s is None else (s,)
    h, args = spine(t)
    if is_lam(h):
        return rebuild(L.inst(h[0], args[0]), args[1:])
    for i, a in enumerate(args):
        s = nf_step(a)
        if s is not None:
            return rebuild(h, args[:i] + [s] + args[i + 1:])
    return None


@cache
def normalize(t, steps=NF_STEPS, cap=NF_CAP):
    for _ in range(steps):
        s = nf_step(t)
        if s is None:
            return t
        if L.node(s) > cap:
            return None
        t = s
    return None


def reducts(t):
    """Every term obtained from t by contracting one redex."""
    if isinstance(t, int):
        return
    if len(t) == 1:
        for s in reducts(t[0]):
            yield (s,)
        return
    f, a = t
    if is_lam(f):
        yield L.inst(f[0], a)
    for s in reducts(f):
        yield (s, a)
    for s in reducts(a):
        yield (f, s)


# ------------------------------------------------------------------ the table

TABLE, SRC = {}, {}


def build_table():
    if TABLE:
        return
    for n in range(1, SIZE + 1):
        for t in L.normal(n, 0):
            f = L.as_indices(t)
            L.need(f not in TABLE)
            TABLE[f], SRC[f] = n, t


@cache
def table_verdict(u):
    """The verdict of a normal operator of size <= 13, as the audits give it."""
    tag = E.tag(SRC[u])
    if tag == 'constant' or tag.startswith('erase'):
        return ONE, tag
    if tag != '?':
        return INF, tag
    n = TABLE[u]
    if n <= 11:
        return INF, 'audit'
    if n == 12:
        v, w = 0, (0,)
        for _ in range(4):
            v, w = (u, v), (u, w)
        return (ONE, 'erase4') if L.meet(v, w) else (INF, 'audit')
    return None, 'census-13'


def transfer(f):
    """(round, verdict, tag, size) of the first normal operator on the path, or None."""
    for i, u in enumerate(L.path(f)):
        if u in TABLE:
            verdict, tag = table_verdict(u)
            return i, verdict, tag, TABLE[u]
    return None


# ------------------------------------------------------------------ direct tests

def t_lambda_i(f):
    if E.relevant(f):
        return 'lambdaI', INF, ''


def t_erase(f):
    u, v = 0, (0,)
    for k in range(1, 5):
        u, v = (f, u), (f, v)
        if L.meet(u, v):
            return f'erase{k}', ONE, ''


def t_nf(f):
    g = E.reduce(f)
    if g is not None and E.basic(g) in ('head', 'safe'):
        return 'nf-' + E.basic(g), INF, show(g)


def t_table(f):
    g = normalize(f)
    if g is not None and g in TABLE:
        verdict, tag = table_verdict(g)
        if verdict is not None:
            return 'table', verdict, f'{show(g)} [{tag}]'


def t_nf_path(f):
    g = normalize(f)
    if g is not None and is_lam(g) and T.protected(g[0]):
        return 'nf-path', INF, show(g)


def t_head(f):
    _, hnf = head_run(f)
    if hnf is None:
        return None
    t, lams = hnf, 0
    while is_lam(t):
        t, lams = t[0], lams + 1
    h, _ = spine(t)
    if lams and (h == lams - 1 or MUTATION == 'head'):
        return 'head', INF, show(hnf)


def t_zero(f):
    try:
        name, _ = T.divergent(f)
        return 'zero', INF, 'pattern ' + name
    except ValueError:
        pass


def t_cycle(f):
    r = wh_run(f)
    if r[0] == 'cycle':
        return 'cycle', INF, 'weak head cycle %s' % (r[1:],)


def t_route(f):
    seq, _ = head_run(f)
    g = normalize(f)
    for k, s in enumerate(seq + ([g] if g is not None else [])):
        if is_lam(s):
            r = route(s[0], 0)
            if r is not None:
                return 'route', INF, f'reduct {k}: {show(s)} via {r}'


_WIT = []


def t_wit(f):
    if not _WIT:
        W = _load('witness', HERE / 'witness.py')
        _WIT.extend([W, W.V.config([])])
    W, cfg = _WIT
    st, why, _ = W.certify(W.S.parse(show(f)), cfg)
    if st == 'WIT':
        return 'WIT', INF, why


# The two operators of the tag lemma (notes/redexes-13.md §5), with the shape
# of their grammar.
TAG = {
    '(λx.x x) (λx y z.x x y)': ('outer', 'F -> λy z.F y, so F X = λz.F X'),
    '(λx.x x) (λx y.x x (λz.y))': ('inner', 'F -> λy.F (λz.y), so F X = F (λz.X)'),
}


def t_tag(f):
    s = show(f)
    if s in TAG:
        return 'tag', INF, TAG[s][1]


PIPELINE = [t_lambda_i, t_erase, t_nf, t_table, t_nf_path, t_head, t_zero,
            t_cycle, t_route, t_wit, t_tag]
# The census of operator-twelve §2 stops after its first three tests. Every
# certificate is sound on its own, so the order only decides the labels.

# The INF tests that run on every transferred term with verdict ONE (--every).
# WIT, the tag lemma and the reviewed patterns of twelve.divergent are left out.
CROSS = [t_lambda_i, t_nf, t_nf_path, t_head, t_cycle, t_route]


def direct(f, every=False):
    found = []
    for test in PIPELINE:
        r = test(f)
        if r:
            found.append(r)
            if not every:
                break
    return found


# ------------------------------------------------------------------ census

EXPECTED = {
    'terms': 580_466,
    'normal': 138_606,
    'rounds': {1: 379_520, 2: 55_784, 3: 5_218, 4: 451, 5: 44, 6: 18, 7: 2, 8: 1},
    'direct': {'lambdaI': 109, 'erase1': 302, 'erase2': 1, 'nf-head': 299,
               'nf-safe': 50, 'table': 1, 'nf-path': 2, 'head': 17, 'zero': 16,
               'cycle': 11, 'route': 10, 'WIT': 2, 'tag': 2},
    'verdicts': {ONE: 172_469, INF: 269_391},
    'digest': 'f1ad5f9929c833affe3771c072e4d64b1586532893cdb1fb92dc98a9683a97ec',
}
ROUTINE = ('lambdaI', 'erase1', 'nf-head', 'nf-safe')   # the tests of operator-twelve §2


def census(listing=False):
    t0 = time.time()
    build_table()
    terms = L.raw(SIZE, 0)
    L.need(len(terms) == len(set(terms)))
    normal = [f for f in terms if E.normal(f)]
    L.need(set(normal) == {f for f, n in TABLE.items() if n == SIZE})
    rounds, via, certs, verdicts = Counter(), Counter(), Counter(), Counter()
    rows, hard = hashlib.sha256(), []
    for f in terms:
        L.need(L.node(f) == SIZE and not E.frees(f))
        if E.normal(f):
            continue
        hit = transfer(f)
        if hit is not None:
            i, verdict, tag, n = hit
            L.need(verdict is not None)
            rounds[i] += 1
            via[n, tag] += 1
        else:
            found = direct(f)
            if not found:
                raise ValueError(f'no certificate for {show(f)}')
            name, verdict, detail = found[0]
            L.need(parse(show(f)) == f)
            certs[name] += 1
            if name not in ROUTINE:
                hard.append((show(f), name, verdict, detail))
            elif listing:
                print(f'  {verdict}  {name:8} {show(f)}   [{detail}]')
        verdicts[verdict] += 1
        rows.update(f'{f!r} {verdict}\n'.encode())
    elapsed = time.time() - t0
    ok = True

    def check(name, got, want):
        nonlocal ok
        good = got == want
        ok &= good
        print(f'{"PASS" if good else "FAIL"}  {name}: {got}' + ('' if good else f' (expected {want})'))

    print(f'closed terms of size {SIZE}: {len(terms)}, normal {len(normal)}, '
          f'with redexes {len(terms) - len(normal)}  ({elapsed:.1f} s)')
    check('terms', len(terms), EXPECTED['terms'])
    check('normal', len(normal), EXPECTED['normal'])
    check('transfer rounds', dict(sorted(rounds.items())), EXPECTED['rounds'])
    print('      transfer targets by size and tag:')
    for n in sorted({n for n, _ in via}):
        print(f'        size {n:2}: ' + ', '.join(f'{tag} {c}' for (m, tag), c in sorted(via.items()) if m == n))
    check('direct certificates', dict(sorted(certs.items())), dict(sorted(EXPECTED['direct'].items())))
    check('verdicts', dict(sorted(verdicts.items())), dict(sorted(EXPECTED['verdicts'].items())))
    check('digest of all verdicts', rows.hexdigest(), EXPECTED['digest'])
    print(f'The {len(hard)} terms beyond the tests of operator-twelve §2:')
    for s, name, verdict, detail in hard:
        print(f'  {verdict}  {name:8} {s}   [{detail}]')
    print('PASS' if ok else 'FAIL')
    return 0 if ok else 1


# ------------------------------------------------------------------ consistency

def every(stop=False):
    """Run each test wherever it could contradict another certificate.

    Every test runs on every direct term, and every test in CROSS on every
    transferred term with verdict ONE. A conflict is a term with both verdicts.
    """
    build_table()
    conflicts, counts = [], Counter()
    for f in L.raw(SIZE, 0):
        if E.normal(f):
            continue
        hit = transfer(f)
        if hit is not None:
            if hit[1] != ONE:
                continue
            counts['transferred ONE'] += 1
            for test in CROSS:
                r = test(f)
                if r:
                    conflicts.append((show(f), f'transfer {hit[2]}', r))
                    if stop:
                        return conflicts, counts
            continue
        counts['direct'] += 1
        found = direct(f, every=True)
        if len({v for _, v, _ in found}) > 1:
            conflicts.append((show(f), 'direct', found))
            if stop:
                return conflicts, counts
    return conflicts, counts


def consistency():
    t0 = time.time()
    conflicts, counts = every()
    good = not conflicts and counts == {'transferred ONE': 172_166, 'direct': 822}
    print(f'{"PASS" if good else "FAIL"}  every test on {counts["direct"]} direct terms and '
          f'{len(CROSS)} INF tests on {counts["transferred ONE"]} transferred terms with verdict ONE: '
          f'{len(conflicts)} conflicts  ({time.time() - t0:.1f} s)')
    for c in conflicts[:20]:
        print('      CONFLICT', c)
    print('PASS' if good else 'FAIL')
    return 0 if good else 1


def controls():
    """Each wrong test must produce a conflict in the consistency run."""
    global MUTATION
    ok = True
    for m, what in (('inert', 'every operator counts as inert'),
                    ('head', 'any head normal form counts as a first head'),
                    ('cycle', 'a repeated head counts as a cycle')):
        MUTATION = m
        conflicts, _ = every(stop=True)
        MUTATION = None
        good = bool(conflicts)
        ok &= good
        print(f'{"PASS" if good else "FAIL"}  mutation {m} ({what}): '
              + (f'caught, e.g. {conflicts[0][0]} [{conflicts[0][1]}]' if good else 'NOT caught'))
    print('PASS' if ok else 'FAIL')
    return 0 if ok else 1


# ------------------------------------------------------------------ the tag lemma
# For F = δB, the reducts of D D p, D = λd q.F (d d q), lie in a grammar G(p)
# whose members all contain p and no Ω (notes/redexes-13.md §5). The check
# tests the grammar: D D p is a member, every reduct that a bounded search finds
# is a member, and every one-step reduct of a random member is a member.

OMEGA = (((0, 0),), ((0, 0),))


def has_omega(t):
    return t == OMEGA or (isinstance(t, tuple) and any(has_omega(u) for u in t))


def tag_start(F):
    """D D p with D = λd q.F (d d q); p is the free variable 0."""
    D = L.lam(2, (F, ((1, 1), 0)))
    return ((D, D), 0)


def grammar(F, shape):
    """Recognizer and random generator of G(v) for F = δB.

      shape 'outer':  T(M) ::= R M | λz.T(M)          (B = λx y z.x x y)
      shape 'inner':  T(M) ::= R (λz1..zk.M), k >= 0   (B = λx y.x x (λz.y))
      R    ::= F | B B | λy.T(y)
      D    ::= λd q.T(d d q)
      G(v) ::= D D' v | (λq.C[G(q)]) v | C[G(v)]

    where C[X] is T(M) with X in the place of M.
    """
    B = F[1]
    BB = (B, B)
    DDQ = ((1, 1), 0)

    def ctx(t, pred, s=0):
        """t = C[X] with pred(X, s), s the binders of C above X."""
        if shape == 'outer':
            if is_app(t) and in_R(t[0]) and pred(t[1], s):
                return True
            return is_lam(t) and ctx(t[0], pred, s + 1)
        if not (is_app(t) and in_R(t[0])):
            return False
        a = t[1]
        while not pred(a, s):
            if not is_lam(a):
                return False
            a, s = a[0], s + 1
        return True

    @cache
    def in_R(t):
        if t == F or t == BB:
            return True
        return MUTATION != 'grammar' and is_lam(t) and ctx(t[0], lambda a, s: a == s)

    @cache
    def in_D(t):
        return is_lam(t) and is_lam(t[0]) and ctx(t[0][0], lambda a, s: a == L.shift(DDQ, s))

    @cache
    def in_G(t, v):
        if is_app(t) and t[1] == v:
            h = t[0]
            if is_app(h) and in_D(h[0]) and in_D(h[1]):
                return True
            if is_lam(h) and ctx(h[0], lambda a, s: in_G(a, s)):
                return True
        return ctx(t, lambda a, s: in_G(a, v + s))

    def gen_R(rng, b):
        r = rng.randrange(3 if b > 0 and MUTATION != 'grammar' else 2)
        return (F, BB, None)[r] or (gen_C(rng, b - 1, lambda s: s),)

    def gen_C(rng, b, fill):
        k = rng.choice((0, 0, 1, 2))
        R = gen_R(rng, b)
        return L.lam(k, (R, fill(k))) if shape == 'outer' else (R, L.lam(k, fill(k)))

    def gen_D(rng, b):
        return L.lam(2, gen_C(rng, b, lambda s: L.shift(DDQ, s)))

    def gen_G(rng, b, v):
        r = rng.randrange(3) if b > 0 else 0
        if r == 0:
            return ((gen_D(rng, b - 1), gen_D(rng, b - 1)), v)
        if r == 1:
            return ((gen_C(rng, b - 1, lambda s: gen_G(rng, b - 1, s)),), v)
        return gen_C(rng, b - 1, lambda s: gen_G(rng, b - 1, v + s))

    return in_G, gen_G


def bounded_reducts(start, cap=100, limit=100_000):
    """Reducts of start of at most cap nodes, breadth first, until limit is passed."""
    seen, frontier = {start}, [start]
    while frontier and len(seen) < limit:
        nxt = []
        for t in frontier:
            for u in reducts(t):
                if u not in seen and L.node(u) <= cap:
                    seen.add(u)
                    nxt.append(u)
        frontier = nxt
    return seen


def tag_check(s, shape, other, search=True, samples=2000, budget=4, seed=168):
    """Failures of the grammar of s; other is the start of the other grammar."""
    F = parse(s)
    in_G, gen_G = grammar(F, shape)
    good = lambda t: in_G(t, 0) and 0 in E.frees(t) and not has_omega(t)   # noqa: E731
    fails, info = [], {}
    if not good(tag_start(F)):
        fails.append(('start', tag_start(F)))
    if in_G(other, 0):
        fails.append(('accepts the other start', other))
    if search:
        seen = bounded_reducts(tag_start(F))
        info['reducts'] = len(seen)
        fails += [('reduct', t) for t in seen if not good(t)]
    rng = random.Random(seed)
    info['steps'] = 0
    for _ in range(samples):
        g = gen_G(rng, budget, 0)
        if not good(g):
            fails.append(('member', g))
            continue
        for u in reducts(g):
            info['steps'] += 1
            if not good(u):
                fails.append(('closure', g, u))
    return fails, info


NEED_CONTROLS = [
    'λx.(λy z.z) (x x)',               # one class: F z = F I
    'λx y.(λz.z z) (y (x (λz.y)))',    # one class: F² is constant
]


def tags():
    global MUTATION
    ok = True
    names = list(TAG)
    starts = [tag_start(parse(s)) for s in names]
    for i, s in enumerate(names):
        t0 = time.time()
        fails, info = tag_check(s, TAG[s][0], starts[1 - i])
        good = not fails
        ok &= good
        print(f'{"PASS" if good else "FAIL"}  {s}: D D p is in G(p), so are the {info["reducts"]} '
              f'reducts that a search through at most 100 nodes finds and the {info["steps"]} one-step '
              f'reducts of 2000 random members; all contain p and no Ω; the other start is rejected  '
              f'({time.time() - t0:.1f} s)')
        for f in fails[:5]:
            print('      ', f[0], show(f[-1], 1))
    for i, s in enumerate(names):
        MUTATION = 'grammar'
        fails, _ = tag_check(s, TAG[s][0], starts[1 - i], search=False)
        MUTATION = None
        good = bool(fails)
        ok &= good
        print(f'{"PASS" if good else "FAIL"}  control: without λy.T(y) in R the grammar of {s} '
              + ('is not closed' if good else 'still passes'))
    for s in NEED_CONTROLS:
        lost = [t for t in bounded_reducts(tag_start(parse(s))) if 0 not in E.frees(t)]
        good = bool(lost)
        ok &= good
        print(f'{"PASS" if good else "FAIL"}  control {s}: '
              + (f'a reduct of D D p without p, e.g. {show(min(lost, key=L.node), 1)}' if good else 'p never lost'))
    print('PASS' if ok else 'FAIL')
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--every', action='store_true', help='every test where it could contradict')
    ap.add_argument('--controls', action='store_true', help='each mutation must be caught')
    ap.add_argument('--tags', action='store_true', help='the grammars of the tag lemma')
    ap.add_argument('--list', action='store_true', help='also print the routine terms')
    a = ap.parse_args()
    if a.every:
        return consistency()
    if a.controls:
        return controls()
    if a.tags:
        return tags()
    return census(a.list)


if __name__ == '__main__':
    sys.exit(main())
