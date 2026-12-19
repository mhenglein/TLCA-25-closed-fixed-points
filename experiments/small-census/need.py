#!/usr/bin/env python3
"""NEED, the need of z by induction on the iterate (issue #165).

The injection of notes/unreadable-cycles.md §3, with H = I, has two hypotheses
for a closed target G:
  (a) every reduct of G^n z keeps z, for every n >= 1 (the need of z);
  (b) no literal mixed call, which holds if no operand of a reduct is closed.
BT (bindtime.py) proves (b). For some operators it proves (b) only with
--assume-need, which takes every instance of the label (1, {0}) to keep z.
Every such instance is a reduct of some G^k z, so (a) discharges that
assumption. A proof of (a) together with BT under need is a certificate of
countably infinitely many closed beta-fixed classes: route NEED.

NEED proves (a) for G_k = G^k w, with w a fresh variable, by induction on k.
In the induction step the inner iterate G_(k-1) is an opaque variable g, and
G_k = G g. A certificate is a finite set of claims (P, c). P is a term whose
free variables are g and inert variables, which no step ever substitutes. c is
  N   every reduct of P[g := G_k] has w free, for every k >= 0;
  H   P[g := G_k] reduces to a head normal form with the head w, for every k.
H implies N, and H is kept when the term is applied to arguments. The
certificate contains (G g, N), which is (a). Each claim needs
  base   c for P[g := w];
  step   c for P[g := G g], from the claims of the certificate for g.
Both are shown by a derivation: head-normalise the term, with g opaque.
  - At the head w the derivation ends.
  - At an inert head v, N follows from N for one argument, because every
    reduct is v applied to reducts of the arguments. H fails there.
  - At the head g the derivation ends in a leaf: the claim H for g applied to
    a prefix of the arguments, or for N also the claim N for the whole term.
A leaf is matched up to renaming of inert variables. The proof that this is
sound is in notes/need-of-z.md. A miss is unknown.

NEED cannot show need when the iterates contain an unsolvable term whose
spine keeps w, as for λx y.y (x (λz u.y)) (x x). notes/need-of-z.md §5 proves
that case by hand; --hand checks its head reductions.

Usage:
  python3 need.py                           known cases and one-class controls
  python3 need.py --operator 'λx y.…' [--explain]
                                            one operator; with --explain the
                                            certificate: each claim, its base
                                            and its step
  python3 need.py --mutations               every deliberate bug is caught by a
                                            control, except the four that certify
                                            no operator with one class through
                                            size 13
  python3 need.py --search --sizes 1-13 --verdicts V... [--only MUTATION]
                                            for each mutation, the first operator
                                            with one class that it certifies; and
                                            the operators with one class on which
                                            BT passes under need, with how many
                                            have a reduct of some G^n w (n <= 5)
                                            without w
  python3 need.py --replay [--operator 'λx y.…' | --crosscheck OUT...]
                                            each claim of each certificate on
                                            actual iterates G_k, k <= 4, and the
                                            search of loses() for a reduct of
                                            G^n w without w, n <= 5; for the
                                            known cases, one operator, or every
                                            NEED line of a run
  python3 need.py --hand                    the head reductions of the hand
                                            proof in notes/need-of-z.md §5
  python3 need.py --sizes 1-13 --out FILE [--shard i/n]
  python3 need.py --crosscheck OUT... --verdicts V... [--open FILE --still-open OUT]
"""

import importlib.util
import pathlib
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


B = _load('bindtime', HERE / 'bindtime.py')
W, V, S, C = B.W, B.V, B.S, B.C

MUTATION = None
G_, W_ = 1000, 1001          # top-level de Bruijn indices of g and w
FUEL, CAP = 300, 500         # head reduction: steps and term size
MAX_CLAIMS = 10              # claims in one certificate
MAX_NEST = 6                 # inert heads passed in one derivation
MAX_PATTERN = 150            # size of the term of a claim
MAX_OPTIONS = 60             # derivations tried for one step


# ------------------------------------------------------------------ terms

def app(h, args):
    for a in args:
        h = ('a', h, a)
    return h


def hnf(t, fuel=FUEL, cap=CAP):
    r = C.head_normalize(t, fuel, cap)
    return None if r is None or r == C.LOOP else r


def canon(t, depth):
    """The subterm t, found under `depth` binders, as the term of a claim: g and
    w stay, and every other free variable becomes an inert variable 0, 1, ...
    in order of first occurrence."""
    names = {}

    def go(t, b):
        tag = t[0]
        if tag == 'v':
            i = t[1]
            if i < b:
                return t
            j = i - b
            if j >= depth:
                k = j - depth
                if k in (G_, W_):
                    return ('v', k + b)
                key = ('free', k)
            else:
                key = ('bound', j)
            if key not in names:
                names[key] = len(names)
            return ('v', names[key] + b)
        if tag == 'l':
            return ('l', go(t[1], b + 1))
        return ('a', go(t[1], b), go(t[2], b))

    return go(t, 0)


def leaf(head, args, d):
    """The term of a leaf: head g applied to args, each argument normalised
    within a bound (a claim holds for a term if and only if it holds for a
    reduct, since g is a variable), then made canonical."""
    tidy = []
    for a in args:
        n = C.normalize(a, 200, 300)
        tidy.append(a if n is None else n)
    return canon(app(head, tidy), d)


def head_kind(i, d):
    if i < d:
        return 'inert'
    k = i - d
    return 'w' if k == W_ else 'g' if k == G_ else 'inert'


def show(t):
    """Named form: g, w, inert variables α β …, bound variables x y z …"""
    bound = 'xyzuvabcdefhijklmnopqrst'
    inert = 'αβγδεζηθικ'

    def nm(i, ctx):
        if i < len(ctx):
            return ctx[-1 - i]
        k = i - len(ctx)
        return 'g' if k == G_ else 'w' if k == W_ else inert[k] if k < len(inert) else f'#{k}'

    def go(t, ctx):
        if t[0] == 'v':
            return nm(t[1], ctx)
        if t[0] == 'l':
            vs = []
            while t[0] == 'l':
                n = bound[len(ctx) % len(bound)] + ('' if len(ctx) < len(bound) else str(len(ctx)))
                vs.append(n)
                ctx = ctx + [n]
                t = t[1]
            return 'λ' + ' '.join(vs) + '.' + go(t, ctx)
        f, a = t[1], t[2]
        fs = go(f, ctx)
        if f[0] == 'l':
            fs = '(' + fs + ')'
        s = go(a, ctx)
        if a[0] != 'v':
            s = '(' + s + ')'
        return fs + ' ' + s

    return go(t, [])


# ------------------------------------------------------------------ derivations

def derive(t, depth, goal, nest=0):
    """The derivations of goal ('N' or 'H') for t, a subterm under `depth`
    binders. Each is a tuple of leaf claims (term, claim); () if it ends at w."""
    h = hnf(t)
    if h is None:
        return
    lams, head, args = C.spine(h)
    d = depth + lams
    kind = head_kind(head[1], d)
    if kind == 'w':
        yield ()
        return
    if kind == 'g' and MUTATION != 'g-inert':
        for j in range(len(args) + 1):
            P = leaf(head, args[:j], d)
            if C.size(P) <= MAX_PATTERN:
                yield ((P, 'H'),)
        if goal == 'N' or MUTATION == 'h-from-n':
            for j in (range(len(args) + 1) if MUTATION == 'n-prefix' else [len(args)]):
                P = leaf(head, args[:j], d)
                if C.size(P) <= MAX_PATTERN:
                    yield ((P, 'N'),)
        if MUTATION != 'g-args':
            return
    if (goal == 'N' or MUTATION == 'h-inert') and nest < MAX_NEST:
        for a in args:
            yield from derive(a, d, goal, nest + 1)


def certificate(G):
    """A certificate for the need of w in every G^n w (n >= 1): a dict from each
    claim (term, 'N' or 'H') to the leaves of its step, or None."""
    root = (canon(('a', G, ('v', G_)), 0), 'N')
    step_r = ('v', G_) if MUTATION == 'no-unfold' else ('a', G, ('v', G_))
    bases, steps = {}, {}

    def base(claim):
        if claim not in bases:
            P, c = claim
            t = C.subst(P, G_, ('v', W_))
            bases[claim] = any(d == () for d in derive(t, 0, c))
        return bases[claim]

    def options(claim):
        if claim not in steps:
            P, c = claim
            t = C.subst(P, G_, step_r)
            seen, opts = set(), []
            for leaves in derive(t, 0, c):
                key = frozenset(leaves)
                if key not in seen:
                    seen.add(key)
                    opts.append(leaves)
                if len(opts) >= MAX_OPTIONS:
                    break
            steps[claim] = opts
        return steps[claim]

    def holds(leaf, done):
        P, c = leaf
        return (leaf in done or (c == 'N' and (P, 'H') in done)
                or (MUTATION == 'h-as-n' and c == 'H' and (P, 'N') in done))

    def solve(done, todo):
        todo = [x for x in todo if not holds(x, done)]
        if not todo:
            return done
        claim = todo[0]
        if len(done) >= MAX_CLAIMS:
            return None
        if MUTATION != 'no-base' and not base(claim):
            return None
        trial = dict(done)
        trial[claim] = ()
        ranked = sorted(options(claim), key=lambda ls: (
            sum(not holds(l, trial) for l in ls), sum(C.size(l[0]) for l in ls)))
        for leaves in ranked:
            nxt = dict(done)
            nxt[claim] = leaves
            r = solve(nxt, todo[1:] + [l for l in leaves if not holds(l, nxt)])
            if r is not None:
                return r
        return None

    return solve({}, [root])


def explain(G, cert):
    """Lines describing a certificate."""
    out = []
    for (P, c), leaves in cert.items():
        out.append(f'claim {c}: {show(P)}')
        b = hnf(C.subst(P, G_, ('v', W_)))
        out.append(f'   base: {show(P)} [g := w] has the head normal form {show(b)}')
        s = hnf(C.subst(P, G_, ('a', G, ('v', G_))))
        out.append(f'   step: {show(P)} [g := G g] has the head normal form {show(s)}')
        for L, lc in leaves:
            out.append(f'         leaf {lc}: {show(L)}')
    return out


# ------------------------------------------------------------------ the route

def certify(F, cfg):
    """(status, route, detail) for closed F."""
    st, why, detail = B.certify(F, cfg)
    if st != '-':
        return st, why, detail
    note = ''
    for path, G in W.targets(F, cfg):
        if B.bt(G, assume_need=True) is not None:
            continue
        cert = certificate(G)
        if cert is not None:
            return 'NEED', path, cert
        note = f'; NEED {path}: BT passes under need, need not shown'
    return '-', why + note, None


# ------------------------------------------------------------------ checks

def iterate(G, n, base=('v', W_)):
    t = base
    for _ in range(n):
        t = ('a', G, t)
    return t


def one_step_reducts(t):
    if t[0] == 'v':
        return []
    if t[0] == 'l':
        return [('l', r) for r in one_step_reducts(t[1])]
    out = [C.beta(t[1][1], t[2])] if t[1][0] == 'l' else []
    out += [('a', r, t[2]) for r in one_step_reducts(t[1])]
    out += [('a', t[1], r) for r in one_step_reducts(t[2])]
    return out


def loses(G, n_max=5, limit=3000, cap=120):
    """(n, reduct) with a reduct of G^n w (n <= n_max) without w, or None. A
    normal form of G^n w decides n: every reduct reduces to it. Without one
    found, the reducts are searched breadth first within the bounds."""
    for n in range(1, n_max + 1):
        start = iterate(G, n)
        nf = C.normalize(start, 5000, 5000)
        if nf is not None:
            if not C.free_in(nf, W_):
                return n, nf
            continue
        seen, frontier = {start}, [start]
        while frontier and len(seen) < limit:
            nxt = []
            for t in frontier:
                for r in one_step_reducts(t):
                    if r in seen or C.size(r) > cap:
                        continue
                    if not C.free_in(r, W_):
                        return n, r
                    seen.add(r)
                    nxt.append(r)
            frontier = nxt
    return None


REPLAY_NEST = 200            # inert heads passed by the replay of one claim


def concrete(t, goal, depth=0, nest=0, fuel=4000, cap=6000):
    """PASS if goal holds for the concrete term t, SKIP if that is not decided
    within the bounds (no head normal form found, or REPLAY_NEST inert heads
    passed), else FAIL. With the head normal form λx….v M…: H holds if and
    only if v is w; N holds if and only if v is w or N holds for some M."""
    h = hnf(t, fuel, cap)
    if h is None:
        return 'SKIP'
    lams, head, args = C.spine(h)
    d = depth + lams
    if head_kind(head[1], d) == 'w':
        return 'PASS'
    if goal == 'H':
        return 'FAIL'
    if nest >= REPLAY_NEST:
        return 'SKIP'
    skipped = False
    for a in args:
        r = concrete(a, 'N', d, nest + 1, fuel, cap)
        if r == 'PASS':
            return 'PASS'
        skipped |= r == 'SKIP'
    return 'SKIP' if skipped else 'FAIL'


def replay(G, cert, k_max=4):
    """Counts of PASS, SKIP and FAIL for every claim on G_k, k <= k_max, and the
    result of the search for a reduct without w."""
    counts = {'PASS': 0, 'SKIP': 0, 'FAIL': 0}
    for P, c in cert:
        for k in range(k_max + 1):
            counts[concrete(C.subst(P, G_, iterate(G, k)), c)] += 1
    return counts, loses(G)


# Operators that NEED settles with BT under need (issue #165), operators it
# must leave, and the earlier routes, which come first.
KNOWN = [
    ('λx y z.y y (x (x (λu.y)))', 'NEED'),
    ('λx y z.y z (x (x (λu.y)))', 'NEED'),
    ('λx y.y y (x (λz.x (λu.y)))', 'NEED'),
    ('λx y.y (x (λz.x)) (x (λz.y))', 'NEED'),
    ('λx y.y (x x) (λz.x (λu.y))', 'NEED'),
    ('λx y.y (λz.x x) (x (λz.y))', 'NEED'),
    ('λx y.y (x (λz u.y)) (x x)', '-'),         # need by hand, notes/need-of-z.md §5
    ('λx y z.y (λu.y) (x (x z))', '-'),         # BT fails even under need
    ('λx y z.y y (x (x (λu.z)))', '-'),         # BT fails even under need
    ('λx y z.y x (x (x (λu.y)))', 'BT'),
    ('λx y z.y (x (x (z (λu.y))))', 'WIT'),
    ('λx y.x', 'INJ'),
]

# Operators with exactly one class. Each must get no certificate, and the power
# of F that loses its input must be found (selfcall.one_class). The first eleven
# are the controls of bindtime.py; the last is the smallest operator with one
# class that a mutated NEED certifies and that is not among them (found by
# --search, see --mutations).
CONTROLS = B.CONTROLS + [
    'λx y z.y (x (z (λu.y)) x)',    # first for g-args
]

# Deliberate bugs. --search finds, for each, the first operator with one class
# that the mutated NEED certifies with BT under need:
#   n-prefix   N of g applied to a proper prefix of its arguments gives N of the
#              term: λx y.y y (x (λz.y)), a control of witness.py;
#   h-inert    H passes an inert head like N: the same control;
#   g-args     at the head g, N also follows from N of an argument, as if
#              G_(k-1) kept its arguments: λx y z.y (x (z (λu.y)) x), new;
#   no-unfold  the step is checked for P itself instead of P[g := G g]:
#              λx y.y (x (λz.y)), a control of selfvac.py.
# Four mutations certify no operator with one class through size 13, but the
# proof needs each rule they drop (notes/need-of-z.md §4):
#   g-inert    the head g is passed like an inert head, without leaves;
#   h-as-n     a leaf H is met by the claim N;
#   h-from-n   at the head g, the claim N of the whole term also gives H;
#   no-base    the base is not checked. A claim other than the root has the
#              head g, so its base has the head w. The base of the root fails
#              only if G ignores its argument, and then the step fails too.
MUTATIONS = ['n-prefix', 'h-inert', 'g-args', 'no-unfold']
NO_CONTROL = ['g-inert', 'h-as-n', 'h-from-n', 'no-base']


def known_cases(cfg, quiet=False):
    """The known cases with a wrong route, and the controls that fail."""
    wrong, failed = [], []
    for term, want in KNOWN:
        st, why, _ = certify(S.parse(term), cfg)
        if not quiet:
            print(f'{"PASS" if st == want else "FAIL"}  {want:5} {st:5} {term}  [{why}]')
        if st != want:
            wrong.append(term)
    for term in CONTROLS:
        F = S.parse(term)
        st, why, _ = certify(F, cfg)
        k = S.one_class(F)
        ok = st == '-' and k is not None
        if not quiet:
            print(f'{"PASS" if ok else "FAIL"}  control {st:5} power {k} {term}')
        if not ok:
            failed.append(term)
    return wrong, failed


def mutation_tests(cfg):
    global MUTATION
    missed = []
    for m in MUTATIONS + NO_CONTROL:
        MUTATION = m
        try:
            wrong, failed = known_cases(cfg, quiet=True)
        finally:
            MUTATION = None
        if failed:
            print(f'caught  {m}  by control {failed[0]}')
        elif m in NO_CONTROL:
            print(f'no control  {m}  (known cases with another route: {len(wrong)})')
        else:
            print(f'MISSED  {m}')
            missed.append(m)
    print('PASS' if not missed else 'FAIL')
    return 1 if missed else 0


def search_controls(cfg, verdicts, sizes, only=None):
    """For each mutation, the first operator with one class, in order of size,
    that the mutated NEED certifies with BT under need. Also the number of
    operators with one class on which BT passes under need, and for how many of
    them a reduct without w is found (the theory says need fails for all)."""
    global MUTATION
    a, b = map(int, sizes.split('-'))
    ones = []
    for path in verdicts:
        for line in open(path):
            n, status, _, term = line.rstrip('\n').split('\t')
            if status == 'ONE' and a <= int(n) <= b:
                ones.append((int(n), term))
    ones.sort()
    cands = []                                     # (n, term, targets passing BT under need)
    for n, term in ones:
        gs = [G for _, G in W.targets(S.parse(term), cfg) if B.bt(G, assume_need=True) is None]
        if gs:
            cands.append((n, term, gs))
    lost = sum(all(loses(G) is not None for G in gs) for _, _, gs in cands)
    print(f'{len(ones)} operators with one class; BT passes under need on {len(cands)}; '
          f'on all such targets a reduct without w is found for {lost}', flush=True)
    for m in ([only] if only else MUTATIONS + NO_CONTROL):
        MUTATION = m
        try:
            hit = next((term for _, term, gs in cands if any(certificate(G) for G in gs)), None)
        finally:
            MUTATION = None
        print(m, hit, flush=True)
    wrong = [term for _, term, gs in cands if any(certificate(G) for G in gs)]
    print(f'unmutated NEED certifies {len(wrong)} of them' + (f', e.g. {wrong[0]}' if wrong else ''))
    return 1 if wrong else 0


def replay_all(cfg, terms):
    bad = 0
    total = {'PASS': 0, 'SKIP': 0, 'FAIL': 0}
    for term in terms:
        F = S.parse(term)
        for path, G in W.targets(F, cfg):
            cert = certificate(G)
            if cert is None:
                continue
            counts, lost = replay(G, cert)
            for k, v in counts.items():
                total[k] += v
            ok = counts['FAIL'] == 0 and lost is None
            bad += not ok
            print(f'{"PASS" if ok else "FAIL"}  {term} ({path}): {len(cert)} claims, '
                  f'{counts["PASS"]} pass, {counts["SKIP"]} skipped, {counts["FAIL"]} fail; '
                  f'{"no reduct without w" if lost is None else "LOSES w at n = %d" % lost[0]}')
    print(f'claims on iterates: {total["PASS"]} pass, {total["SKIP"]} skipped, {total["FAIL"]} fail')
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


def hand_check():
    """The head reductions used in notes/need-of-z.md §5 for
    F = λx y.y (x (λz u.y)) (x x), with g, h, X and the Z as opaque variables."""
    F = S.parse('λx y.y (x (λz u.y)) (x x)')
    g, h, X, Z1, Z2 = (('v', 900 + i) for i in range(5))
    lam2 = lambda t: ('l', ('l', C.shift(t, 2)))           # λz u.t, z and u fresh

    def path(t, n):
        out = [t]
        for _ in range(n):
            t = C.head_step(t)
            out.append(t)
        return out

    def is_app(t):
        return t[0] == 'a'

    Bg = ('l', app(('v', 0), [('a', C.shift(g, 1), lam2(('v', 0))),
                               ('a', C.shift(g, 1), C.shift(g, 1))]))
    checks = []
    # (1) F g reduces in one head step to B(g) = λy.y (g (λz u.y)) (g g)
    checks.append(('F g ->h B(g)', path(('a', F, g), 1)[-1] == Bg))
    # (2) B(g) X Z1 reduces in one head step to X (g (λz u.X)) (g g) Z1
    want = app(X, [('a', g, lam2(X)), ('a', g, g), Z1])
    checks.append(('B(g) X Z ->h X (g (λz u.X)) (g g) Z', path(app(Bg, [X, Z1]), 1)[-1] == want))
    # (3) (F h) (λz u.X) Z1 Z2 reaches X Z1 Z2 in four head steps through applications
    p = path(app(('a', F, h), [lam2(X), Z1, Z2]), 4)
    checks.append(('(F h) (λz u.X) Z Z′ ->h⁴ X Z Z′, all applications',
                   p[-1] == app(X, [Z1, Z2]) and all(map(is_app, p))))
    # (4) D(1) = (F w) (F w) has a head normal form with the head w
    d1 = hnf(('a', ('a', F, ('v', W_)), ('a', F, ('v', W_))))
    checks.append(('(F w) (F w) has the head w', d1 is not None and C.spine(d1)[1] == ('v', W_)))
    # (5) F w has the head normal form λy.y (w (λz u.y)) (w w)
    f1 = hnf(('a', F, ('v', W_)))
    checks.append(('F w ->h λy.y (w (λz u.y)) (w w)', f1 is not None and C.subst(Bg, 900, ('v', W_)) == f1))
    for name, ok in checks:
        print(f'{"PASS" if ok else "FAIL"}  {name}')
    bad = [n for n, ok in checks if not ok]
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


# ------------------------------------------------------------------ runs

def run_sizes(cfg):
    a, b = map(int, cfg.sizes.split('-'))
    shard, shards = map(int, cfg.shard.split('/'))
    out = open(cfg.out, 'w', buffering=1) if cfg.out else sys.stdout
    counts = {}
    t0 = time.time()
    for n in range(a, b + 1):
        for idx, F in enumerate(C.normals(n, 0)):
            if idx % shards != shard:
                continue
            st, why, _ = certify(F, cfg)
            counts[(n, st)] = counts.get((n, st), 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{C.show(F)}\n')
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')
    return 0


def main():
    argv = sys.argv[1:]
    flags = {'--search', '--explain', '--replay', '--hand'}
    only = None
    if '--only' in argv:
        i = argv.index('--only')
        only = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    cfg = V.config([a for a in argv if a not in flags])
    sys.setrecursionlimit(100_000)
    if '--hand' in argv:
        return hand_check()
    if '--search' in argv:
        return search_controls(cfg, cfg.verdicts, cfg.sizes, only)
    if '--replay' in argv:
        if cfg.crosscheck:                         # --replay --crosscheck OUT...: every NEED line
            terms = [line.rstrip('\n').split('\t')[3] for path in cfg.crosscheck
                     for line in open(path) if line.split('\t')[1] == 'NEED']
        else:
            terms = [cfg.operator] if cfg.operator else [t for t, want in KNOWN if want == 'NEED']
        return replay_all(cfg, terms)
    if cfg.crosscheck is not None:
        return V.crosscheck(cfg)
    if cfg.sizes:
        return run_sizes(cfg)
    if cfg.mutations:
        return mutation_tests(cfg)
    if cfg.operator:
        F = S.parse(cfg.operator)
        st, why, cert = certify(F, cfg)
        print(st, why)
        if '--explain' in argv:
            for path, G in W.targets(F, cfg):
                c = certificate(G)
                print(f'{path}: {C.show(G)}: BT under need '
                      f'{B.bt(G, assume_need=True) or "passes"}; '
                      f'need {"certified" if c else "not shown"}')
                for line in explain(G, c) if c else []:
                    print('   ' + line)
        return 0
    wrong, failed = known_cases(cfg)
    bad = wrong + failed
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
