#!/usr/bin/env python3
"""Self-call certificate for closed β-normal operators (issue #158).

T-SELF (notes/small-census.md §3) applies to F = λx.U when every occurrence of
x in U lies in a call x M with one and the same first argument M, and x is the
only free variable of M. Write U = B[a := x M] and G = λa.T with
T = B (M[x := B]). F and G have the same number of fixed classes. The census
normalizes G and gives up when G has no normal form. Here G is kept as it is,
and the certificate takes one of two routes. notes/divergent-selfcalls.md has
the proof.

C002  G has a head normal form λa y⃗.a N⃗. By C002, G and so F have
      infinitely many fixed classes.

ZERO  A round is one weak head step followed by normalizing, where a normal
      form is found within the bounds, each argument of the spine. Rounds
      take T to a term H A⃗, and one or more rounds take H to H Y⃗. Then every
      value of G is a zero, a term without an abstraction reduct, and every
      argument in Y⃗ A⃗ can be read off G V by splitting applications whose
      operator is a zero. From one of these readings, at most four moves lead
      to a term R. A move opens an abstraction that weak head steps reach, or
      takes an argument of a local variable that weak head steps bring to the
      head. Rounds take R[a := Ω] to a term with such a loop, while weak head
      steps take R[a := K(K(I))] to an abstraction. So the outputs G Ω and
      G K(K(I)) answer a test of notes/one-zero-anchor.md §1 differently, and
      G and F have infinitely many fixed classes.

Usage:
  python3 experiments/small-census/selfcall.py
      certify the eight operators of reviews/passive-shapes-12.md with a
      divergent self-call and five further known cases, and check that the
      controls, each with one fixed class, get no certificate; PASS or FAIL
  python3 experiments/small-census/selfcall.py --operator 'λx y.y y (x x) (λz.y)'
      print the certificate of one operator
  python3 experiments/small-census/selfcall.py --sizes 1-13 --shard 0/10 --out FILE
      run every closed normal operator of these sizes; one line per operator
  python3 experiments/small-census/selfcall.py --crosscheck OUT... --verdicts V...
      compare the lines with census verdicts (census.py --verdicts); add
      --open FILE --still-open OUT to count the certificates among the
      operators listed in FILE and write the others to OUT
  python3 experiments/small-census/selfcall.py --mutations
      run four deliberate bugs; PASS if a control or a known case catches each
"""
import argparse
import importlib.util
import pathlib
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f'{name}.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


C = _load('census')
parse = _load('template').parse
sys.setrecursionlimit(100_000)

# Deliberate bugs for --mutations; None in normal runs.
MUTATION = None

# Terms are census.py de Bruijn tuples: ('v', i), ('l', body), ('a', fun, arg).
OMEGA = ('a', ('l', ('a', ('v', 0), ('v', 0))), ('l', ('a', ('v', 0), ('v', 0))))
KKI = ('l', ('l', ('l', ('v', 0))))          # K(K(I)) = λu v w.w


def show(t, free=('a',)):
    """Named form of t, whose free variables, innermost last, are named by free."""
    names = 'yzuvwbcdefghijklmnopqrst'

    def name(depth):
        return names[depth % len(names)] + ('' if depth < len(names) else str(depth))

    def go(t, ctx):
        if t[0] == 'v':
            i = t[1]
            return ctx[-1 - i] if i < len(ctx) else f'#{i - len(ctx)}'
        if t[0] == 'l':
            vs = []
            while t[0] == 'l':
                vs.append(name(len(ctx) - len(free)))
                ctx = ctx + [vs[-1]]
                t = t[1]
            return 'λ' + ' '.join(vs) + '.' + go(t, ctx)
        f, x = t[1], t[2]
        fs = go(f, ctx)
        if f[0] == 'l':
            fs = '(' + fs + ')'
        xs = go(x, ctx)
        if x[0] != 'v':
            xs = '(' + xs + ')'
        return fs + ' ' + xs

    return go(t, list(free))


# ------------------------------------------------------------------ T-SELF

def targets(F):
    """The terms G = λa.B (M[x := B]) of T-SELF as census.self_call forms them,
    before it normalizes: one for each first argument M whose calls contain
    every occurrence of x."""
    if F[0] != 'l' or not C.free_in(F[1], 0):
        return []
    U = F[1]
    firsts = []

    def collect(t, d):
        if t[0] == 'v':
            return
        if t[0] == 'l':
            collect(t[1], d + 1)
            return
        h, args = C.spine_of(t)
        if h == ('v', d):
            M = args[0]
            firsts.append(C.shift(M, -d) if C.relative_free(M, d) <= {d} else None)
        elif h[0] == 'l':
            collect(h, d)
        for a in args:
            collect(a, d)

    collect(U, 0)
    if not firsts or None in firsts:
        return []
    out = []
    for M in dict.fromkeys(firsts):
        B = C.abstract_self_call(U, 0, M)
        if C.free_in(B, 0):
            continue
        B = C.shift(B, -1)                      # a is variable 0 under λa
        out.append(('l', ('a', B, C.subst(M, 0, B))))
    return out


# ------------------------------------------------------------- reduction

def wh_step(t):
    """One weak head step, or None if t is a weak head normal form."""
    h, args = C.spine_of(t)
    if h[0] != 'l' or not args:
        return None
    return C.rebuild(C.beta(h[1], args[0]), args[1:])


def whnf(t, cfg):
    """The weak head normal form of t, an abstraction or a term with a
    variable at the head, if weak head steps reach it within the bounds."""
    for _ in range(cfg.whnf_fuel):
        n = wh_step(t)
        if n is None:
            return t
        t = n
        if C.size(t) > cfg.whnf_cap:
            return None
    return None


def settle(t, cfg):
    """Steps inside the arguments of the spine: each argument is replaced by
    its normal form when one is found within the bounds."""
    h, args = C.spine_of(t)
    new = []
    for a in args:
        n = C.normalize(a, cfg.arg_fuel, cfg.arg_cap)
        new.append(a if n is None else n)
    return C.rebuild(h, new)


def loop(H, cfg):
    """If rounds take H to H Y⃗, after at least one round, return the list Y⃗;
    otherwise None. A round is one weak head step followed by settle."""
    hh, hargs = C.spine_of(H)
    cur = H
    for _ in range(cfg.loop_rounds):
        nxt = wh_step(cur)
        if nxt is None:
            return None
        cur = settle(nxt, cfg)
        if C.size(cur) > cfg.size_cap:
            return None
        h, args = C.spine_of(cur)
        if h == hh and (args[:len(hargs)] == hargs or MUTATION == 'loose-loop'
                        and len(args) >= len(hargs)):
            return list(args[len(hargs):])
    return None


def zero_form(t, cfg):
    """Search the rounds from t for a term H A⃗ in which H loops. Return
    (H, Y⃗, A⃗, rounds) or None."""
    cur = settle(t, cfg)
    for r in range(cfg.rounds):
        h, args = C.spine_of(cur)
        if h[0] == 'v':
            return None
        for i in range(1, len(args) + 1):
            H = C.rebuild(h, args[:i])
            Y = loop(H, cfg)
            if Y is not None:
                return H, Y, list(args[i:]), r
        nxt = wh_step(cur)
        if nxt is None:
            return None
        cur = settle(nxt, cfg)
        if C.size(cur) > cfg.size_cap:
            return None
    return None


def separate(R, ai, cfg, depth):
    """Moves from R, in which the input a is variable ai, to a term that rounds
    take to a loop at a = Ω and weak head steps take to an abstraction at
    a = K(K(I)). A move is valid for every value of a: open an abstraction
    that weak head steps reach from R, or take an argument of a local variable
    that weak head steps bring to the head of R. Return the moves or None."""
    if zero_form(C.subst(R, ai, OMEGA), cfg) is not None or MUTATION == 'no-zero-check':
        w = whnf(C.subst(R, ai, KKI), cfg)
        if w is not None and w[0] == 'l':
            return ['zero at Ω and abstraction at K(K(I))']
    if depth == 0:
        return None
    w = whnf(R, cfg)
    if w is None:
        return None
    if w[0] == 'l':
        p = separate(w[1], ai + (MUTATION != 'index'), cfg, depth - 1)
        return None if p is None else ['open'] + p
    h, args = C.spine_of(w)
    if h == ('v', ai):
        return None
    for i, N in enumerate(args):
        p = separate(N, ai, cfg, depth - 1)
        if p is not None:
            return [f'argument {i + 1} of {len(args)} of a local head'] + p
    return None


# ------------------------------------------------------------ certificate

def certify_target(G, cfg):
    """Certify the closed term G = λa.T. Return (status, reason, detail);
    status is C002, ZERO or '-'."""
    H = C.head_normalize(G, cfg.head_fuel, cfg.head_cap)
    if H not in (None, C.LOOP):
        lams, h, xs = C.spine(H)
        if lams >= 1 and (h == ('v', lams - 1) or MUTATION == 'any-head'):
            return 'C002', f'head normal form of G with head a and {len(xs)} arguments', \
                {'G': G, 'hnf': H}
        return '-', 'abstraction values', None
    T = G[1]
    z = zero_form(T, cfg)
    if z is None:
        w = whnf(T, cfg)
        return '-', ('abstraction values' if w is not None and w[0] == 'l' else 'no loop'), None
    Hd, Y, A, _ = z
    reads = Y + A
    for depth in range(cfg.depth + 1):              # shortest paths first
        for k, R in enumerate(reads):
            path = separate(R, 0, cfg, depth)
            if path is not None:
                return 'ZERO', f'reading {k + 1} of {len(reads)}: ' + ', '.join(path), \
                    {'G': G, 'state': z, 'reading': k, 'R': R, 'path': path}
    return '-', f'no reading separates ({len(reads)} readings)', None


def certify(F, cfg):
    """Certify the operator F through its T-SELF targets."""
    Gs = targets(F)
    if not Gs:
        return '-', 'no T-SELF', None
    reason = None
    for G in Gs:
        st, why, d = certify_target(G, cfg)
        if st != '-':
            return st, why, d
        reason = reason or why
    return '-', reason, None


def report(F, cfg):
    st, why, d = certify(F, cfg)
    print('F =', C.show(F))
    for G in targets(F):
        print('G = λa.' + show(G[1]))
    print(st, why)
    if st == 'C002':
        print('  head normal form of G:', C.show(d['hnf']))
    if st == 'ZERO':
        H, Y, A, r = d['state']
        print(f'  after {r} rounds T is H A⃗ with H = {show(H)}')
        print('  A⃗:', ' | '.join(show(t) for t in A) or '-')
        print('  rounds take H to H Y⃗ with Y⃗:', ' | '.join(show(t) for t in Y) or '-')
        print(f'  reading {d["reading"] + 1}: {show(d["R"])}')
        print('  moves:', ' → '.join(d['path']))
    return 0 if st != '-' else 1


# ---------------------------------------------------------------- controls

def erase_step(t, j):
    """Contract the leftmost redex (λu.P) Q with u not free in P and the
    variable j free in Q, or return None."""
    if t[0] == 'v':
        return None
    if t[0] == 'l':
        r = erase_step(t[1], j + 1)
        return None if r is None else ('l', r)
    f, x = t[1], t[2]
    if f[0] == 'l' and not C.free_in(f[1], 0) and C.free_in(x, j):
        return C.beta(f[1], x)
    r = erase_step(f, j)
    if r is not None:
        return ('a', r, x)
    r = erase_step(x, j)
    return None if r is None else ('a', f, r)


def one_class(F, steps=400, cap=2000):
    """Show that the closed term F has exactly one fixed class: for a fresh
    variable p and some k ≤ 3, a reduction of Fᵏ p removes p. Each step
    contracts a redex that erases an argument containing p, or else the
    leftmost-outermost redex. Then Fᵏ is constant, and every fixed point
    equals its value. Return k, or None."""
    t = ('v', 0)
    for k in range(1, 4):
        t = ('a', F, t)
        u = t
        for _ in range(steps):
            if not C.free_in(u, 0):
                return k
            n = erase_step(u, 0)
            u = n if n is not None else C.step_normal(u)
            if u is None or C.size(u) > cap:
                break
    return None


# reviews/passive-shapes-12.md, eight divergent cases: rows 1-6 by the
# one-zero theorem, rows 7-8 by C002.
REVIEW = [
    ('λx y.y y (x x) (λz.y)', 'ZERO'),
    ('λx y.y y (x x (λz.y))', 'ZERO'),
    ('λx y.y y (λz.y) (x x)', 'ZERO'),
    ('λx y.y (λz.y y) (x x)', 'ZERO'),
    ('λx y.y (λz.y) (y (x x))', 'ZERO'),
    ('λx y.y (λz.y) y (x x)', 'ZERO'),
    ('λx y.y (x x) (λz.y y)', 'C002'),
    ('λx y.y (x x) (y (λz.y))', 'C002'),
]

# Two operators with only the dichotomy in the census (sizes 12 and 13) and
# three of size 13 whose readings need moves.
KNOWN = [
    ('λx y.y (x x (λz.y y))', 'C002'),
    ('λx y.y (x x (λz u.y y))', 'C002'),
    ('λx y.y y (λz.y) (λz.x x)', 'ZERO'),
    ('λx y.y (x (λz.x)) (λz.y) y', 'ZERO'),
    ('λx y.y (x (λz.x)) y (λz.y)', 'ZERO'),
]

# Operators and terms G with exactly one fixed class, which one_class shows:
# a certificate for any of them is wrong. The first two operators are the
# size-13 operators that the census leaves open and the audit settles by
# erasure (notes/census-13.md §2); the census settles the other two by T-SELF.
# Each G is constant: it erases its input.
CONTROLS = [
    'λx y.y (λz u.z z) (x x)',
    'λx y.y y (x (λz u.z z))',
    'λx y.y (x (λz u.u))',
    'λx y z.y (x (λu v.v))',
]
OM = '((λw.w w) (λw.w w))'
G_CONTROLS = [
    f'λa.{OM} ((λu z.{OM}) a)',
    f'λa.{OM} (λy.(λu.y {OM}) a)',
]


def config(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--operator', default=None)
    ap.add_argument('--mutations', action='store_true', help='check that deliberate bugs are caught')
    ap.add_argument('--sizes', default=None, help='a-b: run every closed normal operator of these sizes')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--out', default=None)
    ap.add_argument('--crosscheck', nargs='*', default=None)
    ap.add_argument('--verdicts', nargs='*', default=None)
    ap.add_argument('--open', default=None, help='with --crosscheck: FILE listing open operators')
    ap.add_argument('--still-open', default=None, help='with --open: write the uncertified ones here')
    ap.add_argument('--head-fuel', type=int, default=400)
    ap.add_argument('--head-cap', type=int, default=600)
    ap.add_argument('--rounds', type=int, default=30, help='rounds searched for a looping prefix')
    ap.add_argument('--loop-rounds', type=int, default=40, help='rounds allowed for one loop')
    ap.add_argument('--arg-fuel', type=int, default=200)
    ap.add_argument('--arg-cap', type=int, default=300)
    ap.add_argument('--size-cap', type=int, default=400)
    ap.add_argument('--whnf-fuel', type=int, default=400)
    ap.add_argument('--whnf-cap', type=int, default=2000)
    ap.add_argument('--depth', type=int, default=4, help='moves allowed inside one reading')
    return ap.parse_args(argv)


def known_cases(cfg, quiet=False):
    """Return the list of failures on the known cases and the controls."""
    failures = []
    for s, want in REVIEW + KNOWN:
        st, why, _ = certify(parse(s), cfg)
        if st != want:
            failures.append(f'{s}: {st} instead of {want}')
        if not quiet:
            print(f'{"ok" if st == want else "FAIL"} {st} {s}: {why}')
    for s, is_G in [(s, False) for s in CONTROLS] + [(s, True) for s in G_CONTROLS]:
        t = parse(s)
        st, why, _ = (certify_target if is_G else certify)(t, cfg)
        k = one_class(t)
        if st != '-':
            failures.append(f'control {s}: {st} {why}')
        if k is None:
            failures.append(f'control {s}: one fixed class not shown')
        if not quiet:
            print(f'{"ok" if st == "-" and k else "FAIL"} control {s}: {st} {why}; '
                  f'power {k} is constant')
    return failures


def check_known(cfg):
    t0 = time.time()
    failures = known_cases(cfg)
    print(f'{time.time() - t0:.1f}s')
    print('PASS' if not failures else 'FAIL')
    return 1 if failures else 0


MUTATIONS = {
    'any-head': 'C002 accepts a head normal form with any variable at the head',
    'loose-loop': 'a loop compares only the head of H, not its arguments',
    'no-zero-check': 'the last test does not require a zero at Ω',
    'index': 'opening an abstraction leaves the index of the input unchanged',
}


def mutation_tests(cfg):
    global MUTATION
    missed = []
    for name, what in MUTATIONS.items():
        MUTATION = name
        failures = known_cases(cfg, quiet=True)
        MUTATION = None
        print(f'{"caught" if failures else "MISSED"} {name} ({what}): '
              f'{len(failures)} failures; {failures[0] if failures else ""}')
        if not failures:
            missed.append(name)
    print('PASS' if not missed else 'FAIL')
    return 1 if missed else 0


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
            t1 = time.time()
            st, why, _ = certify(F, cfg)
            counts[(n, st)] = counts.get((n, st), 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{C.show(F)}\n')
            if time.time() - t1 > 10:
                print(f'slow: {time.time() - t1:.0f}s for {C.show(F)}', file=sys.stderr, flush=True)
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')
    return 0


def crosscheck(cfg):
    verdict = {}
    for path in cfg.verdicts:
        for line in open(path):
            n, status, cert, term = line.rstrip('\n').split('\t')
            verdict[term] = (int(n), status)
    rows, bad, seen, status_of = {}, [], set(), {}
    for path in cfg.crosscheck:
        for line in open(path):
            n, st, why, term = line.rstrip('\n').split('\t')
            v = verdict.get(term)
            if v is None:
                bad.append(f'no census verdict for {term}')
                continue
            seen.add(term)
            status_of[term] = (st, why)
            if v[1] == 'CONFLICT':
                bad.append(f'census conflict for {term}')
            if st != '-' and v[1] in ('ONE', 'CONFLICT'):
                bad.append(f'certificate {st} for {v[1]} operator {term}')
            k = (int(n), v[1], st)
            rows[k] = rows.get(k, 0) + 1
    missing = [t for t in verdict if t not in seen]
    if missing:
        bad.append(f'{len(missing)} census verdicts without a line, e.g. {missing[0]}')
    for k in sorted(rows):
        print(*k, rows[k])
    if cfg.open is not None:
        listed = [t.strip() for t in open(cfg.open) if t.strip()]
        got, rest = {}, []
        for t in listed:
            st, why = status_of.get(t, ('missing', ''))
            if st == 'missing':
                bad.append(f'no line for listed operator {t}')
            if st in ('C002', 'ZERO'):
                got[st] = got.get(st, 0) + 1
            else:
                rest.append((t, why))
        print(f'{len(listed)} listed operators: ' +
              ', '.join(f'{v} {k}' for k, v in sorted(got.items())) + f', {len(rest)} without a certificate')
        if cfg.still_open:
            with open(cfg.still_open, 'w') as fh:
                for t, why in rest:
                    fh.write(f'{t}\t{why}\n')
    for b in bad[:50]:
        print('FAIL', b)
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


def main():
    cfg = config()
    if cfg.operator:
        return report(parse(cfg.operator), cfg)
    if cfg.sizes:
        return run_sizes(cfg)
    if cfg.crosscheck is not None:
        return crosscheck(cfg)
    if cfg.mutations:
        return mutation_tests(cfg)
    return check_known(cfg)


if __name__ == '__main__':
    sys.exit(main())
