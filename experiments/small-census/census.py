#!/usr/bin/env python3
"""Census of small closed normal operators F for TLCA Problem 25.

For every closed beta-normal F up to a size bound, try to certify
  ONE : exactly one closed fixed class, or
  INF : countably infinitely many closed fixed classes,
using only theorems already established in the repository:

  CONST  F = λx.M with x not free in M: every fixed point equals M.
  C002   F =β λx y1..yk. x M1..Mn  (first argument at the head)      -> INF
  C017   F has a λI representative (for normal F: its normal form)   -> INF
  C024   affine body (x at most once, inner binders affine):
           some iterate F^n p erases p  -> ONE, otherwise -> INF
         (we certify INF only when x occurs once and is never applied,
          where every iterate visibly keeps p; see note)
  C004   two closed fixed points differing on a finite observation -> INF
         (witnesses: normal fixed points found by search, and Curry's Y F;
          a difference is certified by head normal forms, or by a head
          reduction that provably loops)

  IB     a normal fixed point exists: one or infinitely many classes
         (Intrigila and Biasone), reported as DICHOTOMY when nothing decides

With --proposed the census also uses the results of notes/small-census.md:

  NEW-P  the input occurs and is never applied                       -> INF
  NEW-V  the input is applied only to variables other than itself    -> INF
  T-VAC  F = λx y.M with y vacuous has the count of λw.M[x := λy.w]

Each operator gets every certificate that applies, so contradictory
certificates (ONE and INF together) are reported as CONFLICT.
Operators with no certificate are UNSETTLED. Bounded search never proves a
count: UNSETTLED only means these tests did not decide it.

Size: |x| = 1, |λM| = 1 + |M|, |M N| = 1 + |M| + |N|.
Terms use 0-based de Bruijn indices: ('v', i), ('l', body), ('a', fun, arg).
"""
import argparse
import json
import sys
import time
from functools import lru_cache

sys.setrecursionlimit(1_000_000)


# ---------------------------------------------------------------- terms

def size(t):
    if t[0] == 'v':
        return 1
    if t[0] == 'l':
        return 1 + size(t[1])
    return 1 + size(t[1]) + size(t[2])


def shift(t, d, c=0):
    tag = t[0]
    if tag == 'v':
        return ('v', t[1] + d) if t[1] >= c else t
    if tag == 'l':
        return ('l', shift(t[1], d, c + 1))
    return ('a', shift(t[1], d, c), shift(t[2], d, c))


def subst(t, j, s):
    """Replace variable j by s (s given in the context of t's top level)."""
    tag = t[0]
    if tag == 'v':
        return s if t[1] == j else t
    if tag == 'l':
        return ('l', subst(t[1], j + 1, shift(s, 1, 0)))
    return ('a', subst(t[1], j, s), subst(t[2], j, s))


def beta(body, arg):
    return shift(subst(body, 0, shift(arg, 1, 0)), -1, 0)


def free_in(t, j):
    tag = t[0]
    if tag == 'v':
        return t[1] == j
    if tag == 'l':
        return free_in(t[1], j + 1)
    return free_in(t[1], j) or free_in(t[2], j)


def count_occ(t, j):
    tag = t[0]
    if tag == 'v':
        return 1 if t[1] == j else 0
    if tag == 'l':
        return count_occ(t[1], j + 1)
    return count_occ(t[1], j) + count_occ(t[2], j)


def applied_occ(t, j):
    """Does variable j occur as the function part of an application?"""
    tag = t[0]
    if tag == 'v':
        return False
    if tag == 'l':
        return applied_occ(t[1], j + 1)
    f = t[1]
    if f[0] == 'v' and f[1] == j:
        return True
    return applied_occ(t[1], j) or applied_occ(t[2], j)


def variable_arguments_only(t, j):
    """Is every occurrence of variable j either unapplied or the head of a
    maximal application whose arguments are all variables other than j?"""
    if t[0] == 'v':
        return True
    if t[0] == 'l':
        return variable_arguments_only(t[1], j + 1)
    head, args = t, []
    while head[0] == 'a':
        args.append(head[2])
        head = head[1]
    if head == ('v', j):
        return all(a[0] == 'v' and a[1] != j for a in args)
    return (variable_arguments_only(head, j)
            and all(variable_arguments_only(a, j) for a in args))


def show(t, depth=0):
    """Readable named form."""
    names = 'xyzuvwabcdefghijklmnopqrst'

    def go(t, ctx):
        tag = t[0]
        if tag == 'v':
            i = t[1]
            return ctx[-1 - i] if i < len(ctx) else f'#{i - len(ctx)}'
        if tag == 'l':
            vs = []
            while t[0] == 'l':
                n = names[len(ctx) % len(names)] + ('' if len(ctx) < len(names) else str(len(ctx)))
                vs.append(n)
                ctx = ctx + [n]
                t = t[1]
            return 'λ' + ' '.join(vs) + '.' + go(t, ctx)
        f, a = t[1], t[2]
        fs = go(f, ctx)
        if f[0] == 'l':
            fs = '(' + fs + ')'
        as_ = go(a, ctx)
        if a[0] != 'v':
            as_ = '(' + as_ + ')'
        return fs + ' ' + as_

    return go(t, [])


# ------------------------------------------------------------ reduction

def step_normal(t):
    """One leftmost-outermost step, or None if t is normal."""
    tag = t[0]
    if tag == 'v':
        return None
    if tag == 'l':
        r = step_normal(t[1])
        return None if r is None else ('l', r)
    f, x = t[1], t[2]
    if f[0] == 'l':
        return beta(f[1], x)
    r = step_normal(f)
    if r is not None:
        return ('a', r, x)
    r = step_normal(x)
    return None if r is None else ('a', f, r)


def normalize(t, fuel, cap):
    for _ in range(fuel):
        r = step_normal(t)
        if r is None:
            return t
        t = r
        if size(t) > cap:
            return None
    return None


def head_step(t):
    """One head-reduction step, or None if t is a head normal form."""
    if t[0] == 'l':
        r = head_step(t[1])
        return None if r is None else ('l', r)
    args = []
    h = t
    while h[0] == 'a':
        args.append(h[2])
        h = h[1]
    if h[0] == 'v':
        return None
    args.reverse()
    r = beta(h[1], args[0])
    for a in args[1:]:
        r = ('a', r, a)
    return r


LOOP = 'LOOP'


def head_normalize(t, fuel, cap):
    """Head normal form, LOOP if head reduction provably cycles, None if unknown."""
    seen = set()
    for _ in range(fuel):
        if t in seen:
            return LOOP
        seen.add(t)
        r = head_step(t)
        if r is None:
            return t
        t = r
        if size(t) > cap:
            return None
    return None


def spine(t):
    lams = 0
    while t[0] == 'l':
        lams += 1
        t = t[1]
    args = []
    while t[0] == 'a':
        args.append(t[2])
        t = t[1]
    args.reverse()
    return lams, t, args   # t is the head


def differs(M, N, depth, fuel, cap):
    """Certify that M and the normal term N differ on a finite observation.

    N is beta-normal, so it shows exactly the views that are prefixes of N.
    "Shows a view" is invariant under conversion, so a difference found at
    corresponding arguments of head normal forms is a difference of M and N.
    """
    H = head_normalize(M, fuel, cap)
    if H is None:
        return None
    if H == LOOP:
        return 'M unsolvable, N normal'
    a, h, args = spine(H)
    b, h2, args2 = spine(N)
    if h[0] != 'v':
        return None
    if (a, h[1], len(args)) != (b, h2[1], len(args2)):
        return f'head shape {(a, h[1], len(args))} vs {(b, h2[1], len(args2))}'
    if depth == 0:
        return None
    for Mi, Ni in zip(args, args2):
        r = differs(Mi, Ni, depth - 1, fuel, cap)
        if r:
            return r
    return None


# ------------------------------------------------------- enumeration

@lru_cache(maxsize=None)
def normals(n, k):
    """All beta-normal terms of size n with free variables among 0..k-1."""
    out = []
    if n >= 2:
        out.extend(('l', b) for b in normals(n - 1, k + 1))
    out.extend(neutrals(n, k))
    return tuple(out)


@lru_cache(maxsize=None)
def neutrals(n, k):
    out = []
    if n == 1:
        out.extend(('v', i) for i in range(k))
    for fn in range(1, n - 1):
        an = n - 1 - fn
        for f in neutrals(fn, k):
            for a in normals(an, k):
                out.append(('a', f, a))
    return tuple(out)


# -------------------------------------------------------- certificates

Y = ('l', ('a', ('l', ('a', ('v', 1), ('a', ('v', 0), ('v', 0)))),
       ('l', ('a', ('v', 1), ('a', ('v', 0), ('v', 0))))))


def is_lambda_I(t):
    tag = t[0]
    if tag == 'v':
        return True
    if tag == 'l':
        return free_in(t[1], 0) and is_lambda_I(t[1])
    return is_lambda_I(t[1]) and is_lambda_I(t[2])


def inner_binders_affine(t):
    tag = t[0]
    if tag == 'v':
        return True
    if tag == 'l':
        return count_occ(t[1], 0) <= 1 and inner_binders_affine(t[1])
    return inner_binders_affine(t[1]) and inner_binders_affine(t[2])


def c024(F, iters, fuel, cap):
    """Apply C024 when its hypotheses hold. Returns (verdict, reason) or None."""
    if F[0] != 'l':
        return None
    T = F[1]
    m = 0
    while T[0] == 'l':
        T = T[1]
        m += 1
    x = m            # index of x at the top of T
    occ = count_occ(T, x)
    if occ > 1 or not inner_binders_affine(T):
        return None
    if occ == 0:
        return ('ONE', 'C024: x does not occur')
    if not applied_occ(T, x):
        return ('INF', 'C024: x occurs once, never applied, so every iterate keeps p')
    # simulate iterates on a free variable p = ('v', 0)
    G = ('v', 0)
    for n in range(1, iters + 1):
        G = normalize(('a', F, G), fuel, cap)
        if G is None:
            return None
        if not free_in(G, 0):
            return ('ONE', f'C024: F^{n} p erases p')
    return None


I = ('l', ('v', 0))


def vacuous_transfer(F, cfg):
    """F = λx y.M with y not free in M: S(F) is in bijection with S(G) for
    G = λw.M[x := λy.w], via X -> X I and W -> λy.W (notes/small-census.md)."""
    if F[0] == 'l' and F[1][0] == 'l' and not free_in(F[1][1], 0):
        return normalize(('l', ('a', ('a', F, ('l', ('v', 1))), I)), cfg.fuel, cfg.cap)
    return None


def certify(F, fixed_candidates, cfg, level=0):
    certs = []
    if cfg.proposed and level < 3:
        G = vacuous_transfer(F, cfg)
        if G is not None and G != F:
            status, sub, _, _ = certify(G, fixed_candidates, cfg, level + 1)
            if status in ('ONE', 'INF', 'DICHOTOMY'):
                certs.append((status, f'T-VAC: same count as {show(G)} [{sub[0][1].split(":")[0]}]'))
    # body of the normal form
    if F[0] == 'l' and not free_in(F[1], 0):
        certs.append(('ONE', 'CONST'))
    lams, head, args = spine(F)
    if lams >= 1 and head[0] == 'v' and head[1] == lams - 1:
        certs.append(('INF', 'C002: first argument at the head'))
    if is_lambda_I(F):
        certs.append(('INF', 'C017: λI normal form'))
    r = c024(F, cfg.iters, cfg.fuel, cfg.cap)
    if r:
        certs.append(r)
    if cfg.proposed and F[0] == 'l' and free_in(F[1], 0):
        if not applied_occ(F[1], 0):
            certs.append(('INF', 'NEW-P: input occurs and is never applied (proposed lemma)'))
        elif variable_arguments_only(F[1], 0):
            certs.append(('INF', 'NEW-V: input applied only to other variables (proposed lemma)'))
    # normal fixed points among the candidates
    fps = []
    for X in fixed_candidates:
        R = normalize(('a', F, X), cfg.fuel, cfg.cap)
        if R is not None and R == X:
            fps.append(X)
    if len(fps) >= 2:
        certs.append(('INF', f'C004: two normal fixed points {show(fps[0])} and {show(fps[1])}'))
    yinfo = None
    if fps:
        d = differs(('a', Y, F), fps[0], cfg.depth, cfg.hfuel, cfg.cap)
        if d:
            certs.append(('INF', f'C004: Y F differs from normal fixed point {show(fps[0])} ({d})'))
    H = head_normalize(('a', Y, F), cfg.hfuel, cfg.cap)
    if H == LOOP:
        yinfo = 'Y F unsolvable (head loop)'
    elif H is None:
        yinfo = 'Y F head reduction unresolved'
    else:
        a, h, xs = spine(H)
        yinfo = f'Y F hnf: {a} lambdas, head #{h[1]}, {len(xs)} args'
    if fps and not any(v in ('ONE', 'INF') for v, _ in certs):
        certs.append(('DICHOTOMY', 'IB: a normal fixed point exists, so one or infinitely many '
                                   '(Intrigila and Biasone)'))
    verdicts = {v for v, _ in certs}
    if 'ONE' in verdicts or 'INF' in verdicts:
        verdicts.discard('DICHOTOMY')
    if verdicts == {'ONE', 'INF'}:
        status = 'CONFLICT'
    elif verdicts:
        status = verdicts.pop()
    else:
        status = 'UNSETTLED'
    return status, certs, fps, yinfo


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-size', type=int, default=8)
    ap.add_argument('--fp-size', type=int, default=7,
                    help='search closed normal fixed points up to this size')
    ap.add_argument('--fuel', type=int, default=400)
    ap.add_argument('--hfuel', type=int, default=400)
    ap.add_argument('--cap', type=int, default=400)
    ap.add_argument('--depth', type=int, default=3)
    ap.add_argument('--iters', type=int, default=6)
    ap.add_argument('--out', default=None)
    ap.add_argument('--proposed', action='store_true',
                    help='also use Lemmas P and V of notes/small-census.md (not yet reviewed)')
    ap.add_argument('--list', type=int, default=60, help='unsettled operators to print')
    cfg = ap.parse_args()

    t0 = time.time()
    candidates = [X for n in range(1, cfg.fp_size + 1) for X in normals(n, 0)]
    table = []
    unsettled = []
    conflicts = []
    for n in range(1, cfg.max_size + 1):
        row = {'size': n, 'operators': 0, 'ONE': 0, 'INF': 0, 'DICHOTOMY': 0, 'UNSETTLED': 0,
               'CONFLICT': 0,
               'by_certificate': {}}
        for F in normals(n, 0):
            status, certs, fps, yinfo = certify(F, candidates, cfg)
            row['operators'] += 1
            row[status] += 1
            for v, why in certs:
                key = why.split(':')[0]
                row['by_certificate'][key] = row['by_certificate'].get(key, 0) + 1
            rec = {'size': n, 'F': show(F), 'normal_fixed_points': [show(x) for x in fps],
                   'YF': yinfo, 'certificates': [f'{v} {w}' for v, w in certs]}
            if status == 'UNSETTLED':
                unsettled.append(rec)
            if status == 'CONFLICT':
                conflicts.append(rec)
        table.append(row)
        print(json.dumps(row), flush=True)
    print(f'\n{len(unsettled)} unsettled, {len(conflicts)} conflicts, '
          f'{time.time() - t0:.1f}s', flush=True)
    for rec in conflicts:
        print('CONFLICT', json.dumps(rec, ensure_ascii=False))
    for rec in unsettled[:cfg.list]:
        print('UNSETTLED', rec['size'], rec['F'], '|', rec['YF'], '| nfps:',
              rec['normal_fixed_points'])
    result = {'config': vars(cfg), 'table': table, 'conflicts': conflicts,
              'unsettled': unsettled}
    if cfg.out:
        with open(cfg.out, 'w') as fh:
            json.dump(result, fh, ensure_ascii=False, indent=1)
    status = 'FAIL' if conflicts else 'UNKNOWN'
    print(json.dumps({'status': status, 'unsettled': len(unsettled),
                      'conflicts': len(conflicts)}))


if __name__ == '__main__':
    main()
