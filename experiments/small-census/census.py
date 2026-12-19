#!/usr/bin/env python3
"""Census of small closed normal operators F for TLCA Problem 25.

For every closed beta-normal F up to a size bound, try to certify
  ONE : exactly one closed fixed class, or
  INF : countably infinitely many closed fixed classes.

Certificates from established or reviewed results:

  CONST  F = λx.M with x not free in M: every fixed point equals M.
  GUARD  C023 Guard.Safe: x occurs in the body and every abstraction in
         it uses its binder or has x free in its body              -> INF
  ACTIVE active-argument test of reviews/operator-audit.md §2      -> INF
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

  T-SELF  every call of x has the same first argument M with only x free:
          S(F) is in bijection with S(G) (same count)
  T-EVAL  unfolding calls of x gives V with Fix(F) = Fix(λx.V) (same count)
  VCALL   calls x (N b⃗) replaced by a value V b⃗: |S(F)| >= |S(G)| (INF only)
  K-INCL  F (λa⃗.y) reduces to λa⃗.M: |S(F)| >= |S(λy.M)| (INF only)
  T-VAC   F = λx y.M with y vacuous has the count of λw.M[x := λy.w]
  NEW-P   the input occurs and is never applied                    -> INF
  NEW-V   the input is applied only to variables other than itself -> INF
  SHAPE   rigid shapes of F^n z (notes/passive-shapes.md): exact shapes
          that lose the constant -> ONE, that repeat -> INF; shapes with
          a vacuous constant closed under F -> INF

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


# ------------------------------------------ further certificates

def guard_safe(t, j):
    """C023 Guard.Safe: every abstraction uses its binder or has variable j free in its body."""
    if t[0] == 'v':
        return True
    if t[0] == 'l':
        return (free_in(t[1], 0) or free_in(t[1], j + 1)) and guard_safe(t[1], j + 1)
    return guard_safe(t[1], j) and guard_safe(t[2], j)


def spine_of(t):
    args = []
    while t[0] == 'a':
        args.append(t[2])
        t = t[1]
    return t, args[::-1]


def rebuild(h, args):
    for a in args:
        h = ('a', h, a)
    return h


def unfold_inner(t, depth, body):
    """Replace an innermost call X N1..Nk with some Ni not a variable other
    than X by body, or return None if there is no such call."""
    if t[0] == 'v':
        return None
    if t[0] == 'l':
        r = unfold_inner(t[1], depth + 1, body)
        return None if r is None else ('l', r)
    h, args = spine_of(t)
    if h[0] == 'l':
        r = unfold_inner(h, depth, body)
        if r is not None:
            return rebuild(r, args)
    for i, a in enumerate(args):
        r = unfold_inner(a, depth, body)
        if r is not None:
            return rebuild(h, args[:i] + [r] + args[i + 1:])
    if h == ('v', depth) and any(a[0] != 'v' or a == h for a in args):
        return rebuild(shift(body, depth), args)
    return None


def evaluate(t, body, cfg, limit=6):
    """Unfold calls of X with a non-variable argument, innermost first, until
    X is applied only to variables other than itself."""
    for _ in range(limit):
        r = unfold_inner(t, 0, body)
        if r is None:
            return t
        t = normalize(r, cfg.fuel, cfg.cap)
        if t is None:
            return None
    return t if unfold_inner(t, 0, body) is None else None


def evaluation_closure(F, cfg):
    """Unfold calls of X in F X until X is applied only to variables, giving
    V. If unfolding by V instead also returns V, Fix(F) = Fix(λx.V)."""
    if F[0] != 'l' or not applied_occ(F[1], 0):
        return None
    U = F[1]
    V = evaluate(U, U, cfg)
    if V is None or V == U or evaluate(U, V, cfg) != V:
        return None
    return ('l', V)


def active_test(G):
    """Active-argument test of reviews/operator-audit.md §2 for a closed
    normal G = λx y1..ym.T with T headed by some y_j and x free in T.
    A starts with the positions i whose y_i has an operand in T. At every
    maximal call x U1..Uk, each U_i with i <= k in A must have no leading
    binder, and its head must be a variable bound inside T, a y_h (then h
    joins A), or x supplied with at least m arguments. Passing implies
    infinitely many fixed classes."""
    if G[0] != 'l':
        return False
    T, m = G[1], 0
    while T[0] == 'l':
        T, m = T[1], m + 1
    head = spine_of(T)[0]
    if not free_in(T, m) or head[0] != 'v' or not (0 <= head[1] < m):
        return False
    A = {i for i in range(1, m + 1) if applied_occ(T, m - i)}
    calls = []

    def collect(t, d):
        if t[0] == 'v':
            return
        if t[0] == 'l':
            collect(t[1], d + 1)
            return
        h, args = spine_of(t)
        if h == ('v', m + d):
            calls.append((d, args))
        elif h[0] == 'l':
            collect(h, d)
        for a in args:
            collect(a, d)

    collect(T, 0)
    changed = True
    while changed:
        changed = False
        for d, args in calls:
            for i, U in enumerate(args[:m], start=1):
                if i not in A:
                    continue
                if U[0] == 'l':
                    return False
                h, uargs = spine_of(U)
                k = h[1]
                if k < d:
                    continue                      # bound inside T
                if k == m + d:
                    if len(uargs) < m:
                        return False              # undersupplied call
                    continue
                pos = m - (k - d)                 # U is headed by y_pos
                if pos not in A:
                    A.add(pos)
                    changed = True
    return True


def abstract_self_call(t, d, M):
    """Replace every call head X M' (M' = M shifted to depth d) by A, where X
    has index d and A index d + 1 at depth d."""
    if t[0] == 'v':
        return t
    if t[0] == 'l':
        return ('l', abstract_self_call(t[1], d + 1, M))
    if t[1] == ('v', d) and t[2] == shift(M, d):
        return ('v', d + 1)
    return ('a', abstract_self_call(t[1], d, M), abstract_self_call(t[2], d, M))


def relative_free(t, d, e=0, out=None):
    """Free variables of t (sitting at depth d of U) as indices relative to
    depth d: values below d are bound inside U, d is X."""
    if out is None:
        out = set()
    if t[0] == 'v':
        if t[1] >= e:
            out.add(t[1] - e)
    elif t[0] == 'l':
        relative_free(t[1], d, e + 1, out)
    else:
        relative_free(t[1], d, e, out)
        relative_free(t[2], d, e, out)
    return out


def self_call(F, cfg):
    """T-SELF (notes/small-census.md §3). Suppose every occurrence of X in
    U = F X lies in a call X M.. with one first argument M whose only free
    variable is at most X. Write U = B[A := X M]. Then X -> X M[X] and
    a -> B[a] are inverse between S(F) and S(G), G = λa.B[a] M[X := B[a]]."""
    if F[0] != 'l' or not free_in(F[1], 0):
        return None
    U = F[1]
    firsts = []

    def collect(t, d):
        if t[0] == 'v':
            return
        if t[0] == 'l':
            collect(t[1], d + 1)
            return
        h, args = spine_of(t)
        if h == ('v', d):
            M = args[0]
            if relative_free(M, d) <= {d}:
                firsts.append(shift(M, -d))
            else:
                firsts.append(None)
        elif h[0] == 'l':
            collect(h, d)
        for a in args:
            collect(a, d)

    collect(U, 0)
    if not firsts or None in firsts:
        return None
    for M in dict.fromkeys(firsts):
        Bp = abstract_self_call(U, 0, M)
        if free_in(Bp, 0):
            continue
        Bp = shift(Bp, -1)                      # A = 0 at the top
        body = ('a', Bp, subst(M, 0, Bp))
        G = normalize(('l', body), cfg.fuel, cfg.cap)
        if G is not None:
            return G
    return None


def free_locals(t, d, e=0, out=None):
    """Indices (relative to depth d) of variables bound inside U that occur
    free in t, in order of first occurrence; t sits at depth d of U."""
    if out is None:
        out = []
    if t[0] == 'v':
        j = t[1] - e
        if 0 <= j < d and j not in out:
            out.append(j)
    elif t[0] == 'l':
        free_locals(t[1], d, e + 1, out)
    else:
        free_locals(t[1], d, e, out)
        free_locals(t[2], d, e, out)
    return out


def abstract_locals(t, locs, e=0):
    """Rename local variable locs[i] to the binder b_{i+1} of λb_1..b_k.t,
    giving the body of a closed template."""
    k = len(locs)
    if t[0] == 'v':
        j = t[1] - e
        if j >= 0:
            return ('v', e + k - 1 - locs.index(j))
        return t
    if t[0] == 'l':
        return ('l', abstract_locals(t[1], locs, e + 1))
    return ('a', abstract_locals(t[1], locs, e), abstract_locals(t[2], locs, e))


def call_template(M, d):
    """For the first argument M of a call at depth d, the closed template
    N = λb⃗.M over its local variables b⃗, or None if X occurs in M."""
    if free_in(M, d):
        return None, None
    locs = free_locals(M, d)
    N = abstract_locals(M, locs)
    for _ in locs:
        N = ('l', N)
    return N, locs


def replace_calls(t, d, N, k):
    """Replace every call X M.. whose first argument has template N with k
    local variables b⃗ by V b⃗ .., where V has index k + 1 + d at depth d
    (context λv λc1..ck λx around U)."""
    if t[0] == 'v':
        return t
    if t[0] == 'l':
        return ('l', replace_calls(t[1], d + 1, N, k))
    h, args = spine_of(t)
    if h == ('v', d):
        tmpl, locs = call_template(args[0], d)
        if tmpl == N and len(locs) == k:
            head = ('v', k + 1 + d)
            for b in locs:
                head = ('a', head, ('v', b))
            return rebuild(head, [replace_calls(a, d, N, k) for a in args[1:]])
    if h[0] == 'l':
        h = replace_calls(h, d, N, k)
    return rebuild(h, [replace_calls(a, d, N, k) for a in args])


def value_call(F, cfg):
    """VCALL (notes/small-census.md §3). Choose the template N = λb⃗.M of a
    call X M. Replace each call X (N b⃗) in U = F X by V b⃗ to get U', and let
    R be the normal form of U' (N c⃗) with X, V, c⃗ free. If X is not free in
    R, then for each fixed point V of G = λv c⃗.R every fixed point of
    λx.U'[V] is fixed by F and gives back V = λc⃗.X (N c⃗). So |S(F)| >= |S(G)|.
    Yields (N, G)."""
    if F[0] != 'l':
        return
    U = F[1]
    seen = []

    def collect(t, d):
        if t[0] == 'v':
            return
        if t[0] == 'l':
            collect(t[1], d + 1)
            return
        h, args = spine_of(t)
        if h == ('v', d):
            N, locs = call_template(args[0], d)
            if N is not None and (N, len(locs)) not in seen:
                seen.append((N, len(locs)))
        elif h[0] == 'l':
            collect(h, d)
        for a in args:
            collect(a, d)

    collect(U, 0)
    for N, k in seen:
        Up = replace_calls(U, 0, N, k)
        Nc = N
        for i in range(1, k + 1):
            Nc = ('a', Nc, ('v', k - i + 1))
        R0 = normalize(('a', Up, Nc), cfg.fuel, cfg.cap)
        if R0 is None or free_in(R0, 0):
            continue
        G = shift(R0, -1)
        for _ in range(k + 1):
            G = ('l', G)
        yield N, G


def k_inclusion(F, j, cfg):
    """K-INCL (notes/small-census.md §3). If F (λa1..aj.y) ->> λa1..aj.M with
    no a_i free in M, then Y -> λa1..aj.Y maps the fixed classes of
    H = λy.M injectively into those of F. Returns H or None."""
    Ky = ('v', j)
    for _ in range(j):
        Ky = ('l', Ky)
    H = normalize(('l', ('a', F, Ky)), cfg.fuel, cfg.cap)
    if H is None or H[0] != 'l':
        return None
    M = H[1]
    for _ in range(j):
        if M[0] != 'l':
            return None
        M = M[1]
    if any(free_in(M, i) for i in range(j)):
        return None
    return ('l', shift(M, -j))


def vacuous_transfer(F, cfg):
    """F = λx y.M with y not free in M: S(F) is in bijection with S(G) for
    G = λw.M[x := λy.w], via X -> X I and W -> λy.W (notes/small-census.md)."""
    if F[0] == 'l' and F[1][0] == 'l' and not free_in(F[1][1], 0):
        return normalize(('l', ('a', ('a', F, ('l', ('v', 1))), I)), cfg.fuel, cfg.cap)
    return None


# ------------------------------------------------------- rigid shapes
# notes/passive-shapes.md.  Shapes live in the context [c, k]: at depth d,
# c = index d stands for a normal neutral term with head z and no other free
# variable, and k = index d + 1 for a normal term λv₁…vⱼ.N (j ≥ 1, each vᵢ
# vacuous, N as for c).

def closed_ck(t, d, e=0):
    tag = t[0]
    if tag == 'v':
        i = t[1]
        return i < e or i - e in (d, d + 1)
    if tag == 'l':
        return closed_ck(t[1], d, e + 1)
    return closed_ck(t[1], d, e) and closed_ck(t[2], d, e)


def shape_alpha(t, d, use_k):
    """Replace rigid subterms by c or k (see the note, Definition 2)."""
    tag = t[0]
    if tag == 'v':
        return t
    if tag == 'l':
        b = shape_alpha(t[1], d + 1, use_k)
        if use_k and b in (('v', d + 1), ('v', d + 2)):
            return ('v', d + 1)
        return ('l', b)
    h, args = spine_of(t)
    if h == ('v', d):
        j = 0
        while j < len(args) and closed_ck(args[j], d):
            j += 1
        return rebuild(h, [shape_alpha(a, d, use_k) for a in args[j:]])
    if h == ('v', d + 1) and args:
        raise ValueError('k applied after resolution')
    return rebuild(shape_alpha(h, d, use_k), [shape_alpha(a, d, use_k) for a in args])


def shape_resolve(t, d):
    """Every way to resolve k applied to arguments, for each unknown j ≥ 1."""
    tag = t[0]
    if tag == 'v':
        return [t]
    if tag == 'l':
        return [('l', b) for b in shape_resolve(t[1], d + 1)]
    h, args = spine_of(t)
    combos = [[]]
    for a in args:
        combos = [c + [b] for c in combos for b in shape_resolve(a, d)]
        if len(combos) > 256:
            raise OverflowError
    if h == ('v', d + 1):
        out = []
        for c in combos:
            out.append(('v', d + 1))
            out.extend(rebuild(('v', d), c[j:]) for j in range(1, len(c) + 1))
        return out
    return [rebuild(hh, c) for hh in shape_resolve(h, d) for c in combos]


def shape_next(F, S, use_k, cfg):
    T = normalize(('a', F, S), getattr(cfg, 'shape_fuel', 2000), getattr(cfg, 'shape_cap', 600))
    if T is None:
        return None
    out = set()
    for B in (shape_resolve(T, 0) if use_k else [T]):
        assert step_normal(B) is None
        out.add(shape_alpha(B, 0, use_k))
    return out


def shape_test(F, cfg):
    """Theorem R (exact iteration) and Theorem K (closure with k)."""
    S, seen = ('v', 0), {('v', 0): 0}
    for n in range(1, getattr(cfg, 'shape_steps', 12) + 1):
        nxt = shape_next(F, S, False, cfg)
        if nxt is None:
            break
        (S,) = nxt
        if not free_in(S, 0):
            return ('ONE', f'SHAPE: F^{n} z normalizes to a closed term')
        if S in seen:
            return ('INF', f'SHAPE: rigid shapes cycle from step {seen[S]} with period '
                           f'{n - seen[S]}')
        seen[S] = n
    seen, work = {('v', 0)}, [('v', 0)]
    try:
        while work:
            nxt = shape_next(F, work.pop(), True, cfg)
            if nxt is None:
                return None
            for S2 in nxt:
                if not (free_in(S2, 0) or free_in(S2, 1)):
                    return None
                if S2 not in seen:
                    seen.add(S2)
                    work.append(S2)
                    if len(seen) > getattr(cfg, 'shape_states', 60):
                        return None
    except OverflowError:
        return None
    return ('INF', f'SHAPE: {len(seen)} shapes with vacuous constants, closed under F')


def certify(F, fixed_candidates, cfg, level=0):
    certs = []
    if F[0] == 'l' and free_in(F[1], 0) and guard_safe(F[1], 0):
        certs.append(('INF', 'GUARD: C023 Guard.Safe'))
    if active_test(F):
        certs.append(('INF', 'ACTIVE: operator-audit §2 active-argument test'))
    if cfg.proposed and level < 3:
        for name, make in (('T-SELF', self_call), ('T-EVAL', evaluation_closure)):
            G = make(F, cfg)
            if G is not None and G != F:
                status, sub, _, _ = certify(G, fixed_candidates, cfg, level + 1)
                if status in ('ONE', 'INF', 'DICHOTOMY'):
                    certs.append((status, f'{name}: same count as {show(G)} '
                                          f'[{sub[0][1].split(":")[0]}]'))
        for N, G in value_call(F, cfg):
            if G == F:
                continue
            status, sub, _, _ = certify(G, fixed_candidates, cfg, level + 1)
            if status == 'INF':
                certs.append(('INF', f'VCALL: calls X (N c⃗) with N = {show(N)} as V c⃗, V fixed by {show(G)} '
                                     f'[{sub[0][1].split(":")[0]}]'))
                break
        for j in (1, 2):
            H = k_inclusion(F, j, cfg)
            if H is not None and H != F:
                status, sub, _, _ = certify(H, fixed_candidates, cfg, level + 1)
                if status == 'INF':
                    certs.append(('INF', f'K-INCL: λa{j}.Y for Y fixed by {show(H)} '
                                         f'[{sub[0][1].split(":")[0]}]'))
                    break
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
    if cfg.proposed:
        r = shape_test(F, cfg)
        if r:
            certs.append(r)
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
    ap.add_argument('--min-size', type=int, default=1)
    ap.add_argument('--max-size', type=int, default=8)
    ap.add_argument('--fp-size', type=int, default=7,
                    help='search closed normal fixed points up to this size')
    ap.add_argument('--fuel', type=int, default=400)
    ap.add_argument('--hfuel', type=int, default=400)
    ap.add_argument('--cap', type=int, default=400)
    ap.add_argument('--depth', type=int, default=3)
    ap.add_argument('--iters', type=int, default=6)
    ap.add_argument('--shape-steps', type=int, default=12)
    ap.add_argument('--shape-states', type=int, default=60)
    ap.add_argument('--shape-fuel', type=int, default=2000)
    ap.add_argument('--shape-cap', type=int, default=600)
    ap.add_argument('--out', default=None)
    ap.add_argument('--proposed', action='store_true',
                    help='also use the transfers and lemmas proposed in notes/small-census.md')
    ap.add_argument('--list', type=int, default=60, help='unsettled operators to print')
    ap.add_argument('--shard', default='0/1', help='i/n: certify operators whose index is i mod n')
    ap.add_argument('--verdicts', default=None, help='write one line per operator: size, status, first certificate, term')
    cfg = ap.parse_args()

    t0 = time.time()
    candidates = [X for n in range(1, cfg.fp_size + 1) for X in normals(n, 0)]
    table = []
    unsettled = []
    conflicts = []
    vfh = open(cfg.verdicts, 'w') if cfg.verdicts else None
    for n in range(cfg.min_size, cfg.max_size + 1):
        row = {'size': n, 'operators': 0, 'ONE': 0, 'INF': 0, 'DICHOTOMY': 0, 'UNSETTLED': 0,
               'CONFLICT': 0,
               'by_certificate': {}}
        shard, shards = map(int, cfg.shard.split('/'))
        for idx, F in enumerate(normals(n, 0)):
            if idx % shards != shard:
                continue
            status, certs, fps, yinfo = certify(F, candidates, cfg)
            row['operators'] += 1
            if vfh:
                first = certs[0][1].split(':')[0] if certs else '-'
                vfh.write(f'{n}\t{status}\t{first}\t{show(F)}\n')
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
    if vfh:
        vfh.close()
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
