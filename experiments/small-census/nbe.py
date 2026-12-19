#!/usr/bin/env python3
"""ITER, a normal form for every iterate of the last two size-13 operators (issue #166).

    A = λx y z.y (λu.y) (x (x z))        B = λx y z.y y (x (x (λu.z)))

NEED (#165, need.py) proved for both that every reduct of F^n w keeps w. Lemma O
of notes/small-census.md §4 then gives infinitely many fixed classes once F^n w
has a normal form for every n. notes/iterate-normalization.md proves that by
hand. This script checks on actual terms and words each step of the proof that
a program can check, and it computes the normal forms.

The proof has four steps.
  1 Unfolding. For B, F^n w reduces to λy z.y y (E_(n-1) z), where
        E_0 X = w (w (λu.X)),
        E_k X = λb.X (E_(k-1) (V_k X)) (E_(k-1) b),   V_k X = λa.X (E_(k-1) a).
    For A, F^n w reduces to λy z.y (λu.y) (D_(n-1) z), where K N = λu.N and
        D_0 N = w (w N),   D_k N = λb.N (K N) (E_(k-1) (U_k N)) (D_(k-1) b),
        E_0 X = w (w (λu.X)),   E_k X = λb.X (E_(k-1) (C_k X)) (D_(k-1) b),
        U_k N = λa.N (K N) (D_(k-1) a),   C_k X = λa.X (D_(k-1) a).
  2 Words. The meta-term L_1 (L_2 (... (L_m x))) is the word L_1 ... L_m, with
    its variable x left implicit. Its normal form is a tree of words: the
    children of a word are the words that its head normal form applies its
    head to. The tree is finite if and only if the term has a normal form.
  3 Measure. Along every edge the pair (highest level, the word read from its
    variable end letter by letter) decreases.
  4 Invariants. Every word of the tree has properties (I0-I3 for B, J0 and
    J2-J5 for A) that bound its length by a function of n. So one n has finitely many words,
    and by step 3 no path repeats one: the tree is finite.

Checks, each PASS or FAIL; the exit status is 1 if one fails:
  parse     A and B are lines of unsettled-13.txt
  nbe       normalisation by evaluation agrees with census.normalize, n <= 3
  unfold    step 1 on actual terms: D_j (K x) and E_j x have one normal form
            (and for A also the actual and the meta D_j x), j <= 3
  words     step 2: the tree of words rebuilds the NbE normal form of F^n w,
            term for term, n <= 4
  reach     on every word reachable for n <= R: the invariants, the closed
            forms of the children that the proof uses, and the measure on
            every edge; no word reaches itself
  closure   step 4: the invariants are closed under the children, on every
            word with levels <= L that has them; the closed forms and the
            measure hold there too
  sizes     exact sizes of the normal forms of F^n w, n <= N, from the tree
  controls  NbE stops at its budget on Ω and normalises the iterates of λx.x;
            each of four mutated word processes fails a check by n = 5

Usage:
  python3 nbe.py                              every check (R = 7, L = 3, N = 7)
  python3 nbe.py --reach R --closure L --sizes N [--only CHECK,CHECK...]
"""

import argparse
import importlib.util
import pathlib
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


C = _load('census', HERE / 'census.py')
T = _load('template', HERE / 'template.py')

OPS = {'A': 'λx y z.y (λu.y) (x (x z))', 'B': 'λx y z.y y (x (x (λu.z)))'}
W_, X_ = 1001, 1002          # top-level de Bruijn indices of the free w and x


# --------------------------------------------------------------- NbE

class OutOfBudget(Exception):
    pass


def nbe(t, budget):
    """The normal form of the de Bruijn term t, or OutOfBudget after `budget`
    beta steps. Free variables keep their top-level index."""
    count = [0]

    def ev(t, env):
        if t[0] == 'v':
            i, e = t[1], env
            while e is not None:
                if i == 0:
                    return e[0]
                e, i = e[1], i - 1
            return ('n', ('f', i), ())
        if t[0] == 'l':
            return ('c', t[1], env)
        return ap(ev(t[1], env), ev(t[2], env))

    def ap(f, x):
        if f[0] == 'c':
            count[0] += 1
            if count[0] > budget:
                raise OutOfBudget
            return ev(f[1], (x, f[2]))
        return ('n', f[1], f[2] + (x,))

    def rb(v, d):
        if v[0] == 'c':
            return ('l', rb(ev(v[1], (('n', ('b', d), ()), v[2])), d + 1))
        h = v[1]
        t = ('v', d - 1 - h[1]) if h[0] == 'b' else ('v', d + h[1])
        for a in v[2]:
            t = ('a', t, rb(a, d))
        return t

    return rb(ev(t, None), 0)


def iterate(F, n, base=('v', W_)):
    t = base
    for _ in range(n):
        t = ('a', F, t)
    return t


# -------------------------------------------------- named meta-terms

FRESH = [0]


def fresh():
    FRESH[0] += 1
    return f'_{FRESH[0]}'


def lam(x, b):
    return ('lam', x, b)


def app(*ts):
    t = ts[0]
    for u in ts[1:]:
        t = ('app', t, u)
    return t


def nv(x):
    return ('var', x)


def debruijn(t, env=()):
    """Named term to de Bruijn; free w and x get the indices W_ and X_."""
    if t[0] == 'var':
        if t[1] in env:
            return ('v', len(env) - 1 - env.index(t[1]))
        return ('v', len(env) + {'w': W_, 'x': X_}[t[1]])
    if t[0] == 'lam':
        return ('l', debruijn(t[2], env + (t[1],)))
    return ('a', debruijn(t[1], env), debruijn(t[2], env))


def K_(N):
    return lam(fresh(), N)


def E_B(k, X):
    if k == 0:
        return app(nv('w'), app(nv('w'), K_(X)))
    b, a = fresh(), fresh()
    VX = lam(a, app(X, E_B(k - 1, nv(a))))
    return lam(b, app(X, E_B(k - 1, VX), E_B(k - 1, nv(b))))


def D_A(k, N):
    if k == 0:
        return app(nv('w'), app(nv('w'), N))
    b, a = fresh(), fresh()
    UN = lam(a, app(N, K_(N), D_A(k - 1, nv(a))))
    return lam(b, app(N, K_(N), E_A(k - 1, UN), D_A(k - 1, nv(b))))


def E_A(k, X):
    if k == 0:
        return app(nv('w'), app(nv('w'), K_(X)))
    b, a = fresh(), fresh()
    CX = lam(a, app(X, D_A(k - 1, nv(a))))
    return lam(b, app(X, E_A(k - 1, CX), D_A(k - 1, nv(b))))


def actual_D(F, j, N):
    """D_j N = G_j (G_j N) with G_j = F^j w, as an actual de Bruijn term."""
    G = iterate(F, j)
    return ('a', G, ('a', G, N))


# ------------------------------------------------------------- words
#
# A word is a tuple of letters (type, level). B has the types E and V; A has
# D, E, U, C and K (K at level 0). The variable at the end is implicit.

def children_B(W):
    """(own nodes, children) of the normal form of the word W."""
    if not W:
        return 1, []
    if W[0] == ('E', 0):
        return 5, [W[1:]]
    args = [()]
    for i, (t, k) in enumerate(W):
        if (t, k) == ('E', 0):
            return 1 + 5 + len(args), [W[i + 1:]] + args
        Y, a = W[i + 1:], args[0]
        if t == 'E':
            args = [(('E', k - 1), ('V', k)) + Y, (('E', k - 1),) + a] + args[1:]
        else:
            args = [(('E', k - 1),) + a] + args[1:]
    return 1 + 1 + len(args), args


def children_A(W):
    if not W:
        return 1, []
    t, k = W[0]
    if t == 'K':
        own, ch = children_A(W[1:])
        return 1 + own, ch
    if (t, k) in (('D', 0), ('E', 0)):
        return (4 if t == 'D' else 5), [W[1:]]
    args = [()]
    for i, (t, k) in enumerate(W):
        if (t, k) in (('D', 0), ('E', 0)):
            return 1 + (4 if t == 'D' else 5) + len(args), [W[i + 1:]] + args
        Y = W[i + 1:]
        if t == 'K':
            args = args[1:]
            if not args:              # not reached under the invariants
                own, ch = children_A(Y)
                return 1 + own, ch
            continue
        a, rest = args[0], args[1:]
        if t == 'D':
            args = [(('K', 0),) + Y, (('E', k - 1), ('U', k)) + Y, (('D', k - 1),) + a] + rest
        elif t == 'E':
            args = [(('E', k - 1), ('C', k)) + Y, (('D', k - 1),) + a] + rest
        elif t == 'U':
            args = [(('K', 0),) + Y, (('D', k - 1),) + a] + rest
        else:
            args = [(('D', k - 1),) + a] + rest
    return 1 + 1 + len(args), args


def var(h, d):
    return ('v', d - 1 - h[1]) if h[0] == 'b' else ('v', d + h[1])


def wv(d):
    return ('v', d + W_)


def apps(t, args):
    for a in args:
        t = ('a', t, a)
    return t


def rebuild_B(W, h, d):
    """The normal form of the word W with variable h, at binder depth d."""
    if not W:
        return var(h, d)
    if W[0] == ('E', 0):
        return ('a', wv(d), ('a', wv(d), ('l', rebuild_B(W[1:], h, d + 1))))
    args = [((), ('b', d))]
    head = None
    for i, (t, k) in enumerate(W):
        if (t, k) == ('E', 0):
            head = ('a', wv(d + 1), ('a', wv(d + 1), ('l', rebuild_B(W[i + 1:], h, d + 2))))
            break
        Y, (a, ha) = W[i + 1:], args[0]
        if t == 'E':
            args = [((('E', k - 1), ('V', k)) + Y, h), ((('E', k - 1),) + a, ha)] + args[1:]
        else:
            args = [((('E', k - 1),) + a, ha)] + args[1:]
    if head is None:
        head = var(h, d + 1)
    return ('l', apps(head, [rebuild_B(x, hx, d + 1) for x, hx in args]))


def rebuild_A(W, h, d):
    if not W:
        return var(h, d)
    t, k = W[0]
    if t == 'K':
        return ('l', rebuild_A(W[1:], h, d + 1))
    if (t, k) == ('D', 0):
        return ('a', wv(d), ('a', wv(d), rebuild_A(W[1:], h, d)))
    if (t, k) == ('E', 0):
        return ('a', wv(d), ('a', wv(d), ('l', rebuild_A(W[1:], h, d + 1))))
    args = [((), ('b', d))]
    head = None
    for i, (t, k) in enumerate(W):
        if (t, k) == ('D', 0):
            head = ('a', wv(d + 1), ('a', wv(d + 1), rebuild_A(W[i + 1:], h, d + 1)))
            break
        if (t, k) == ('E', 0):
            head = ('a', wv(d + 1), ('a', wv(d + 1), ('l', rebuild_A(W[i + 1:], h, d + 2))))
            break
        Y = W[i + 1:]
        if t == 'K':
            args = args[1:]
            if not args:
                return ('l', rebuild_A(Y, h, d + 1))
            continue
        (a, ha), rest = args[0], args[1:]
        if t == 'D':
            args = [((('K', 0),) + Y, h), ((('E', k - 1), ('U', k)) + Y, h), ((('D', k - 1),) + a, ha)] + rest
        elif t == 'E':
            args = [((('E', k - 1), ('C', k)) + Y, h), ((('D', k - 1),) + a, ha)] + rest
        elif t == 'U':
            args = [((('K', 0),) + Y, h), ((('D', k - 1),) + a, ha)] + rest
        else:
            args = [((('D', k - 1),) + a, ha)] + rest
    if head is None:
        head = var(h, d + 1)
    return ('l', apps(head, [rebuild_A(x, hx, d + 1) for x, hx in args]))


def nf_from_words(op, n):
    """The normal form of F^n w, rebuilt from the tree of words (step 2)."""
    if op == 'B':
        return ('l', ('l', ('a', ('a', ('v', 1), ('v', 1)), rebuild_B((('E', n - 1),), ('b', 1), 2))))
    return ('l', ('l', ('a', ('a', ('v', 1), ('l', ('v', 2))), rebuild_A((('D', n - 1),), ('b', 1), 2))))


ROOT = {'A': lambda n: (('D', n - 1),), 'B': lambda n: (('E', n - 1),)}
TOP = {'A': 7, 'B': 6}        # nodes of λy z.y (λu.y) [ ] and λy z.y y [ ]


# ------------------------------------------------------ closed forms

def closed_B(W):
    """The children of W by the closed forms of notes/iterate-normalization.md §3."""
    if not W:
        return []
    if W[0] == ('E', 0):
        return [W[1:]]
    t = next((i for i, x in enumerate(W) if x == ('E', 0)), len(W))
    J = [j for j in range(t) if W[j][0] == 'E']
    first = J[0] if J else t - 1
    out = [tuple(('E', W[p][1] - 1) for p in range(first, -1, -1))]
    for i, j in enumerate(J):
        end = J[i + 1] if i + 1 < len(J) else t - 1
        X = tuple(('E', W[p][1] - 1) for p in range(end, j, -1)) + (('E', W[j][1] - 1),)
        out.append(X + (('V', W[j][1]),) + W[j + 1:])
    if t < len(W):
        out.append(W[t + 1:])
    return sorted(out)


def closed_A(W):
    """The children of W by the closed forms (a1)-(g) of the note, §4. They
    assume the invariants J0-J5."""
    if not W:
        return []
    if W[0][0] == 'K':
        return closed_A(W[1:])
    if W[0] in (('D', 0), ('E', 0)):
        return [W[1:]]
    t = next((i for i, x in enumerate(W) if x in (('D', 0), ('E', 0))), len(W))

    def nxt_k(j):                     # is the letter after position j a K?
        return j + 1 < len(W) and W[j + 1][0] == 'K'

    def pusher(j):
        return W[j][0] in 'DE' or (W[j][0] == 'U' and not nxt_k(j))

    out = []
    first = next(j for j in range(t) if pusher(j))
    out.append(tuple(('D', W[p][1] - 1) for p in range(first, -1, -1) if W[p][0] != 'K'))   # (f)
    for j in range(t):
        ty, k = W[j]
        S = W[j + 1:]
        if ty == 'E':                                                                       # (a1), (a2)
            b = j + 1
            while W[b][0] == 'C':
                b += 1
            top = W[b][1] if not nxt_k(b) else W[b][1] + 1
            out.append(tuple(('D', m) for m in range(top - 1, k - 1, -1)) + (('E', k - 1), ('C', k)) + S)
        elif ty == 'D' and nxt_k(j):                                                        # (d)
            out.append((('D', k), ('E', k - 1), ('U', k)) + S)
        elif ty == 'D':                                                                     # (b), (c)
            out.append((('E', k - 1), ('U', k)) + S)
            out.append(((('D', k - 2),) if j + 1 < t else ()) + (('K', 0),) + S)
        elif ty == 'U' and not nxt_k(j):                                                    # (e)
            out.append(((('D', k - 2),) if j + 1 < t else ()) + (('K', 0),) + S)
    if t < len(W):
        out.append(W[t + 1:])                                                               # (g)
    return sorted(out)


# -------------------------------------------- invariants and measure

def levels(W, skip_k=True):
    return [k for (t, k) in W if not (skip_k and t == 'K')]


def peaks(lv):
    """The peaks of the level path read from the variable end."""
    r = lv[::-1]
    m = len(r)
    return [r[s] for s in range(m)
            if (s == 0 or r[s - 1] < r[s]) and (s == m - 1 or r[s + 1] < r[s])]


def decreasing(p):
    return all(a > b for a, b in zip(p, p[1:]))


def inv_B(W, L):
    """None if W has I0-I3 at levels <= L, else the first property that fails."""
    for (t, k) in W:
        if not ((t == 'E' and 0 <= k <= L) or (t == 'V' and 1 <= k <= L)):
            return 'I0'
    for (t1, k1), (t2, k2) in zip(W, W[1:]):
        if abs(k1 - k2) != 1:
            return 'I1'
        if t2 == 'V' and k2 != k1 + 1:
            return 'I2'
    if not decreasing(peaks(levels(W))):
        return 'I3'
    return None


def inv_A(W, L):
    """None if W has J0-J5 at levels <= L, else the first property that fails."""
    for (t, k) in W:
        if t == 'K':
            if k != 0:
                return 'J0'
        elif not ((t in 'DE' and 0 <= k <= L) or (t in 'UC' and 1 <= k <= L)):
            return 'J0'
    for i in range(len(W) - 1):
        (t1, k1), (t2, k2) = W[i], W[i + 1]
        if t2 == 'K':
            if t1 not in 'DU' or i + 2 >= len(W):
                return 'J4'
            t3, k3 = W[i + 2]
            if t3 not in 'DE' or k3 != k1 + 1:
                return 'J2'
        elif t1 != 'K':
            up = t1 in 'EC'
            if (t2 in 'CU') != up or k2 != (k1 + 1 if up else k1 - 1):
                return 'J2'
    if W and (W[-1][0] in 'EC' or (W[-1][0] == 'K' and len(W) > 1)):
        return 'J5'
    if not decreasing(peaks(levels(W))):
        return 'J3'
    return None


RANK_B = {'V': 0, 'E': 1}
RANK_A = {'C': 1, 'U': 2, 'E': 3, 'D': 4}


def key(W, op):
    if op == 'B':
        return [2 * k + RANK_B[t] for (t, k) in reversed(W)]
    return [0 if t == 'K' else 4 * k + RANK_A[t] for (t, k) in reversed(W)]


def less(Cw, P, op):
    """The measure of step 3: C < P."""
    mc, mp = max(levels(Cw), default=-1), max(levels(P), default=-1)
    if mc != mp:
        return mc < mp
    a, b = key(Cw, op), key(P, op)
    for x, y in zip(a, b):
        if x != y:
            return x < y
    return len(a) < len(b)


CHILDREN = {'A': children_A, 'B': children_B}
CLOSED = {'A': closed_A, 'B': closed_B}
INV = {'A': inv_A, 'B': inv_B}


# --------------------------------------------------------- the tree

class Cycle(Exception):
    pass


class TooMany(Exception):
    pass


def explore(root, children, cap=None):
    """Every word reachable from root, with its own size and children, in an
    order with children first. Cycle if a word reaches itself."""
    info, order, colour = {}, [], {}
    stack = [(root, False)]
    while stack:
        W, post = stack.pop()
        if post:
            colour[W] = 2
            order.append(W)
            continue
        c = colour.get(W)
        if c == 2:
            continue
        if c == 1:
            raise Cycle(W)
        colour[W] = 1
        info[W] = children(W)
        if cap is not None and len(info) > cap:
            raise TooMany(len(info))
        stack.append((W, True))
        stack.extend((K, False) for K in info[W][1])
    return info, order


def nf_size(op, n, children=None):
    info, order = explore(ROOT[op](n), children or CHILDREN[op])
    size = {}
    for W in order:
        own, kids = info[W]
        size[W] = own + sum(size[K] for K in kids)
    return TOP[op] + size[ROOT[op](n)], info


# ----------------------------------------------------------- checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:9s} {detail}', flush=True)


def check_parse():
    lines = (HERE / 'unsettled-13.txt').read_text().splitlines()
    where = {op: [i + 1 for i, s in enumerate(lines) if s.strip() == OPS[op]] for op in OPS}
    ok = all(len(v) == 1 for v in where.values())
    report('parse', ok, f'A at line {where["A"]}, B at line {where["B"]} of unsettled-13.txt')


def check_nbe():
    bad = []
    for op in OPS:
        F = T.parse(OPS[op])
        for n in range(1, 4):
            t = iterate(F, n)
            if nbe(t, 10 ** 6) != C.normalize(t, 10 ** 5, 10 ** 6):
                bad.append((op, n))
    report('nbe', not bad, 'NbE = census.normalize on F^n w, n <= 3, A and B'
           + (f'; differ: {bad}' if bad else ''))


def check_unfold():
    bad, n_checked = [], 0
    x = ('v', X_)
    Kx = ('l', ('v', X_ + 1))
    for op in OPS:
        F = T.parse(OPS[op])
        for j in range(4):
            if op == 'B':
                pairs = [(actual_D(F, j, Kx), E_B(j, nv('x')))]
            else:
                pairs = [(actual_D(F, j, x), D_A(j, nv('x'))), (actual_D(F, j, Kx), E_A(j, nv('x')))]
            for actual, meta in pairs:
                n_checked += 1
                if nbe(actual, 10 ** 8) != nbe(debruijn(meta), 10 ** 8):
                    bad.append((op, j))
    report('unfold', not bad, f'{n_checked} pairs (actual term, meta-term) have one normal form, j <= 3'
           + (f'; differ: {bad}' if bad else ''))


def check_words():
    bad, sizes = [], {}
    for op in OPS:
        F = T.parse(OPS[op])
        for n in range(1, 5):
            t = nbe(iterate(F, n), 10 ** 8)
            r = nf_from_words(op, n)
            s, _ = nf_size(op, n)
            sizes[op, n] = s
            if r != t or s != C.size(t):
                bad.append((op, n))
    report('words', not bad, 'the tree of words rebuilds nf(F^n w) term for term, n <= 4; sizes '
           + ', '.join(f'{op}{n}={sizes[op, n]}' for op, n in sorted(sizes)))


def check_reach(R):
    for op in OPS:
        t0 = time.time()
        bad_inv, bad_closed, bad_measure, words, edges, longest = [], [], [], 0, 0, 0
        try:
            for n in range(1, R + 1):
                info, _ = explore(ROOT[op](n), CHILDREN[op])
                words, longest = len(info), max(len(W) for W in info)
                for W, (_, kids) in info.items():
                    if INV[op](W, n - 1):
                        bad_inv.append((n, W, INV[op](W, n - 1)))
                    if CLOSED[op](W) != sorted(kids):
                        bad_closed.append((n, W))
                    for K in kids:
                        edges += 1
                        if not less(K, W, op):
                            bad_measure.append((n, W, K))
            ok = not (bad_inv or bad_closed or bad_measure)
            detail = (f'{op}: n <= {R}; at n = {R} {words} words, longest {longest} letters; '
                      f'{edges} edges for all n; invariant failures {len(bad_inv)}, '
                      f'closed-form failures {len(bad_closed)}, measure failures {len(bad_measure)}; '
                      f'no cycle; {time.time() - t0:.1f}s')
        except Cycle as e:
            ok, detail = False, f'{op}: a word reaches itself: {e}'
        report('reach', ok, detail)
        for item in (bad_inv + bad_closed + bad_measure)[:3]:
            print('      ', item)


LETTERS = {'B': lambda L: [('E', k) for k in range(L + 1)] + [('V', k) for k in range(1, L + 1)],
           'A': lambda L: ([('K', 0)] + [(t, k) for t in 'DE' for k in range(L + 1)]
                           + [(t, k) for t in 'UC' for k in range(1, L + 1)])}


def local_ok(op, Q):
    """The invariants on the last letters of the prefix Q (pruning only)."""
    if len(Q) < 2:
        return True
    (t1, k1), (t2, k2) = Q[-2], Q[-1]
    if op == 'B':
        return abs(k1 - k2) == 1 and (t2 != 'V' or k2 == k1 + 1)
    if t2 == 'K':
        return t1 in 'DU'
    if t1 == 'K':
        if len(Q) < 3:
            return True
        return t2 in 'DE' and k2 == Q[-3][1] + 1
    up = t1 in 'EC'
    return (t2 in 'CU') == up and k2 == (k1 + 1 if up else k1 - 1)


def interior_peaks_rise(lv):
    """Read from the left, the peaks before the last letter rise strictly."""
    last = None
    for s in range(len(lv) - 1):
        if (s == 0 or lv[s - 1] < lv[s]) and lv[s + 1] < lv[s]:
            if last is not None and lv[s] <= last:
                return False
            last = lv[s]
    return True


def words_with_invariants(op, L):
    """Every word with levels <= L that has the invariants. The length lemma
    bounds such words by L^2 + L + 1 letters other than K, and as many K plus one."""
    cap = L * L + L + 1 if op == 'B' else 2 * (L * L + L + 1) + 1
    letters = LETTERS[op](L)
    stack = [()]
    while stack:
        P = stack.pop()
        if P and not INV[op](P, L):
            yield P
        if len(P) >= cap:
            continue
        for x in letters:
            Q = P + (x,)
            if local_ok(op, Q) and interior_peaks_rise(levels(Q)):
                stack.append(Q)


def check_closure(Lmax):
    for op in OPS:
        for L in range(1, Lmax + 1):
            t0 = time.time()
            total, bad = 0, []
            for W in words_with_invariants(op, L):
                total += 1
                kids = CHILDREN[op](W)[1]
                if CLOSED[op](W) != sorted(kids):
                    bad.append(('closed form', W))
                for K in kids:
                    if INV[op](K, L):
                        bad.append(('invariant ' + INV[op](K, L), W, K))
                    if not less(K, W, op):
                        bad.append(('measure', W, K))
            report('closure', not bad, f'{op}, levels <= {L}: {total} words with the invariants; '
                   f'{len(bad)} failures among their children; {time.time() - t0:.1f}s')
            for item in bad[:3]:
                print('      ', item)


def check_sizes(N):
    for op in OPS:
        out = []
        for n in range(1, N + 1):
            s, info = nf_size(op, n)
            digits = len(str(s)) if s.bit_length() < 4000 else f'~{int(s.bit_length() * 0.30103)}'
            shown = str(s) if s.bit_length() < 64 else f'{digits} digits'
            out.append(f'n={n}: {shown} ({len(info)} words)')
        report('sizes', True, f'{op}: ' + '; '.join(out))


def mutated_B(kind):
    def children(W):
        if not W:
            return 1, []
        if W[0] == ('E', 0):
            return 5, [W[1:]]
        args = [()]
        for i, (t, k) in enumerate(W):
            if (t, k) == ('E', 0):
                return 6 + len(args), [W[i + 1:]] + args
            Y, a = W[i + 1:], args[0]
            if t == 'E':
                e = k if kind == 'E pushes E_k V_k' else k - 1
                args = [(('E', e), ('V', k)) + Y, (('E', k - 1),) + a] + args[1:]
            else:
                e = k if kind == 'V prefixes E_k' else k - 1
                args = [(('E', e),) + a] + args[1:]
        return 2 + len(args), args
    return children


def mutated_A(kind):
    def children(W):
        if not W:
            return 1, []
        t, k = W[0]
        if t == 'K':
            own, ch = children(W[1:])
            return 1 + own, ch
        if (t, k) in (('D', 0), ('E', 0)):
            return 4, [W[1:]]
        args = [()]
        for i, (t, k) in enumerate(W):
            if (t, k) in (('D', 0), ('E', 0)):
                return 5 + len(args), [W[i + 1:]] + args
            Y = W[i + 1:]
            if t == 'K':
                if kind != 'K keeps its argument':
                    args = args[1:]
                if not args:
                    own, ch = children(Y)
                    return 1 + own, ch
                continue
            a, rest = args[0], args[1:]
            e = k if kind == 'D pushes E_k U_k' else k - 1
            if t == 'D':
                args = [(('K', 0),) + Y, (('E', e), ('U', k)) + Y, (('D', k - 1),) + a] + rest
            elif t == 'E':
                args = [(('E', k - 1), ('C', k)) + Y, (('D', k - 1),) + a] + rest
            elif t == 'U':
                args = [(('K', 0),) + Y, (('D', k - 1),) + a] + rest
            else:
                args = [(('D', k - 1),) + a] + rest
        return 2 + len(args), args
    return children


def check_controls():
    F = T.parse('λx.x')
    omega = T.parse('(λx.x x) (λx.x x)')
    try:
        nbe(omega, 10 ** 4)
        budget_ok = False
    except OutOfBudget:
        budget_ok = True
    ident_ok = all(nbe(iterate(F, n), 100) == ('v', W_) for n in range(1, 6))
    report('controls', budget_ok and ident_ok, 'NbE stops at its budget on Ω; F^n w = w for F = λx.x, n <= 5')
    mutations = [('B', 'V prefixes E_k', mutated_B('V prefixes E_k')),
                 ('B', 'E pushes E_k V_k', mutated_B('E pushes E_k V_k')),
                 ('A', 'K keeps its argument', mutated_A('K keeps its argument')),
                 ('A', 'D pushes E_k U_k', mutated_A('D pushes E_k U_k'))]
    for op, name, children in mutations:
        caught = None
        for n in range(2, 6):           # the true trees have at most 200 words here
            try:
                info, _ = explore(ROOT[op](n), children, cap=5000)
            except Cycle:
                caught = f'a word reaches itself at n = {n}'
                break
            except TooMany:
                caught = f'over 5000 words at n = {n}, where the true tree has {len(explore(ROOT[op](n), CHILDREN[op])[0])}'
                break
            for W, (_, kids) in info.items():
                if INV[op](W, n - 1):
                    caught = f'invariant {INV[op](W, n - 1)} at n = {n}'
                    break
                if any(not less(K, W, op) for K in kids):
                    caught = f'measure at n = {n}'
                    break
            if caught:
                break
        report('controls', caught is not None, f'mutation of {op} "{name}": '
               + (f'caught ({caught})' if caught else 'NOT caught'))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--reach', type=int, default=7)
    ap.add_argument('--closure', type=int, default=3)
    ap.add_argument('--sizes', type=int, default=7)
    ap.add_argument('--only', default='')
    a = ap.parse_args()
    only = set(a.only.split(',')) if a.only else None
    plan = [('parse', check_parse), ('nbe', check_nbe), ('unfold', check_unfold),
            ('words', check_words), ('reach', lambda: check_reach(a.reach)),
            ('closure', lambda: check_closure(a.closure)), ('sizes', lambda: check_sizes(a.sizes)),
            ('controls', check_controls)]
    for name, f in plan:
        if only is None or name in only:
            f()
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS')
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 7)
    threading.stack_size(1 << 29)
    box = []
    th = threading.Thread(target=lambda: box.append(main()))
    th.start()
    th.join()
    sys.exit(box[0] if box else 1)
