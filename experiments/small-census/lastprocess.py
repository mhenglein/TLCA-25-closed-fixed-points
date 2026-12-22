#!/usr/bin/env python3
"""LASTPROCESS, a weight that closes the last derived word process (#179).

notes/word-families.md leaves one derived word process through size 14
without an argument at every level:

  F = λx y z.y (λu.y) (x (x (λu.z)))       NEED

notes/last-process.md shows that its tree of words is finite at every level n.
Lemma K drops the letter K: a map φ sends each tidy word to a word without K,
and the children of the word, in order, to the children of its image. Lemma C
lists the children of a word without K. Lemma W gives every word without K a
weight Φ, a sum over its letters, and the pair (top level, Φ) falls along
every edge. So F^n w has a normal form for every n, and Lemma O gives F
infinitely many closed fixed classes. The script imports wordmultisets.py,
and through it wordweights.py, wordchains.py, wordlevels.py and wordproc.py,
all unchanged.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  rules     wordproc.py derives the rules of the note for F, the root at level
            n is Dk_(n-1) for n <= R, NEED is yes, and the tree of words
            rebuilds nf(F^n w) for n <= 3
  image     Lemma K: every tidy word with levels <= L and length <= M has tidy
            children, as wordproc.py reads them, and φ sends them, in order,
            to the children of its image
  children  Lemma C: every word without K with levels <= L and length <= M has
            exactly the children that the lemma lists, in order
  weight    Lemma W on the same words: each call in the definition of the
            weight goes down in the order of the note, the three identities
            hold on every edge, and the rank (top level, Φ) falls
  reached   for n <= R, every word reached from the root is tidy, φ sends its
            children to those of its image, and the rank of the image falls
            along every edge; 2, 5, 10, 16, 37, 108, 493, 3,239 and 27,934
            words for n <= 9
  sample    Lemmas C and W on S random words without K, with levels <= 12 and
            length <= 16, seed 1

Usage:
  python3 lastprocess.py [--levels L] [--length M] [--reach R] [--sample S]
                                     the checks; L = 3, M = 6, R = 9, S = 20000
  python3 lastprocess.py --weight 'd3 g2 d1 d0 g1'
                                     the weights of the letters of a word
                                     without K, and its children with their ranks
"""

import argparse
import importlib.util
import itertools
import pathlib
import random
import sys
import threading
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


WM = _load('wordmultisets', HERE / 'wordmultisets.py')
WP, T = WM.WP, WM.T
NEED = WP.NEED

OP = 'λx y z.y (λu.y) (x (x (λu.z)))'
RULES = {'K': (1, 'X', ()),
         'Gk': (1, 'X', (((('Dk', -1),), 0),)),
         'Dk': (1, 'X', (((('Dk', -1), ('K', None), ('Gk', 0)), 'X'), ((('Dk', -1),), 0)))}
SIZES = [2, 5, 10, 16, 37, 108, 493, 3239, 27934, 290968]
K = ('K', None)


# ------------------------------------------------------ Lemma K: dropping K

def tidy(W):
    """Every K after the first letter sits in a factor Dk_(k-1) K Gk_k."""
    for i in range(1, len(W)):
        if W[i] == K:
            if i + 1 >= len(W):
                return False
            (d, j), (g, k) = W[i - 1], W[i + 1]
            if not (d == 'Dk' and g == 'Gk' and j == k - 1):
                return False
    return True


def b(k):
    """The word that d_k builds in front of the rest: g_(k-1) g_k, or d0 g1."""
    return (('g', k - 1), ('g', k)) if k >= 2 else (('d', 0), ('g', 1))


def phi(W):
    """The image of a tidy word: drop a first K, write b_k for each factor
    Dk_(k-1) K Gk_k, and d_j and g_j for the other letters Dk_j and Gk_j."""
    out, i = [], 1 if W[:1] == (K,) else 0
    while i < len(W):
        kd, k = W[i]
        if kd == 'Dk' and i + 1 < len(W) and W[i + 1] == K:
            out += b(W[i + 2][1])
            i += 3
        else:
            out.append(('d' if kd == 'Dk' else 'g', k))
            i += 1
    return tuple(out)


# ------------------------------------- the reading of words without K, Lemma C

def read(V):
    """The children of a word without K, by its rules: g_k takes a and pushes
    d_(k-1) a; d_k with k >= 1 takes a and pushes b_k R, then d_(k-1) a, in
    front of the stack; d0 is a stop."""
    stack = []
    for i, (kd, k) in enumerate(V):
        R = V[i + 1:]
        if kd == 'd' and k == 0:
            return [R] + stack
        a = stack.pop(0) if stack else ()
        if kd == 'g':
            stack = [(('d', k - 1),) + a] + stack
        else:
            stack = [b(k) + R, (('d', k - 1),) + a] + stack
    return stack


def front(V):
    """The leading run of g letters, then the first d letter if its level is >= 1."""
    out = []
    for kd, k in V:
        if kd == 'd' and k == 0:
            break
        out.append((kd, k))
        if kd == 'd':
            break
    return tuple(out)


def mirror(s):
    """d_(k-1) for each letter of level k of s, in reverse order."""
    return tuple(('d', k - 1) for _, k in reversed(s))


def stop_place(V):
    return next((i for i, x in enumerate(V) if x == ('d', 0)), len(V))


def closed_form(V):
    """Lemma C: the rest after the first d0, if there is one; the child
    mirror(front(R)) b_k R of each d_k with k >= 1 before it, the last first;
    then mirror(front(V)), if the front of V is not empty."""
    p = stop_place(V)
    out = [V[p + 1:]] if p < len(V) else []
    for i in reversed(range(p)):
        if V[i][0] == 'd':
            R = V[i + 1:]
            out.append(mirror(front(R)) + b(V[i][1]) + R)
    if front(V):
        out.append(mirror(front(V)))
    return out


# -------------------------------------------------------- Lemma W: the weight

def calls(j, s):
    """The pairs (level, front) whose weights the weight of d_j adds, when the
    front of the rest after d_j is s: one for each letter of mirror(s), with
    the front of what follows that letter in the child mirror(s) b_j R."""
    m = mirror(s)
    return [(y, front(m[l + 1:]) if l + 1 < len(m) else front(b(j) + s))
            for l, (_, y) in enumerate(m)]


MEMO = {}


def w(j, s):
    """The weight of d_j when the front of the rest after it is s. d0 weighs 1."""
    if j == 0:
        return 1
    v = MEMO.get((j, s))
    if v is None:
        v = 1 + (j == 1) + sum(w(y, ctx) for y, ctx in calls(j, s))
        MEMO[(j, s)] = v
    return v


def key(j, s):
    """The order in which the calls go down: the top level of d_j and s, then
    j plus the level of the first letter of s (0 if s is empty)."""
    return (max([j] + [k for _, k in s]), j + (s[0][1] if s else 0))


def weights(V):
    return [0 if kd == 'g' else w(k, front(V[i + 1:])) for i, (kd, k) in enumerate(V)]


def Phi(V):
    return sum(weights(V))


def top(V):
    return max((k for _, k in V), default=0)


def rank(V):
    return (top(V), Phi(V))


def identities(V):
    """The identities of Lemma W on the edges of V. Returns the failures."""
    bad = []
    ws = weights(V)
    t = top(V)
    p = stop_place(V)
    if p < len(V) and Phi(V[p + 1:]) != sum(ws) - sum(ws[:p + 1]):
        bad.append('stop child')
    for i in range(p):
        if V[i][0] == 'd':
            R = V[i + 1:]
            C = mirror(front(R)) + b(V[i][1]) + R
            if Phi(R) != sum(ws[i + 1:]) or Phi(C) != ws[i] + Phi(R) - 1 or top(C) > t:
                bad.append(f'child of the d at place {i + 1}')
    if front(V) and top(mirror(front(V))) >= t:
        bad.append('mirror child')
    return bad


# ---------------------------------------------------------------- words

def fmt(V):
    return ' '.join('K' if kd == 'K' else f'{kd}{k}' for kd, k in V) or '·'


def parse_word(text):
    out = []
    for tok in text.split():
        if tok[0] not in 'dg' or not tok[1:].isdigit() or (tok[0] == 'g' and int(tok[1:]) == 0):
            raise SystemExit(f'not a letter without K: {tok} (use d0, d1, …, g1, g2, …)')
        out.append((tok[0], int(tok[1:])))
    return tuple(out)


def all_words(alphabet, M):
    for n in range(M + 1):
        yield from itertools.product(alphabet, repeat=n)


def kfree_alphabet(L):
    return [('d', j) for j in range(L + 1)] + [('g', j) for j in range(1, L + 1)]


# ---------------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


def check_rules(F, proc, R):
    bad = [] if proc.tpl == RULES else [f'rules {proc.tpl}']
    for n in range(1, R + 1):
        if proc.roots(n) != [(('Dk', n - 1),)]:
            bad.append(f'root at n = {n}: {[fmt(r) for r in proc.roots(n)]}')
    need = bool(NEED.certificate(F))
    rebuilt = WM.rebuilds(F, proc)
    report('rules', not bad and need and rebuilt,
           f'{OP}: ' + ('rules as in the note, root Dk_(n-1) for n <= ' + str(R) if not bad else '; '.join(bad[:3]))
           + f', NEED {"yes" if need else "not shown"}, nf(F^n w) rebuilt for n <= 3: {"yes" if rebuilt else "NO"}')


def check_image(proc, L, M):
    alphabet = [K] + [('Dk', j) for j in range(L + 1)] + [('Gk', j) for j in range(1, L + 1)]
    words = edges = 0
    bad = []
    for W in all_words(alphabet, M):
        if not tidy(W):
            continue
        words += 1
        kids = proc.children(W)[1]
        edges += len(kids)
        if not all(tidy(C) for C in kids):
            bad.append(f'{fmt(W)} has a child that is not tidy')
        elif [phi(C) for C in kids] != read(phi(W)):
            bad.append(f'{fmt(W)}: φ of its children {[fmt(phi(C)) for C in kids]}, '
                       f'children of {fmt(phi(W))} {[fmt(C) for C in read(phi(W))]}')
    report('image', not bad, f'levels <= {L}, length <= {M}: {words} tidy words, {edges} edges'
           + ('; ' + '; '.join(bad[:3]) if bad else ''))


def check_children(L, M):
    words = edges = 0
    bad = []
    for V in all_words(kfree_alphabet(L), M):
        words += 1
        kids = read(V)
        edges += len(kids)
        if kids != closed_form(V):
            bad.append(f'{fmt(V)}: {[fmt(C) for C in kids]}, not {[fmt(C) for C in closed_form(V)]}')
    report('children', not bad, f'levels <= {L}, length <= {M}: {words} words without K, {edges} edges'
           + ('; ' + '; '.join(bad[:3]) if bad else ''))


def calls_go_down():
    """Every call made while computing the weights so far goes down in the order."""
    n, bad = 0, []
    for (j, s) in list(MEMO):
        for y, ctx in calls(j, s):
            if y >= 1:
                n += 1
                if not key(y, ctx) < key(j, s):
                    bad.append(f'w(d{j} | {fmt(s)}) calls w(d{y} | {fmt(ctx)})')
    return n, bad


def check_weight(L, M):
    words = edges = 0
    bad = []
    for V in all_words(kfree_alphabet(L), M):
        words += 1
        bad += [f'{fmt(V)}: {x}' for x in identities(V)]
        r = rank(V)
        for C in read(V):
            edges += 1
            if not rank(C) < r:
                bad.append(f'{fmt(V)} {r} -> {fmt(C)} {rank(C)}')
    n, down = calls_go_down()
    bad += down
    report('weight', not bad, f'levels <= {L}, length <= {M}: {words} words, {edges} edges, {len(MEMO)} weights '
           f'computed with {n} calls' + ('; the identities hold, the rank falls along every edge, and every call '
                                         'goes down' if not bad else '; ' + '; '.join(bad[:3])))


def heights(info):
    """The longest path down from each word reached, in edges. The words
    reached form a finite graph without cycles, since explore found none."""
    memo = {}
    for W0 in info:
        stack = [W0]
        while stack:
            W = stack[-1]
            if W in memo:
                stack.pop()
                continue
            kids = info[W][1]
            pending = [C for C in kids if C not in memo]
            if pending:
                stack += pending
            else:
                memo[W] = 1 + max(memo[C] for C in kids) if kids else 0
                stack.pop()
    return memo


def check_reached(proc, R):
    sizes, edges, longest, top_phi = [], 0, [], []
    bad = []
    for n in range(1, R + 1):
        try:
            info, _ = proc.explore(proc.roots(n), 10 ** 7)
        except (WM.NB.Cycle, WM.NB.TooMany, WP.TooLong) as e:
            bad.append(f'n = {n}: {type(e).__name__}')
            break
        sizes.append(len(info))
        biggest = 0
        for W, (_, kids) in info.items():
            if not tidy(W):
                bad.append(f'n = {n}: {fmt(W)} is not tidy')
                continue
            V = phi(W)
            if [phi(C) for C in kids] != read(V):
                bad.append(f'n = {n}: {fmt(W)}: φ does not send its children to those of {fmt(V)}')
            r = rank(V)
            biggest = max(biggest, r[1])
            for C in kids:
                edges += 1
                if not rank(phi(C)) < r:
                    bad.append(f'n = {n}: {fmt(W)} {r} -> {fmt(C)} {rank(phi(C))}')
        top_phi.append(biggest)
        longest.append(heights(info)[proc.roots(n)[0]])
    ok = not bad and sizes == SIZES[:len(sizes)]
    report('reached', ok, f'n <= {R}: words {sizes}, {edges} edges in all'
           + ('; every word is tidy, φ sends the children of each to those of its image, and the rank of the '
              'image falls along every edge' if not bad else '; ' + '; '.join(bad[:3]))
           + f'; largest Φ {top_phi}; longest paths from the root {longest} edges')


def check_sample(S):
    rng = random.Random(1)
    edges = 0
    bad = []
    for _ in range(S):
        V = tuple(('d', 0) if rng.random() < 0.1 else (rng.choice('dg'), rng.randint(1, 12))
                  for _ in range(rng.randint(1, 16)))
        kids = read(V)
        if kids != closed_form(V):
            bad.append(f'{fmt(V)}: children not as in Lemma C')
        bad += [f'{fmt(V)}: {x}' for x in identities(V)]
        r = rank(V)
        for C in kids:
            edges += 1
            if not rank(C) < r:
                bad.append(f'{fmt(V)} {r} -> {fmt(C)} {rank(C)}')
    n, down = calls_go_down()
    bad += down
    report('sample', not bad, f'{S} random words without K, levels <= 12, length <= 16, seed 1: {edges} edges, '
           f'{len(MEMO)} weights computed so far'
           + ('; Lemma C and the identities hold, the rank falls along every edge, and every call goes down'
              if not bad else '; ' + '; '.join(bad[:3])))


def show_weight(text):
    V = parse_word(text)
    ws = weights(V)
    print(f'{fmt(V)}: weights {ws}, Φ = {sum(ws)}, top level {top(V)}, rank {rank(V)}')
    for C in read(V):
        print(f'  -> {fmt(C)}  rank {rank(C)}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--levels', type=int, default=3)
    ap.add_argument('--length', type=int, default=6)
    ap.add_argument('--reach', type=int, default=9)
    ap.add_argument('--sample', type=int, default=20000)
    ap.add_argument('--weight', metavar='WORD')
    cfg = ap.parse_args()
    if cfg.weight:
        show_weight(cfg.weight)
        return 0
    t0 = time.time()
    F = T.parse(OP)
    proc = WP.derive(F)
    check_rules(F, proc, cfg.reach)
    check_image(proc, cfg.levels, cfg.length)
    check_children(cfg.levels, cfg.length)
    check_weight(cfg.levels, cfg.length)
    check_reached(proc, cfg.reach)
    check_sample(cfg.sample)
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS, {time.time() - t0:.1f}s')
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 6)
    threading.stack_size(1 << 27)
    box = []
    th = threading.Thread(target=lambda: box.append(main()))
    th.start()
    th.join()
    sys.exit(box[0] if box else 1)
