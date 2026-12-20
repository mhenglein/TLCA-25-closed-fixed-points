#!/usr/bin/env python3
"""WORDFAMILIES, the words reached in three word processes, by family (#178).

notes/derived-corpus.md leaves two derived word processes with NEED that no
order on letters closes, and notes/letter-multisets.md leaves two passing
processes without NEED (#177). For three of the four, notes/word-families.md
lists every word reached, in a few families with the levels as parameters:

  A4  λx y z.y y (λu.x (x (λv.z)))      NEED
  L1  λx y z u.y y (x (x (λv.z)))       no NEED
  L2  λx y z u.y (λv.y) (x (x z))       no NEED

For each family word the note reads off its children, which are family words
again, and gives a rank that falls along every edge. The root at level n is
a family word, so every tree of words is finite, and Lemma U gives a normal
form of F^n w for every n. With NEED, Lemma O gives A4 infinitely many closed
fixed classes. The script imports wordmultisets.py, and through it
wordweights.py, wordchains.py, wordlevels.py and wordproc.py, all unchanged.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  rules    for each process: the rules that wordproc.py derives are those of
           the note, the root at level n is the family word that the note
           names (n <= N), NEED is as the note says, and the tree of words
           rebuilds nf(F^n w) for n <= 3
  reading  every family word with parameters <= N has exactly the children
           that the note lists, in order, and no two family names spell
           the same word
  rank     the rank of the note falls along each of these edges
  reached  for n <= N, the words reached from the root are exactly the
           family words that the listed children reach from the root, and
           their number is n + 8 (L1) or n + 11 (L2) for n >= 3, and
           3(n-1)(n-2)/2 + 8 (A4) for n >= 4
  order    L2: every family edge falls in the multiset order of Theorem M
           with Gk < Gv < Dv < Dk; A4 and L1: some family edge puts letters
           in, so no order in which taking letters out makes a word smaller
           closes them
  open     λx y z.y (λu.y) (x (x (λu.z))), the one derived process with
           NEED left open, with NEED: for n <= R its tree is finite, with
           2, 5, 10, 16, 37, 108, 493, 3,239 and 27,934 words for n <= 9;
           R = 9 by default, and n = 10 takes about 1 GB

Usage:
  python3 wordfamilies.py [--levels N] [--open R]
                                           the checks; N = 30, R = 9
  python3 wordfamilies.py --show A4 4      the tree at level n, by family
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


WM = _load('wordmultisets', HERE / 'wordmultisets.py')
WP, T = WM.WP, WM.T
NEED = WP.NEED

K = ('K', None)


def run(kind, levels):
    return tuple((kind, j) for j in levels)


def kd_run(levels):
    """K Dk_j for each level j, in the order given."""
    return tuple(x for j in levels for x in (K, ('Dk', j)))


def down(a, b):
    return range(a, b - 1, -1)


def up_to(a, b):
    return range(a, b + 1)


# ------------------------------------------------------------ the families

class A4:
    """λx y z.y y (λu.x (x (λv.z))). Gk_k with a: K Dk_(k-1) a. Dk_k with a:
    K Dk_(k-1) Gk_k rest, then K Dk_(k-1) a. Root Dk_(n-1).

    E      the empty word
    D a    Dk_a                                        a >= 0
    S a b  K Dk_a ... K Dk_b Gk_(b+1) ... Gk_(a+1)     0 <= b <= a
    G m    Gk_1 ... Gk_m                               m >= 1
    V a b  K Dk_a ... K Dk_b                           0 <= b <= a
    U c d  K Dk_c ... K Dk_d                           0 <= c < d
    """
    key = 'A4'
    op = 'λx y z.y y (λu.x (x (λv.z)))'
    need = True
    rules = {'K': (1, 'X', ()),
             'Gk': (1, 'X', (((('K', None), ('Dk', -1)), 0),)),
             'Dk': (1, 'X', (((('K', None), ('Dk', -1), ('Gk', 0)), 'X'), ((('K', None), ('Dk', -1)), 0)))}
    order = None

    @staticmethod
    def names(N):
        """Every name whose words have levels <= N."""
        out = [('E',)]
        out += [('D', a) for a in range(N + 1)]
        out += [('S', a, b) for a in range(N) for b in range(a + 1)]
        out += [('G', m) for m in range(1, N + 1)]
        out += [('V', a, b) for a in range(N + 1) for b in range(a + 1)]
        out += [('U', c, d) for d in range(N + 1) for c in range(d)]
        return out

    @staticmethod
    def word(x):
        t = x[0]
        if t == 'E':
            return ()
        if t == 'D':
            return (('Dk', x[1]),)
        if t == 'S':
            a, b = x[1:]
            return kd_run(down(a, b)) + run('Gk', up_to(b + 1, a + 1))
        if t == 'G':
            return run('Gk', up_to(1, x[1]))
        if t == 'V':
            return kd_run(down(x[1], x[2]))
        return kd_run(up_to(x[1], x[2]))

    @staticmethod
    def up(c, d):
        """K Dk_c ... K Dk_d: U c d, or V c c when c = d."""
        return ('U', c, d) if c < d else ('V', c, c)

    @classmethod
    def kids(cls, x):
        t = x[0]
        if t == 'E':
            return []
        if t == 'D':
            a = x[1]
            return [('E',)] if a == 0 else [('S', a - 1, a - 1), ('V', a - 1, a - 1)]
        if t == 'S':
            a, b = x[1:]
            if b:
                return [('S', a, b - 1), cls.up(b - 1, a - 1)]
            return [('G', a + 1)] + ([cls.up(0, a - 1)] if a else [])
        if t == 'G':
            return [('V', x[1] - 1, 0)]
        if t == 'V':
            a, b = x[1:]
            if b:
                return [('S', b - 1, b - 1), cls.up(b - 1, a - 1)]
            return [('E',)] + ([cls.up(0, a - 1)] if a else [])
        c, d = x[1:]
        if c:
            return [('S', d - 1, d - 1), ('V', d - 1, c - 1)]
        return [cls.up(1, d)]

    @staticmethod
    def rank(x):
        """The top level of the word, then a rank inside that level."""
        t = x[0]
        if t == 'E':
            return (-1, 0)
        if t == 'D':
            return (x[1], 3 * x[1] + 3)
        if t == 'S':
            return (x[1] + 1, x[2] + 1)
        if t == 'G':
            return (x[1], 0)
        if t == 'V':
            return (x[1], x[1] + 2) if x[1] == x[2] else (x[1], 0)
        c, d = x[1:]
        return (d, 2 * d + 2 - c)

    @staticmethod
    def root(n):
        return ('D', n - 1)

    @staticmethod
    def size(n):
        """The words reached at level n: checked, not proved."""
        return [2, 5, 10][n - 1] if n <= 3 else 3 * (n - 1) * (n - 2) // 2 + 8


class L1:
    """λx y z u.y y (x (x (λv.z))). Gk_k with a, b: Dk_(k-1) a. Dk_k with
    a, b: Dk_(k-1) Gk_k rest. Root Dk_(n-1). With t >= 1 the level of the
    root:

    E, C, B, A    the empty word, Dk0, Gk1 Dk0, Dk0 Gk1 Dk0
    D t           Dk_t
    P t j         Dk_(t-1) ... Dk_j Gk_(j+1) ... Gk_t      0 <= j <= t - 1
    G t           Gk_1 ... Gk_t
    R t           Dk_(t-1) ... Dk_0                        t >= 2
    A' t, B' t    Dk0 Gk1 Dk0 Gk_1 ... Gk_t, Gk1 Dk0 Gk_1 ... Gk_t   t >= 2
    """
    key = 'L1'
    op = 'λx y z u.y y (x (x (λv.z)))'
    need = False
    rules = {'K': (1, 'X', ()),
             'Gk': (2, 'X', (((('Dk', -1),), 0),)),
             'Dk': (2, 'X', (((('Dk', -1), ('Gk', 0)), 'X'),))}
    order = None
    FIXED = {'E': (), 'C': (('Dk', 0),), 'B': (('Gk', 1), ('Dk', 0)),
             'A': (('Dk', 0), ('Gk', 1), ('Dk', 0))}
    RANK = {'E': 0, 'C': 1, 'B': 2, 'A': 3, 'R': 4, 'G': 5, "B'": 6, "A'": 7}

    @staticmethod
    def names(N):
        out = [(f,) for f in L1.FIXED]
        for t in range(1, N + 1):
            out += [('D', t)] + [('P', t, j) for j in range(t)] + [('G', t)]
            if t >= 2:
                out += [('R', t), ("A'", t), ("B'", t)]
        return out

    @staticmethod
    def word(x):
        t = x[0]
        if t in L1.FIXED:
            return L1.FIXED[t]
        if t == 'D':
            return (('Dk', x[1]),)
        if t == 'P':
            s, j = x[1:]
            return run('Dk', down(s - 1, j)) + run('Gk', up_to(j + 1, s))
        G = run('Gk', up_to(1, x[1]))
        if t == 'G':
            return G
        if t == 'R':
            return run('Dk', down(x[1] - 1, 0))
        if t == "A'":
            return L1.FIXED['A'] + G
        return L1.FIXED['B'] + G

    @staticmethod
    def kids(x):
        t = x[0]
        if t == 'E':
            return []
        if t == 'C':
            return [('E',)]
        if t == 'B':
            return [('E',), ('C',)]
        if t == 'A':
            return [('B',)]
        s = x[1]
        if t == 'D':
            return [('P', s, s - 1)]
        if t == 'P':
            j = x[2]
            if j:
                return [('P', s, j - 1)]
            return [('G', s), ("A'", s)] if s >= 2 else [('G', 1)]
        if t == 'G':
            return [('R', s)] if s >= 2 else [('C',)]
        if t == 'R':
            return [('E',), ('A',)]
        if t == "A'":
            return [("B'", s)]
        return [('G', s), ('C',)]

    @staticmethod
    def rank(x):
        t = x[0]
        if t == 'D':
            return (8 + x[1],)
        if t == 'P':
            return (8 + x[2],)
        return (L1.RANK[t],)

    @staticmethod
    def root(n):
        return ('C',) if n == 1 else ('D', n - 1)

    @staticmethod
    def size(n):
        return [2, 5][n - 1] if n <= 2 else n + 8


class L2:
    """λx y z u.y (λv.y) (x (x z)). Gk_k with a, b: Dv_(k-1) a. Gv_k with
    a, b: K rest, then Dv_(k-1) a. Dk_k with a, b: Dk_(k-1) Gk_k rest. Dv_k
    with a, b: K rest, then Dk_(k-1) Gv_k rest. Root Dv_(n-1). With t >= 1
    the level of the root:

    E, Kw, C, KC, B, A   the empty word, K, Dv0, K Dv0, Gv1 Dv0, Dk0 Gv1 Dv0
    D t                  Dv_t
    Q t j                Dv_(t-1) ... Dv_(j+1) Dk_j Gk_(j+1) ... Gk_(t-1) Gv_t
                                                          0 <= j <= t - 1
    H t                  Gk_1 ... Gk_(t-1) Gv_t
    R t                  Dv_(t-1) ... Dv_0                t >= 2
    KH t, B' t, A' t     K Dk0, Gv1 Dk0, Dk0 Gv1 Dk0, each followed by H t
                                                          t >= 2
    """
    key = 'L2'
    op = 'λx y z u.y (λv.y) (x (x z))'
    need = False
    rules = {'K': (1, 'X', ()),
             'Gv': (2, 'X', (((('K', None),), 'X'), ((('Dv', -1),), 0))),
             'Dv': (2, 'X', (((('K', None),), 'X'), ((('Dk', -1), ('Gv', 0)), 'X'))),
             'Gk': (2, 'X', (((('Dv', -1),), 0),)),
             'Dk': (2, 'X', (((('Dk', -1), ('Gk', 0)), 'X'),))}
    order = ('Gk', 'Gv', 'Dv', 'Dk')
    FIXED = {'E': (), 'Kw': (K,), 'C': (('Dv', 0),), 'KC': (K, ('Dv', 0)),
             'B': (('Gv', 1), ('Dv', 0)), 'A': (('Dk', 0), ('Gv', 1), ('Dv', 0))}
    RANK = {'E': 0, 'Kw': 1, 'C': 2, 'KC': 3, 'B': 4, 'A': 5, 'R': 6, 'H': 7, 'KH': 8, "B'": 9, "A'": 10}

    @staticmethod
    def names(N):
        out = [(f,) for f in L2.FIXED]
        for t in range(1, N + 1):
            out += [('D', t)] + [('Q', t, j) for j in range(t)] + [('H', t)]
            if t >= 2:
                out += [('R', t), ('KH', t), ("B'", t), ("A'", t)]
        return out

    @staticmethod
    def word(x):
        t = x[0]
        if t in L2.FIXED:
            return L2.FIXED[t]
        s = x[1]
        if t == 'D':
            return (('Dv', s),)
        H = run('Gk', up_to(1, s - 1)) + (('Gv', s),)
        if t == 'Q':
            j = x[2]
            return run('Dv', down(s - 1, j + 1)) + (('Dk', j),) + H[j:]
        if t == 'H':
            return H
        if t == 'R':
            return run('Dv', down(s - 1, 0))
        if t == 'KH':
            return (K, ('Dk', 0)) + H
        if t == "B'":
            return (('Gv', 1), ('Dk', 0)) + H
        return (('Dk', 0), ('Gv', 1), ('Dk', 0)) + H

    @staticmethod
    def kids(x):
        t = x[0]
        if t in ('E', 'Kw'):
            return []
        if t in ('C', 'KC'):
            return [('E',)]
        if t == 'B':
            return [('E',), ('KC',), ('C',)]
        if t == 'A':
            return [('B',)]
        s = x[1]
        if t == 'D':
            return [('Kw',), ('Q', s, s - 1)]
        if t == 'Q':
            j = x[2]
            if j:
                return [('Kw',), ('Q', s, j - 1)]
            return [('H', s), ('KH', s), ("A'", s)] if s >= 2 else [('H', 1)]
        if t == 'H':
            return [('Kw',), ('R', s)] if s >= 2 else [('Kw',), ('C',)]
        if t == 'R':
            return [('E',), ('KC',), ('A',)]
        if t == 'KH':
            return [('H', s)]
        if t == "B'":
            return [('H', s), ('KH', s), ('C',)]
        return [("B'", s)]

    @staticmethod
    def rank(x):
        t = x[0]
        if t == 'D':
            return (11 + x[1],)
        if t == 'Q':
            return (11 + x[2],)
        return (L2.RANK[t],)

    @staticmethod
    def root(n):
        return ('C',) if n == 1 else ('D', n - 1)

    @staticmethod
    def size(n):
        return [2, 6][n - 1] if n <= 2 else n + 11


FAMILIES = [A4, L1, L2]


def show(fam, x):
    return ' '.join(str(p) for p in x) if len(x) > 1 else x[0]


def closure(fam, x):
    seen, stack = set(), [x]
    while stack:
        y = stack.pop()
        if y not in seen:
            seen.add(y)
            stack += fam.kids(y)
    return seen


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


def check_rules(N):
    out, ok = [], True
    for fam in FAMILIES:
        F = T.parse(fam.op)
        proc = WP.derive(F)
        bad = [] if proc.tpl == fam.rules else [f'rules {proc.tpl}']
        for n in range(1, N + 1):
            if proc.roots(n) != [fam.word(fam.root(n))]:
                bad.append(f'root at n = {n}: {[WP.fmt(r) for r in proc.roots(n)]}')
        need = bool(NEED.certificate(F))
        rebuilt = WM.rebuilds(F, proc)
        ok = ok and not bad and need == fam.need and rebuilt
        out.append(f'{fam.key} {fam.op}: rules as in the note, root {show(fam, fam.root(N))} at n = {N}, '
                   f'NEED {"yes" if need else "not shown"}, nf(F^n w) rebuilt for n <= 3: {"yes" if rebuilt else "NO"}'
                   + ('; ' + '; '.join(bad[:3]) if bad else ''))
    report('rules', ok, '; '.join(out))


def family_edges(fam, N):
    proc = WP.derive(T.parse(fam.op))
    names = fam.names(N)
    words = {x: fam.word(x) for x in names}
    back = {}
    for x, W in words.items():
        back.setdefault(W, []).append(x)
    return proc, names, words, back


def check_reading(N):
    out, ok = [], True
    for fam in FAMILIES:
        proc, names, words, back = family_edges(fam, N)
        bad = [f'{back[W]} spell {WP.fmt(W)}' for W in back if len(back[W]) > 1]
        edges = 0
        for x in names:
            kids = proc.children(words[x])[1]
            want = [fam.word(y) for y in fam.kids(x)]
            edges += len(kids)
            if kids != want:
                bad.append(f'{show(fam, x)} = {WP.fmt(words[x])} -> {[WP.fmt(k) for k in kids]}, '
                           f'not {[WP.fmt(k) for k in want]}')
            for y in fam.kids(x):
                if y not in words:
                    bad.append(f'{show(fam, x)} -> {show(fam, y)}, not a family name')
        ok = ok and not bad
        out.append(f'{fam.key}: {len(names)} family words, {edges} edges' + ('; ' + '; '.join(bad[:3]) if bad else ''))
    report('reading', ok, f'parameters <= {N}: ' + '; '.join(out))


def check_rank(N):
    out, ok = [], True
    for fam in FAMILIES:
        bad, edges = [], 0
        for x in fam.names(N):
            for y in fam.kids(x):
                edges += 1
                if not fam.rank(y) < fam.rank(x):
                    bad.append(f'{show(fam, x)} {fam.rank(x)} -> {show(fam, y)} {fam.rank(y)}')
        ok = ok and not bad
        out.append(f'{fam.key}: {edges - len(bad)} of {edges} edges fall' + ('; ' + '; '.join(bad[:3]) if bad else ''))
    report('rank', ok, f'parameters <= {N}: ' + '; '.join(out))


def check_reached(N):
    out, ok = [], True
    for fam in FAMILIES:
        proc = WP.derive(T.parse(fam.op))
        sizes, bad = [], []
        for n in range(1, N + 1):
            info, _ = proc.explore(proc.roots(n), 10 ** 6)
            want = {fam.word(x) for x in closure(fam, fam.root(n))}
            sizes.append(len(info))
            if set(info) != want:
                bad.append(f'n = {n}: {len(set(info) - want)} reached words outside, '
                           f'{len(want - set(info))} family words not reached')
            if len(info) != fam.size(n):
                bad.append(f'n = {n}: {len(info)} words, not {fam.size(n)}')
        ok = ok and not bad
        out.append(f'{fam.key}: words for n = 1..{min(N, 12)}: {sizes[:12]}, {sizes[-1]} at n = {N}, '
                   f'as the formula of the note' + ('; ' + '; '.join(bad[:3]) if bad else ''))
    report('reached', ok, '; '.join(out))


def check_order(N):
    out, ok = [], True
    for fam in FAMILIES:
        _, names, words, _ = family_edges(fam, N)
        edges = [(words[x], fam.word(y)) for x in names for y in fam.kids(x)]
        put_in = [(W, C) for W, C in edges if WM.subword(W, C)]
        if fam.order:
            rank = {k: i for i, k in enumerate(fam.order)}

            def key(W):
                return tuple(sorted(((k, rank[x]) for x, k in W if x != 'K'), reverse=True))
            fall = sum(key(C) < key(W) for W, C in edges)
            good = fall == len(edges) and not put_in
            ok = ok and good
            out.append(f'{fam.key}: {fall} of {len(edges)} edges fall in the multiset order '
                       f'{" < ".join(fam.order)}, none puts letters in')
        else:
            ok = ok and bool(put_in)
            W, C = min(put_in, key=lambda e: len(e[1]))
            out.append(f'{fam.key}: {len(put_in)} of {len(edges)} edges put letters in, as {WP.fmt(W)} -> {WP.fmt(C)}')
    report('order', ok, f'parameters <= {N}: ' + '; '.join(out))


OPEN = 'λx y z.y (λu.y) (x (x (λu.z)))'
OPEN_SIZES = [2, 5, 10, 16, 37, 108, 493, 3239, 27934, 290968]


def check_open(R):
    F = T.parse(OPEN)
    proc = WP.derive(F)
    sizes, longest, edges, bad = [], [], 0, []
    for n in range(1, R + 1):
        try:
            info, _ = proc.explore(proc.roots(n), 10 ** 7)
        except (WM.NB.Cycle, WM.NB.TooMany, WP.TooLong) as e:
            bad.append(f'n = {n}: {type(e).__name__}')
            break
        sizes.append(len(info))
        longest.append(max(len(W) for W in info))
        edges += sum(len(kids) for _, kids in info.values())
    need = bool(NEED.certificate(F))
    ok = not bad and need and sizes == OPEN_SIZES[:len(sizes)]
    report('open', ok, f'{OPEN}: NEED {"yes" if need else "not shown"}; for n <= {R} the tree is finite, no word '
           f'reaches itself; words {sizes}, {edges} edges in all; longest words {longest} letters'
           + ('; ' + '; '.join(bad) if bad else ''))


def show_tree(key, n):
    fam = {f.key: f for f in FAMILIES}[key]
    proc = WP.derive(T.parse(fam.op))
    names = {fam.word(x): x for x in closure(fam, fam.root(n))}
    info, order = proc.explore(proc.roots(n), 10 ** 6)
    print(f'{fam.op}, n = {n}: {len(info)} words')
    for W in reversed(order):
        x = names.get(W)
        print(f'  {show(fam, x) if x else "?":10s} {WP.fmt(W) or "·"} -> '
              + ' | '.join(WP.fmt(C) or '·' for C in info[W][1]))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--levels', type=int, default=30)
    ap.add_argument('--open', type=int, default=9)
    ap.add_argument('--show', nargs=2, metavar=('PROCESS', 'N'))
    cfg = ap.parse_args()
    if cfg.show:
        show_tree(cfg.show[0], int(cfg.show[1]))
        return 0
    t0 = time.time()
    N = cfg.levels
    check_rules(N)
    check_reading(N)
    check_rank(N)
    check_reached(N)
    check_order(N)
    check_open(cfg.open)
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
