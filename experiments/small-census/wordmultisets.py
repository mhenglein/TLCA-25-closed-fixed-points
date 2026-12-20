#!/usr/bin/env python3
"""WORDMULTISETS, closure at every level by an order on letters (#177).

Theorem P of notes/weighted-letters.md weighs the letters of a word, and
leaves 11 of the 70 passing processes. In each of them a rule builds a word
such as Dv_(k-1) Gv_k on the rest, which outweighs its maker. This script
orders the letters instead, and compares words by the multisets of their
letters. It imports wordweights.py, and through it wordchains.py,
wordlevels.py and wordproc.py, unchanged (notes/letter-multisets.md).

Order the letters other than K by level, then by the rank of their kind in an
order of the kinds. The multiset of a word is the multiset of its letters
other than K. In the multiset order of Dershowitz and Manna, N lies below M
when N arises from M by taking out a nonempty part X and putting in letters
that each lie below some letter of X. The order on letters is well-founded
(levels are naturals, kinds are finitely many), so the multiset order is too.
For an order on letters that is total, as here, N lies below M exactly when
the letters of N, sorted from the top, come before those of M in the
lexicographic order, a proper prefix first.

Theorem M. Let every kind have its head at X, and let every letter of every
rule word lie below its maker: at step -1, or at step 0 with a kind ranked
below the maker's. Suppose one of
  (i)   no rule word is built on the rest;
  (ii)  every rule word built on an argument holds K's only;
  (iii) b1, b4 and b5 of Theorem P hold, and every rule word built on the
        rest is K's followed by letters only.
Then every child C of a word W (under (iii), of a word W whose K's come
first) lies below W in the multiset order, and under (iii) C has its K's
first. So every tree of words is finite, F^n w has a normal form for every n,
and with NEED, Lemma O gives infinitely many closed fixed classes.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  corpus     the 70 passing processes: the 41 of Theorem P pass, 29 by (i)
             and 12 by (iii), and 9 of the 11 that Theorem P leaves pass by
             (ii); the other 20 are refused, the 14 whose heads move, the 4
             chain processes, and the last two of the 11; every process that
             passes rebuilds nf(F^n w) for n <= 3; NEED is counted
  brute      for each of the 50, every child of every word at levels <= 3
             and length <= 4, and at levels <= 2 and length <= 5, lies below
             its parent (under (iii), the words whose K's come first, whose
             children must keep them first)
  reached    for each of the 50 and n <= 8, every edge of the tree of words
             of F^n w falls, and under (iii) every word has its K's first
  random     random rule sets: each that the conditions accept passes the
             brute force at levels <= 2 and length <= 4 (3 with three kinds);
             of every tenth refused one, those where the order alone fails on
             some word are counted
  mutations  mutated rules of six of the 50: each that the conditions accept
             passes the same brute force
  left       for each of the last two, the words reached for n <= 12: in
             the first, some child arises from its parent by putting
             letters in, so no order in which taking letters out of a word
             makes it smaller closes it: no multiset order on letters, no
             sum of weights that are not negative, no simplification order
             on words; in the second, no reached child does, and every
             reached edge falls in the order Gk < Gv < Dv < Dk; but in each
             a short word whose K's come first, not reached in the second,
             has such a child, so for no rank of the kinds does every child
             of every such word fall

Usage:
  python3 wordmultisets.py                          the checks
  python3 wordmultisets.py --operator 'λx y z.y (λu.z) (x (x y))'
  python3 wordmultisets.py --from FILE...
The run over files reads the lines that wordlevels.py --from writes and, for
each, writes the size, the operator, the class and NEED, then the verdict.
"""

import argparse
import collections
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


WW = _load('wordweights', HERE / 'wordweights.py')
WC, WP, NB, T = WW.WC, WW.WP, WW.NB, WW.T
kfront, alphabet, process, rebuilds = WW.kfront, WW.alphabet, WW.process, WW.rebuilds


# ------------------------------------------------------------ the conditions

class Multisets:
    """The conditions of Theorem M on the rules tpl, and the order."""

    def __init__(self, tpl, roots=None):
        self.tpl = tpl
        self.kinds = sorted(k for k in tpl if k != 'K')
        self.rank, self.case, self.rule, self.below = None, None, None, set()
        self.code, self.why = self._conditions(roots) or (None, None)

    def _conditions(self, roots):
        """None if the rules meet the conditions, else (code, reason)."""
        tpl, below, rest, lettered = self.tpl, set(), False, False
        for kd in self.kinds:
            s, hd, temps = tpl[kd]
            if hd != 'X':
                return 'head', f'the head of {kd} moves into an argument'
            for letters, base in temps:
                for x, st in letters:
                    if x == 'K' or st == -1:
                        continue
                    if st == 0 and x != kd:
                        below.add((x, kd))
                        continue
                    return 'step', f'{kd} builds {x} at step {st:+d}, not below itself'
                if base == 'X':
                    rest = True
                elif any(x != 'K' for x, _ in letters):
                    lettered = True
        rank, left = {}, set(self.kinds)
        while left:
            ready = sorted(k for k in left if not any(a in left and b == k for a, b in below))
            if not ready:
                return 'order', 'the letters at step 0 admit no order of the kinds'
            rank[ready[0]] = len(rank)
            left.discard(ready[0])
        self.rank, self.below = rank, below
        if not rest:
            self.case = 'i'
            return None
        if not lettered:
            self.case = 'ii'
            return None
        self.case = 'iii'
        if any(base != 'X' and any(x == 'K' for x, _ in letters)
               for kd in self.kinds for letters, base in tpl[kd][2]):
            return 'argument K', 'a rule builds a K and letters on arguments, and a rule builds on the rest'
        for kd in self.kinds:
            for letters, base in tpl[kd][2]:
                if base == 'X':
                    front = 0
                    while front < len(letters) and letters[front][0] == 'K':
                        front += 1
                    if any(x == 'K' for x, _ in letters[front:]):
                        return 'rest K', f'{kd} builds a K behind a letter on the rest'
        if roots is not None and not all(kfront(r) for r in roots):
            return 'root', 'a root word has a K behind a letter'
        r1 = all(i < tpl[b][0] and all(base != i for _, base in tpl[b][2])
                 for a in self.kinds for i, (_, base0) in enumerate(tpl[a][2]) if base0 == 'X'
                 for b in self.kinds)
        r2 = all(tpl[a][0] == 1 and tpl[a][2] and tpl[a][2][0][1] != 'X' for a in self.kinds)
        self.rule = 'R1' if r1 else 'R2' if r2 else None
        if self.rule is None:
            return 'reuse', 'a letter may build letters on a word built on the rest'
        return None

    # ---- the order
    def key(self, W):
        """The letters of W other than K, from the top: one word lies below
        another exactly when its key is lexicographically smaller."""
        return tuple(sorted(((k, self.rank[x]) for x, k in W if x != 'K'), reverse=True))

    def admits(self, W):
        """The words the theorem speaks of: every word under (i) and (ii),
        those whose K's come first under (iii)."""
        return self.case != 'iii' or kfront(W)

    def verdict(self):
        if self.why:
            return f'refused: {self.why}'
        order = (', order ' + ' < '.join(sorted(self.rank, key=self.rank.get))) if self.below else ''
        rule = f', {self.rule}' if self.rule else ''
        return f'closed at every level by ({self.case}){rule}{order}'


class Plain(Multisets):
    """The order alone, for rules that the conditions refuse: kinds ranked
    by name, every word."""

    def __init__(self, tpl):
        self.tpl = tpl
        self.kinds = sorted(k for k in tpl if k != 'K')
        self.rank = {k: i for i, k in enumerate(self.kinds)}
        self.case, self.rule, self.below, self.code, self.why = 'i', None, set(), None, None


def contains(C, W):
    """True if the letters of C other than K include those of W, counted with
    repeats: then C lies below W in no multiset order on letters."""
    mc = collections.Counter((x, k) for x, k in C if x != 'K')
    mw = collections.Counter((x, k) for x, k in W if x != 'K')
    return all(mc[a] >= n for a, n in mw.items())


def subword(W, C):
    """True if W is a scattered subword of C, K's included, and shorter: C
    arises from W by putting letters in."""
    it = iter(C)
    return len(W) < len(C) and all(any(c == w for c in it) for w in W)


# ------------------------------------------------------------ the brute force

def brute(proc, V, L, N):
    """(words, edges, first failure or None): every child of every word that V
    admits, of length <= N at levels <= L, must lie below its parent."""
    alpha, words, edges = alphabet(V.kinds, L), 0, 0
    for n in range(N + 1):
        for W in itertools.product(alpha, repeat=n):
            if not V.admits(W):
                continue
            words += 1
            kw = V.key(W)
            for C in proc.children(W)[1]:
                edges += 1
                if not V.admits(C):
                    return words, edges, f'{WP.fmt(W)} -> {WP.fmt(C)}: a K behind a letter'
                if not V.key(C) < kw:
                    return words, edges, f'{WP.fmt(W)} -> {WP.fmt(C)}: not below'
    return words, edges, None


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:9s} {detail}', flush=True)


LEFT = ['λx y z u.y y (x (x (λv.z)))', 'λx y z u.y (λv.y) (x (x z))']
PASSING = WW.STEP0 + WC.K_ONLY + WW.TWO_ARG + WC.STABLE + WC.MOVES


def multisets_of(op):
    proc = WP.derive(T.parse(op))
    return proc, Multisets(proc.tpl, proc.roots(3))


def accepted():
    return [op for op in PASSING if not multisets_of(op)[1].why]


def check_corpus():
    cases, codes, need, rebuilt, bad = {}, {}, 0, 0, []
    groups = {}
    for name, ops in (('the 41 of Theorem P', WW.STEP0), ('the 7 with argument words of K only', WC.K_ONLY),
                      ('the 4 with two arguments', WW.TWO_ARG), ('the 4 chain processes', WC.STABLE),
                      ('the 14 whose heads move', WC.MOVES)):
        for op in ops:
            F = T.parse(op)
            proc, V = multisets_of(op)
            if V.why:
                codes[V.code] = codes.get(V.code, 0) + 1
                groups.setdefault(name, collections.Counter())['refused'] += 1
                continue
            cases[V.case] = cases.get(V.case, 0) + 1
            groups.setdefault(name, collections.Counter())[V.case] += 1
            need += bool(WP.NEED.certificate(F))
            rebuilt += rebuilds(F, proc)
    for op in LEFT:
        if not multisets_of(op)[1].why:
            bad.append(f'{op} is not refused')
    ok = (not bad and cases == {'i': 29, 'ii': 9, 'iii': 12} and rebuilt == 50
          and sum(codes.values()) == 20)
    report('corpus', ok, f'(i) {cases.get("i", 0)}, (ii) {cases.get("ii", 0)}, (iii) {cases.get("iii", 0)}, '
                         f'NEED {need}, rebuild nf(F^n w) for n <= 3: {rebuilt}; refused: '
                         + ', '.join(f'{k} {v}' for k, v in sorted(codes.items())) + '; by group: '
                         + '; '.join(f'{g}: ' + ', '.join(f'{k} {v}' for k, v in sorted(c.items()))
                                     for g, c in groups.items())
                         + ('; ' + '; '.join(bad) if bad else ''))


def check_brute():
    words = edges = 0
    fails = []
    for op in accepted():
        proc, V = multisets_of(op)
        for L, N in ((3, 4), (2, 5)):
            w, e, fail = brute(proc, V, L, N)
            words, edges = words + w, edges + e
            if fail:
                fails.append(f'{op} at levels <= {L}, length <= {N}: {fail}')
    report('brute', not fails, f'{words} words and {edges} edges over the 50'
                               + ('; ' + '; '.join(fails[:3]) if fails else ', every child below its parent'))


def check_reached(R=8, cap=400000):
    fails, edges, words, deepest = [], 0, 0, (-1, None)
    for op in accepted():
        proc, V = multisets_of(op)
        for n in range(1, R + 1):
            roots = proc.roots(n)
            info, order = proc.explore(roots, cap)
            words += len(info)
            for W, (_, kids) in info.items():
                if not V.admits(W):
                    fails.append(f'{op}, n = {n}: {WP.fmt(W)} has a K behind a letter')
                for C in kids:
                    edges += 1
                    if not V.key(C) < V.key(W):
                        fails.append(f'{op}, n = {n}: {WP.fmt(W)} -> {WP.fmt(C)}')
            depth = {}
            for W in order:
                depth[W] = max((1 + depth[C] for C in info[W][1]), default=0)
            for r in roots:
                if depth[r] > deepest[0]:
                    deepest = (depth[r], f'{depth[r]} edges, for {op} at n = {n}')
    report('reached', not fails, f'{words} words and {edges} edges for n <= {R}'
                                 + ('; ' + '; '.join(fails[:3]) if fails else
                                    f', every edge falls; the deepest tree: {deepest[1]}'))


def random_rules(rng):
    """A random rule set with two or three kinds, biased towards the shapes
    of the conditions so that each case occurs."""
    kinds = ['Gv', 'Dv', 'Dk'][:rng.choice([2, 2, 3])]
    one = rng.random() < 0.4
    k_only = rng.random() < 0.35
    p_rest, p_zero, p_k = rng.choice([0.0, 0.3, 0.5]), rng.choice([0.0, 0.2, 0.4]), rng.choice([0.0, 0.2])
    tpl = {'K': (1, 'X', ())}
    for kd in kinds:
        s = 1 if one else rng.randint(1, 3)
        temps = []
        for t in range(rng.randint(1, 3)):
            base = 'X' if rng.random() < p_rest and not (one and t == 0) else rng.randrange(s)
            letters = []
            for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):
                if (k_only and base != 'X') or rng.random() < p_k:
                    letters.append(('K', None))
                else:
                    letters.append((rng.choice(kinds), 0 if rng.random() < p_zero else -1))
            temps.append((tuple(letters), base))
        tpl[kd] = (s, 'X', tuple(temps))
    return tpl


def check_random(want=200, draws=60000, seed=177):
    rng, seen, fails, refused, plain_fail = random.Random(seed), set(), [], 0, 0
    got = {'i': 0, 'ii': 0, 'iii': 0}
    for _ in range(draws):
        if min(got.values()) >= want:
            break
        tpl = random_rules(rng)
        sig = repr(sorted(tpl.items()))
        if sig in seen:
            continue
        seen.add(sig)
        V = Multisets(tpl)
        L, N = 2, 4 if len(V.kinds) == 2 else 3
        if V.why:
            refused += 1
            if refused % 10 == 0:
                plain_fail += brute(process(tpl), Plain(tpl), L, N)[2] is not None
            continue
        if got[V.case] >= want:
            continue
        got[V.case] += 1
        fail = brute(process(tpl), V, L, N)[2]
        if fail:
            fails.append(f'{tpl}: {fail}')
    ok = not fails and min(got.values()) >= want
    report('random', ok, ', '.join(f'{v} rule sets by ({k})' for k, v in got.items())
                         + ' pass the brute force at levels <= 2 and length <= 4 (3 for three kinds); '
                           f'of every tenth refused one, {plain_fail} of {refused // 10} fail the order alone'
                         + ('; ' + '; '.join(fails[:2]) if fails else ''))


MUTATED = WW.MUTATED + ['λx y z.y (λu.z) (x (x y))', 'λx y z u.y (x (x y)) (λv.z)']


def check_mutations():
    accepted_, refused, plain_fail, fails = 0, 0, 0, []
    for op in MUTATED:
        proc, V0 = multisets_of(op)
        roots = proc.roots(3)
        for label, tpl in WW.mutations(proc.tpl):
            V = Multisets(tpl, roots)
            L, N = 2, 4 if len(V.kinds) == 2 else 3
            if V.why:
                refused += 1
                plain_fail += brute(process(tpl), Plain(tpl), L, N)[2] is not None
                continue
            accepted_ += 1
            fail = brute(process(tpl), V, L, N)[2]
            if fail:
                fails.append(f'{op}, {label}: {fail}')
    ok = not fails and accepted_ > 0 and refused > 0
    report('mutations', ok, f'{accepted_} mutations of {len(MUTATED)} processes accepted, each passes the brute '
                            f'force; {refused} refused, of which {plain_fail} fail the order alone'
                            + ('; ' + '; '.join(fails[:2]) if fails else ''))


LEFT_ORDER = ('Gk', 'Gv', 'Dv', 'Dk')


def check_left(R=12):
    out, ok = [], True
    rank = {k: i for i, k in enumerate(LEFT_ORDER)}

    def key(W):
        return tuple(sorted(((k, rank[x]) for x, k in W if x != 'K'), reverse=True))

    for i, op in enumerate(LEFT):
        proc, V = multisets_of(op)
        sizes, edges, put_in, bad, example = [], 0, 0, 0, None
        for n in range(1, R + 1):
            info, _ = proc.explore(proc.roots(n), 400000)
            sizes.append(len(info))
            for W, (_, kids) in info.items():
                for C in kids:
                    edges += 1
                    bad += not key(C) < key(W)
                    if subword(W, C):
                        put_in += 1
                        if example is None or len(W) < len(example[0]):
                            example = (W, C)
        short = None
        for N in range(1, 4):
            for W in itertools.product(alphabet(V.kinds, 2), repeat=N):
                if short is None and kfront(W):
                    short = next(((W, C) for C in proc.children(W)[1] if subword(W, C)), None)
        ok = ok and V.why is not None and short is not None and (put_in > 0 if i == 0 else put_in == 0 and bad == 0)
        out.append(f'{op}: refused ({V.code}); words reached for n = 1..{R}: {sizes}; of their {edges} edges, '
                   f'{put_in} have a child that arises from its parent by putting letters in'
                   + (f', as {WP.fmt(example[0])} -> {WP.fmt(example[1])}' if example else '')
                   + f', and {bad} do not fall in the order ' + ' < '.join(k for k in LEFT_ORDER if k in V.kinds)
                   + '; a short word whose K\'s come first, reached or not, with such a child: '
                   + (f'{WP.fmt(short[0])} -> {WP.fmt(short[1])}' if short else 'none'))
    report('left', ok, '; '.join(out))


# ---------------------------------------------------------- one operator

def run_one(op, R=8):
    F = T.parse(op)
    proc = WP.derive(F)
    V = Multisets(proc.tpl, proc.roots(3))
    for line in proc.rules_text():
        print(f'rule            {line}')
    print(f'verdict         {V.verdict()}')
    print(f'NEED            {"yes" if WP.NEED.certificate(F) else "not shown"}')
    if V.why:
        grow = sub = edges = 0
        for n in range(1, R + 1):
            info, _ = proc.explore(proc.roots(n), 400000)
            for W, (_, kids) in info.items():
                for C in kids:
                    edges += 1
                    grow += contains(C, W)
                    sub += subword(W, C)
        print(f'letters kept    on {grow} of {edges} edges reached for n <= {R}, every letter other than K '
              f'of the parent; {sub} children arise from their parent by putting letters in')
        return
    print(f'rebuilds        nf(F^n w) for n <= 3: {"yes" if rebuilds(F, proc) else "NO"}')
    for L, N in ((3, 4), (2, 5)):
        w, e, fail = brute(proc, V, L, N)
        print(f'brute           levels <= {L}, length <= {N}: {w} words, {e} edges, {fail or "every child below"}')
    for n in range(1, R + 1):
        info, order = proc.explore(proc.roots(n), 400000)
        bad = sum(1 for W, (_, kids) in info.items() for C in kids if not V.key(C) < V.key(W))
        depth = {}
        for W in order:
            depth[W] = max((1 + depth[C] for C in info[W][1]), default=0)
        print(f'n = {n}           {len(info)} words, {bad} edges that do not fall; depth '
              + ', '.join(str(depth[r]) for r in proc.roots(n)))


def run_files(files):
    t0, tally = time.time(), {}
    for path in files:
        for line in open(path, encoding='utf-8'):
            r = line.rstrip('\n').split('\t')
            if len(r) < 4 or r[0].startswith('#'):
                continue
            try:
                proc = WP.derive(T.parse(r[1]))
            except WP.Unsupported as e:
                verdict, key = f'refused: {e}', 'not derived'
            else:
                V = Multisets(proc.tpl, proc.roots(3))
                verdict = V.verdict()
                key = f'({V.case})' if not V.why else 'refused'
            tally[key] = tally.get(key, 0) + 1
            print('\t'.join(r[:4] + [verdict]), flush=True)
    print('# ' + ', '.join(f'{k} {v}' for k, v in sorted(tally.items())) + f'; {time.time() - t0:.0f}s')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator')
    ap.add_argument('--from', dest='files', nargs='+')
    cfg = ap.parse_args()
    if cfg.operator:
        run_one(cfg.operator)
        return 0
    if cfg.files:
        run_files(cfg.files)
        return 0
    t0 = time.time()
    check_corpus()
    check_brute()
    check_reached()
    check_random()
    check_mutations()
    check_left()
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
