#!/usr/bin/env python3
"""WORDWEIGHTS, closure at every level by a weight of the letters (#177).

The 41 passing processes of the corpus with a level step 0 reach words
with more and more letters at one level: for λx y z.y (x (x z)) and n <= 8,
F^n w reaches a word with 2^(n-1) letters at one level, and in each of the 41
the most letters at one level grows with n (the check reached). So the
invariants of #173 do not bound the length of a word at a fixed level, and
wordlevels.py (#173) and wordchains.py refuse them. This script imports wordchains.py, and through it
wordlevels.py and wordproc.py, unchanged. It ends their trees by a weight
(notes/weighted-letters.md).

Weigh a word W by

    Phi(W) = the sum of c^k over the letters of W other than K, k their level,

where c is 1 + the most letters other than K that one rule word holds at
step -1. Let Psi(W) be the rank of the first letter of W other than K in an
order of the kinds (-1 if there is none; 0 for every word under (a)).

Theorem P. Let every kind have its head at X, and let every letter other
than K that a rule builds on an argument lie at step -1.
  (a) If no rule builds a word on the rest, then Phi(C) < Phi(W) for every
      child C of every word W.
  (b) If some rule builds on the rest, let also
        b1  no rule build a K on an argument;
        b2  each word that a rule builds on the rest be K's in front of
            either letters at step -1 only, or one letter at step 0 of a kind
            other than the rule's, which the order puts below the rule's kind;
        b3  that order have no cycle;
        b4  the root words have their K's in front;
        b5  either R1: for any kinds a and b, a word that a builds on the rest
            as its i-th word has i < s_b, and b builds no rule word on its
            argument i; or R2: every kind takes one argument and builds its
            first word on an argument.
      Then every child C of a word W with its K's in front has its K's in
      front and lies below W: Phi(C) < Phi(W), or Phi(C) = Phi(W) and
      Psi(C) < Psi(W).
Either way a path down from W has at most Phi(W) edges under (a), and at most
Phi(W) + (Phi(W) + 1) r under (b), r the number of kinds. So every tree of
words is finite, and F^n w has a normal form for every n. With NEED, Lemma O
of small-census §4 gives infinitely many closed fixed classes.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  corpus     the 41 pass, 29 by (a) and 12 by (b), and their trees rebuild
             nf(F^n w) for n <= 3; NEED holds for 22 of them; the other 29
             passing processes of the corpus (STABLE, K_ONLY and MOVES of
             wordchains.py, and TWO_ARG here) are refused
  brute      for each of the 41, every child of every word at levels <= 3 of
             length <= 4, and at levels <= 2 of length <= 5, lies below its
             parent (under (b), the words with their K's in front, whose
             children must keep them in front)
  reached    for each of the 41 and n <= 8: every edge of the tree of words of
             F^n w falls, every word has its K's in front under (b), and the
             depth of each tree is within the bound; it also counts the edges
             on which the weight ties, and how the most letters at one level
             grow with n
  random     random rule sets: each that the conditions accept passes the
             brute force at levels <= 2 and length <= 4 (3 with three kinds);
             of every tenth refused one, those where the weight alone fails
             on some word are counted
  mutations  mutated rules of four of the 41: each that the conditions accept
             passes the same brute force; the refused ones are counted, with
             those where the weight alone fails on some word

Usage:
  python3 wordweights.py                          the checks
  python3 wordweights.py --operator 'λx y z.y (x (x z)) y'
  python3 wordweights.py --from FILE...
  python3 wordweights.py --kind-weights
The run over files reads the lines that wordlevels.py --from writes and, for
each, writes the size, the operator, the class and NEED, then the verdict.
--kind-weights is an exploration, not a check: it weighs the letters of the
11 passing processes that Theorem P refuses with a weight per kind, and
prints how many edges do not fall. It proves nothing and gives no verdict.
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


WC = _load('wordchains', HERE / 'wordchains.py')
WL, WP, NB, T = WC.WL, WC.WP, WC.NB, WC.T


# ------------------------------------------------------------ the conditions

def kfront(W):
    """True if no K of W stands behind a letter other than K."""
    seen = False
    for x, _ in W:
        if x != 'K':
            seen = True
        elif seen:
            return False
    return True


def show_rule_word(letters):
    return ' '.join('K' if x == 'K' else f'{x}({st:+d})' for x, st in letters) or 'nothing'


class Weights:
    """The conditions of Theorem P on the rules tpl, and the weight."""

    def __init__(self, tpl, roots=None):
        self.tpl = tpl
        self.kinds = sorted(k for k in tpl if k != 'K')
        self.c, self.rank, self.case, self.rule, self.below = None, None, None, None, set()
        self.code, self.why = self._conditions(roots) or (None, None)

    def _conditions(self, roots):
        """None if the rules meet the conditions, else (code, reason)."""
        tpl, m, rest, below = self.tpl, 1, False, set()
        for kd in self.kinds:
            s, hd, temps = tpl[kd]
            if hd != 'X':
                return 'head', f'the head of {kd} moves into an argument'
            for letters, base in temps:
                body = [(x, st) for x, st in letters if x != 'K']
                if base != 'X':
                    if any(st != -1 for _, st in body):
                        return 'argument', f'{kd} builds a letter at a step other than -1 on an argument'
                    m = max(m, len(body))
                    continue
                rest = True
                front = 0
                while front < len(letters) and letters[front][0] == 'K':
                    front += 1
                if any(x == 'K' for x, _ in letters[front:]):
                    return 'rest K', f'{kd} builds a K behind a letter on the rest'
                if all(st == -1 for _, st in body):
                    m = max(m, len(body))
                elif len(body) == 1 and body[0][1] == 0 and body[0][0] != kd:
                    below.add((body[0][0], kd))
                else:
                    return 'rest word', f'{kd} builds {show_rule_word(letters)} on the rest'
        self.c, self.below = m + 1, below
        if not rest:
            self.case = 'a'
            return None
        self.case = 'b'
        if any(base != 'X' and any(x == 'K' for x, _ in letters)
               for kd in self.kinds for letters, base in tpl[kd][2]):
            return 'argument K', 'a rule builds a K on an argument, and a rule builds on the rest'
        rank, left = {}, set(self.kinds)
        while left:
            ready = sorted(k for k in left if not any(a in left and b == k for a, b in below))
            if not ready:
                return 'order', 'the letters at step 0 on the rest admit no order of the kinds'
            rank[ready[0]] = len(rank)
            left.discard(ready[0])
        self.rank = rank
        if roots is not None and not all(kfront(r) for r in roots):
            return 'root', 'a root word has a K behind a letter'
        r1 = all(i < tpl[b][0] and all(base != i for _, base in tpl[b][2])
                 for a in self.kinds for i, (_, base0) in enumerate(tpl[a][2]) if base0 == 'X'
                 for b in self.kinds)
        r2 = all(tpl[a][0] == 1 and tpl[a][2] and tpl[a][2][0][1] != 'X' for a in self.kinds)
        self.rule = 'R1' if r1 else 'R2' if r2 else None
        if self.rule is None:
            return 'reuse', 'a word built on the rest can be an argument of a later letter'
        return None

    # ---- the weight
    def phi(self, W):
        return sum(self.c ** k for x, k in W if x != 'K')

    def psi(self, W):
        if self.rank is None:
            return 0
        return next((self.rank[x] for x, _ in W if x != 'K'), -1)

    def key(self, W):
        return self.phi(W), self.psi(W)

    def admits(self, W):
        """The words the theorem speaks of: every word under (a), those with
        their K's in front under (b)."""
        return self.case == 'a' or kfront(W)

    def bound(self, W):
        p = self.phi(W)
        return p if self.case == 'a' else p + (p + 1) * len(self.kinds)

    def verdict(self):
        if self.why:
            return f'refused: {self.why}'
        if self.case == 'a':
            return f'closed at every level by (a), c = {self.c}'
        if not self.below:
            return f'closed at every level by (b), c = {self.c}, {self.rule}, no letter at step 0 on the rest'
        order = ' < '.join(sorted(self.rank, key=self.rank.get))
        return f'closed at every level by (b), c = {self.c}, {self.rule}, ties by {order}'


class Naive(Weights):
    """The weight alone, for rules that the conditions refuse: c from every
    rule word, no ties, every word."""

    def __init__(self, tpl):
        self.tpl = tpl
        self.kinds = sorted(k for k in tpl if k != 'K')
        self.c = 1 + max([1] + [sum(1 for x, _ in letters if x != 'K')
                                for kd in self.kinds for letters, _ in tpl[kd][2]])
        self.rank, self.case, self.rule, self.code, self.why, self.below = None, 'a', None, None, None, set()


# ------------------------------------------------------------ the brute force

def alphabet(kinds, L):
    return [('K', None)] + [(kd, k) for kd in kinds for k in range(L + 1)]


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
                    return words, edges, f'{WP.fmt(W)} -> {WP.fmt(C)}: weight {kw} -> {V.key(C)}'
    return words, edges, None


def process(tpl):
    return WP.Process([], None, tpl)


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:9s} {detail}', flush=True)


# The 41 passing processes of the corpus (the run of #173 over the 286
# operators through size 14 whose kinds repeat) that the chain check refuses
# for a level step 0 on a cycle of kinds, and the four with a letter of two
# arguments.
STEP0 = ['λx y z.y (x (x z))', 'λx y z u.y (x (x z))', 'λx y z u v.y (x (x z))',
         'λx y z.y (x (x z)) y', 'λx y z.y (x (x z)) z', 'λx y z u v w.y (x (x z))',
         'λx y z u.y (x (x z)) u', 'λx y z u.y (x (x z)) y', 'λx y z u.y (x (x z)) z',
         'λx y z u.y u (x (x u))', 'λx y z u.y y (x (x u))', 'λx y z u.y z (x (x u))',
         'λx y z.y (x (x z)) (λu.y)', 'λx y z.y (x (x z)) (λu.z)', 'λx y z.y (λu.x (x z)) z',
         'λx y z u v w a.y (x (x z))', 'λx y z u v.y (x (x z)) u', 'λx y z u v.y (x (x z)) v',
         'λx y z u v.y (x (x z)) y', 'λx y z u v.y (x (x z)) z', 'λx y z u v.y u (x (x u))',
         'λx y z u v.y v (x (x u))', 'λx y z u v.y y (x (x u))', 'λx y z u v.y z (x (x u))',
         'λx y z u.y (x (x z)) (λv.u)', 'λx y z u.y (x (x z)) (λv.y)',
         'λx y z u.y (x (x z)) (λv.z)', 'λx y z u.y (λv.u) (x (x u))',
         'λx y z u.y (λv.x (x z)) z', 'λx y z u.y (λv.y) (x (x u))',
         'λx y z u.y (λv.z) (x (x u))', 'λx y z u.y u (x (x (λv.u)))',
         'λx y z u.y y (x (x (λv.u)))', 'λx y z u.y z (x (x (λv.u)))',
         'λx y z.y (x (x z)) (λu v.y)', 'λx y z.y (x (x z)) (λu v.z)', 'λx y z.y (x (x z)) y y',
         'λx y z.y (x (x z)) y z', 'λx y z.y (x (x z)) z y', 'λx y z.y (x (x z)) z z',
         'λx y z.y (λu.x (x z)) (λu.z)']
TWO_ARG = ['λx y z u.y y (x (x (λv.z)))', 'λx y z u.y (x (x y)) (λv.z)',
           'λx y z u.y (λv.y) (x (x z))', 'λx y z u.y (λv.u) (x (x y))']
OTHERS = WC.STABLE + WC.K_ONLY + WC.MOVES + TWO_ARG


def weights_of(op):
    proc = WP.derive(T.parse(op))
    return proc, Weights(proc.tpl, proc.roots(3))


def rebuilds(F, proc, NW=3, budget=10 ** 6):
    """True if the tree of words rebuilds nf(F^n w) for n <= NW, as the size
    runs of wordproc.py ask before Lemma O."""
    for n in range(1, NW + 1):
        if proc.root_term(n) != NB.nbe(NB.iterate(F, n), budget):
            return False
    return True


def check_corpus():
    cases, bad, need, rebuilt = {}, [], 0, 0
    for op in STEP0:
        F = T.parse(op)
        proc, V = weights_of(op)
        if V.why:
            bad.append(f'{op}: {V.why}')
            continue
        cases[V.case] = cases.get(V.case, 0) + 1
        need += bool(WP.NEED.certificate(F))
        rebuilt += rebuilds(F, proc)
    codes, naive_fail = {}, 0
    for op in OTHERS:
        proc, V = weights_of(op)
        if not V.why:
            bad.append(f'{op} is not refused')
        else:
            codes[V.code] = codes.get(V.code, 0) + 1
            naive_fail += brute(proc, Naive(proc.tpl), 2, 4)[2] is not None
    ok = (not bad and cases == {'a': 29, 'b': 12} and need == 22 and rebuilt == 41
          and sum(codes.values()) == 29)
    report('corpus', ok, f'of the 41: (a) {cases.get("a", 0)}, (b) {cases.get("b", 0)}, NEED {need}, '
                         f'rebuild nf(F^n w) for n <= 3: {rebuilt}; the other {len(OTHERS)} refused: '
                         + ', '.join(f'{k} {v}' for k, v in sorted(codes.items()))
                         + f'; the weight alone has an edge that does not fall, at levels <= 2 and '
                           f'length <= 4, in {naive_fail} of them'
                         + ('; ' + '; '.join(bad[:3]) if bad else ''))


def check_brute():
    words = edges = 0
    fails = []
    for op in STEP0:
        proc, V = weights_of(op)
        for L, N in ((3, 4), (2, 5)):
            w, e, fail = brute(proc, V, L, N)
            words, edges = words + w, edges + e
            if fail:
                fails.append(f'{op} at levels <= {L}, length <= {N}: {fail}')
    report('brute', not fails, f'{words} words and {edges} edges over the 41'
                               + ('; ' + '; '.join(fails[:3]) if fails else ', every child below its parent'))


def check_reached(R=8, cap=400000):
    fails, edges, words, deepest, ties, grows, most0 = [], 0, 0, (-1, None), {}, 0, []
    for op in STEP0:
        proc, V = weights_of(op)
        most = []
        for n in range(1, R + 1):
            roots = proc.roots(n)
            info, order = proc.explore(roots, cap)
            words += len(info)
            most.append(max(max(collections.Counter(k for x, k in W if x != 'K').values(), default=0)
                            for W in info))
            for W, (_, kids) in info.items():
                if not V.admits(W):
                    fails.append(f'{op}, n = {n}: {WP.fmt(W)} has a K behind a letter')
                for C in kids:
                    edges += 1
                    if not V.key(C) < V.key(W):
                        fails.append(f'{op}, n = {n}: {WP.fmt(W)} -> {WP.fmt(C)}')
                    elif V.phi(C) == V.phi(W):
                        ties[op] = ties.get(op, 0) + 1
            depth = {}
            for W in order:
                depth[W] = max((1 + depth[C] for C in info[W][1]), default=0)
            for r in roots:
                if depth[r] > V.bound(r):
                    fails.append(f'{op}, n = {n}: depth {depth[r]} above the bound {V.bound(r)}')
                if depth[r] > deepest[0]:
                    deepest = (depth[r], f'{depth[r]} edges, bound {V.bound(r)}, for {op} at n = {n}')
        grows += most[-1] > most[0]
        if op == STEP0[0]:
            most0 = most
    report('reached', not fails, f'{words} words and {edges} edges for n <= {R}'
                                 + ('; ' + '; '.join(fails[:3]) if fails else
                                    f', every edge falls; the weight ties, and the first letter falls, on '
                                    f'{sum(ties.values())} edges of {len(ties)} processes; '
                                    f'the deepest tree: {deepest[1]}; the most letters at one level '
                                    f'grows with n in {grows} of the 41, as {most0} for {STEP0[0]}'))


def random_rules(rng):
    """A random rule set with two or three kinds, biased towards the shapes
    of the conditions so that both cases occur."""
    kinds = ['Gv', 'Dv', 'Dk'][:rng.choice([2, 2, 3])]   # named as wordproc.py names kinds
    one = rng.random() < 0.4
    p_rest, p_zero, p_k = rng.choice([0.0, 0.3, 0.5]), rng.choice([0.0, 0.1, 0.3]), rng.choice([0.0, 0.2])
    tpl = {'K': (1, 'X', ())}
    for kd in kinds:
        s = 1 if one else rng.randint(1, 3)
        temps = []
        for t in range(rng.randint(1, 3)):
            base = 'X' if rng.random() < p_rest and not (one and t == 0) else rng.randrange(s)
            letters = [('K', None)] * (rng.random() < p_k)
            for _ in range(rng.choice([0, 1, 1, 2, 2, 3])):
                if rng.random() < p_k / 2:
                    letters.append(('K', None))
                else:
                    letters.append((rng.choice(kinds), 0 if rng.random() < p_zero else -1))
            temps.append((tuple(letters), base))
        tpl[kd] = (s, 'X', tuple(temps))
    return tpl


def check_random(want=250, draws=40000, seed=177):
    rng, seen, accepted, fails, refused, naive_fail = random.Random(seed), set(), {'a': 0, 'b': 0}, [], 0, 0
    for _ in range(draws):
        if min(accepted.values()) >= want:
            break
        tpl = random_rules(rng)
        sig = repr(sorted(tpl.items()))
        if sig in seen:
            continue
        seen.add(sig)
        V = Weights(tpl)
        L, N = 2, 4 if len(V.kinds) == 2 else 3
        if V.why:
            refused += 1
            if refused % 10 == 0:
                naive_fail += brute(process(tpl), Naive(tpl), L, N)[2] is not None
            continue
        if accepted[V.case] >= want:
            continue
        accepted[V.case] += 1
        fail = brute(process(tpl), V, L, N)[2]
        if fail:
            fails.append(f'{tpl}: {fail}')
    ok = not fails and min(accepted.values()) >= want
    report('random', ok, f'{accepted["a"]} rule sets by (a) and {accepted["b"]} by (b) pass the brute force '
                         f'at levels <= 2 and length <= 4 (3 for three kinds); of every tenth refused one, '
                         f'{naive_fail} of {refused // 10} fail the weight alone'
                         + ('; ' + '; '.join(fails[:2]) if fails else ''))


def mutations(tpl):
    """(label, rules) for small changes of the rules."""
    out = []
    kinds = sorted(k for k in tpl if k != 'K')

    def put(kd, s=None, temps=None):
        s0, hd, t0 = tpl[kd]
        new = dict(tpl)
        new[kd] = (s0 if s is None else s, hd, tuple(t0) if temps is None else tuple(temps))
        return new

    for kd in kinds:
        s, hd, temps = tpl[kd]
        temps = list(temps)
        for i, (letters, base) in enumerate(temps):
            for j, (x, st) in enumerate(letters):
                if x != 'K':
                    for st2 in (0, 1) if st == -1 else (-1, 1):
                        L2 = letters[:j] + ((x, st2),) + letters[j + 1:]
                        out.append((f'{kd} word {i}: letter {j} at step {st2:+d}',
                                    put(kd, temps=temps[:i] + [(L2, base)] + temps[i + 1:])))
            for y in kinds:
                for st2 in (-1, 0):
                    out.append((f'{kd} word {i}: {y}({st2:+d}) in front',
                                put(kd, temps=temps[:i] + [(((y, st2),) + letters, base)] + temps[i + 1:])))
            out.append((f'{kd} word {i}: K behind', put(kd, temps=temps[:i] + [(letters + (('K', None),), base)]
                                                         + temps[i + 1:])))
            for b2 in ['X'] + list(range(s)):
                if b2 != base:
                    out.append((f'{kd} word {i} on {b2}', put(kd, temps=temps[:i] + [(letters, b2)] + temps[i + 1:])))
            if len(temps) > 1:
                out.append((f'{kd} without word {i}', put(kd, temps=temps[:i] + temps[i + 1:])))
        if len(temps) > 1:
            out.append((f'{kd} words in turn', put(kd, temps=temps[1:] + temps[:1])))
        out.append((f'{kd} takes {s + 1}', put(kd, s=s + 1)))
        if s > 1:
            out.append((f'{kd} takes {s - 1}', put(kd, s=s - 1,
                                                   temps=[(lt, b) for lt, b in temps if b == 'X' or b < s - 1])))
        for y in kinds:
            out.append((f'{kd} builds {y}(0) on the rest', put(kd, temps=temps + [(((y, 0),), 'X')])))
    return out


MUTATED = ['λx y z.y (x (x z))', 'λx y z.y (λu.x (x z)) (λu.z)',
           'λx y z.y (x (x z)) y', 'λx y z u.y (x (x z)) y']


def check_mutations():
    accepted, refused, naive_fail, fails = 0, 0, 0, []
    for op in MUTATED:
        proc, V0 = weights_of(op)
        roots = proc.roots(3)
        for label, tpl in mutations(proc.tpl):
            V = Weights(tpl, roots)
            L, N = 2, 4 if len(V.kinds) == 2 else 3
            if V.why:
                refused += 1
                naive_fail += brute(process(tpl), Naive(tpl), L, N)[2] is not None
                continue
            accepted += 1
            fail = brute(process(tpl), V, L, N)[2]
            if fail:
                fails.append(f'{op}, {label}: {fail}')
    ok = not fails and accepted > 0 and refused > 0
    report('mutations', ok, f'{accepted} mutations accepted, each passes the brute force; {refused} refused, '
                            f'of which {naive_fail} fail the weight alone'
                            + ('; ' + '; '.join(fails[:2]) if fails else ''))


# ---------------------------------------------------------- one operator

def run_one(op, R=8):
    F = T.parse(op)
    proc = WP.derive(F)
    V = Weights(proc.tpl, proc.roots(3))
    for line in proc.rules_text():
        print(f'rule            {line}')
    print(f'verdict         {V.verdict()}')
    if V.why:
        return
    print(f'NEED            {"yes" if WP.NEED.certificate(F) else "not shown"}')
    print(f'rebuilds        nf(F^n w) for n <= 3: {"yes" if rebuilds(F, proc) else "NO"}')
    for L, N in ((3, 4), (2, 5)):
        w, e, fail = brute(proc, V, L, N)
        print(f'brute           levels <= {L}, length <= {N}: {w} words, {e} edges, {fail or "every child below"}')
    for n in range(1, R + 1):
        info, order = proc.explore(proc.roots(n), 400000)
        bad = sum(1 for W, (_, kids) in info.items() for C in kids if not V.key(C) < V.key(W))
        tie = sum(1 for W, (_, kids) in info.items() for C in kids if V.phi(C) == V.phi(W))
        depth = {}
        for W in order:
            depth[W] = max((1 + depth[C] for C in info[W][1]), default=0)
        print(f'n = {n}           {len(info)} words, {bad} edges that do not fall, {tie} where the weight '
              f'ties; depth/bound '
              + ', '.join(f'{depth[r]}/{V.bound(r)}' for r in proc.roots(n)))


KIND_W = {'G': 1, 'D': 2}


def explore_kind_weights(c=3, R=7):
    """An exploration, not a check: Phi_w(W) = sum of w(kind) c^k over the
    letters other than K, on the 11 passing processes left."""
    print(f'exploration, no verdict: w(G.) = 1, w(D.) = 2, K weighs 0, c = {c}')
    for op in WC.K_ONLY + TWO_ARG:
        proc = WP.derive(T.parse(op))

        def phi(W):
            return sum(KIND_W[x[0]] * c ** k for x, k in W if x != 'K')
        up = edges = 0
        for n in range(1, R + 1):
            info, _ = proc.explore(proc.roots(n), 400000)
            for W, (_, kids) in info.items():
                for C in kids:
                    edges += 1
                    up += not phi(C) < phi(W)
        kinds = sorted(k for k in proc.tpl if k != 'K')
        N = 4 if len(kinds) == 2 else 3
        bad = total = 0
        for n in range(N + 1):
            for W in itertools.product(alphabet(kinds, 2), repeat=n):
                for C in proc.children(W)[1]:
                    total += 1
                    bad += not phi(C) < phi(W)
        print(f'{op}: reached edges for n <= {R} that do not fall: {up} of {edges}; edges from every '
              f'word at levels <= 2 and length <= {N} that do not fall: {bad} of {total}', flush=True)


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
                V = Weights(proc.tpl, proc.roots(3))
                verdict = V.verdict()
                key = f'({V.case})' if not V.why else 'refused'
            tally[key] = tally.get(key, 0) + 1
            print('\t'.join(r[:4] + [verdict]), flush=True)
    print('# ' + ', '.join(f'{k} {v}' for k, v in sorted(tally.items())) + f'; {time.time() - t0:.0f}s')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator')
    ap.add_argument('--from', dest='files', nargs='+')
    ap.add_argument('--kind-weights', action='store_true')
    cfg = ap.parse_args()
    if cfg.kind_weights:
        explore_kind_weights()
        return 0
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
