#!/usr/bin/env python3
"""LOOKAHEAD, a weight read off the rules of a word process (#182).

notes/last-process.md closes one derived word process with a weight that
looks ahead along the word. Issue #182 asks whether such a weight can be read
off the rules of any derived process in which every letter takes one word and
every head is X, with a check from the rules alone that its recursion ends.

notes/look-ahead-weights.md answers in part. Lemma P folds each run of K's
into the letter before it, and keeps the K's in front of a pushed word
pending. The fold sends the children of a word, in order, to the children of
its image, as long as no folded letter pushes nothing. Lemma E lists the
children of a folded word and names, for each one, the letter that pays for
it. Theorem L defines a weight from the rules: if the recursion that defines
it ends, the rank (top level, Φ) falls along every edge, and every tree is
finite. Lemma Z checks from the rules alone that the recursion ends: steps
never rise (S), no letter sees through a block without a restart (NT), and
the calls that keep the top level pass the size-change test of Lee, Jones and
Ben-Amram on the levels of a letter and of the letter after it.

Of the 169 one-word head-X processes of wordcorpus.py, the fold leaves 83
in which no folded letter pushes nothing. The check accepts 74 of them: the
68 that Theorem M accepts, and 6 of the 7 that four earlier notes close by
other means. It refuses the 8 unbounded ones and one closed process. No operator is newly settled. The script imports
wordcorpus.py, and through it wordmultisets.py and the scripts it loads, all
unchanged.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  scope     the 169 one-word head-X processes by their verdict in
            wordcorpus.py, and the 83 whose folded letters close without one
            that pushes nothing
  fold      Lemma P: for each of the 169, every word with levels <= 2 and
            length <= F whose fold has no letter that pushes nothing: the
            fold sends its children, in order, to the children of its fold
  check     Lemma Z accepts 74 of the 83: those of cases (i)-(iii) and 6 of
            the 7 others; it refuses the 8 unbounded ones and
            λx y z.y (λu v.y) (x (x z)), on whose folded words with levels
            <= L and length <= M the rank still falls
  children  Lemma E, for each accepted process, on every folded word with
            levels <= L and length <= M: the children paid by each letter
            are its own prefixes on its rest, the others are the rest after a
            stop or have a lower top level
  weight    Theorem L on the same words: the recursion ends and the rank
            falls along every edge
  reached   for each accepted process and n <= R, the first W words reached
            from the root: the fold commutes and the rank falls
  cycles    for each of the 8 unbounded processes in scope, the recursion of
            the weight meets a call that it is already making (a call past
            the cap does not count)
  sample    Lemma E and Theorem L on S random folded words, with levels <= 12
            and length <= 12, seed 182
  mutants   four mutants fail: the fold without pending K's, the weight
            without its 1, the size-change test with every arc strict, and
            the check without (S) on rules with a step-0 letter on the word
            taken, where w(Dv2 | Gv2^j) calls w(Dv2 | Gv2^(j+1))

Usage:
  python3 lookahead.py [--levels L] [--length M] [--fold F] [--reach R]
                       [--words W] [--sample S]
                       the checks; L = 3, M = 4, F = 4, R = 6, W = 3000,
                       S = 3000
  python3 lookahead.py --process 'λx y z.y y (x (x (λu.z)))'
                       the folded rules of one operator, the verdict of the
                       check, and the size-change graph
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


WCo = _load('wordcorpus', HERE / 'wordcorpus.py')
WP, WM, WC, T, NEED = WCo.WP, WCo.WM, WCo.WC, WCo.T, WCo.NEED

K = 'K'
CALLS = 3_000_000
OUT_OF_SCOPE = 'λx y z.y (λu v.y) (x (x z))'


class Loop(Exception):
    """The recursion of the weight meets a call that it is already making."""


def one_word(proc):
    """Every letter takes one word and every head is X."""
    return all(s == 1 and hd == 'X' for s, hd, _ in proc.tpl.values())


def name(x, m):
    return x if m == 0 else f'{x}/{m}'


# ------------------------------------------------------- Lemma P: the fold

def split_rule(letters):
    """A rule word: the number of its leading K's, then each other letter
    with its step and the number of K's after it."""
    i = 0
    while i < len(letters) and letters[i][0] == K:
        i += 1
    lead, body = i, []
    while i < len(letters):
        x, st = letters[i]
        j = i + 1
        while j < len(letters) and letters[j][0] == K:
            j += 1
        body.append((x, st, j - i - 1))
        i = j
    return lead, tuple(body)


def fold(W):
    """Leading K's dropped; each other letter (x, k) followed by m K's becomes
    (x, m, k), and (x, 0, 0) if it is a stop."""
    i = 0
    while i < len(W) and W[i][0] == K:
        i += 1
    out = []
    while i < len(W):
        x, k = W[i]
        j = i + 1
        while j < len(W) and W[j][0] == K:
            j += 1
        out.append((x, j - i - 1 if k else 0, k))
        i = j
    return tuple(out)


def top(V):
    return max((z[-1] for z in V if z[-1] is not None), default=0)


class Folded:
    """The folded reading of a one-word head-X process (Lemma P), the payers
    of its children (Lemma E), the weight (Theorem L) and the check from the
    rules (Lemma Z)."""

    def __init__(self, tpl, pattern, cap=60, plus=1, pending=True):
        self.tpl, self.plus, self.pending = tpl, plus, pending
        self._rules = {}
        self.why = None
        self.kinds, self.pend = self._closure(pattern, cap)
        self.memo, self.active, self.calls, self.cap = {}, set(), 0, CALLS

    def n(self, x):
        return len(self.tpl[x][2])

    def rule(self, x, m):
        """The rule words left to x/m, the templates of x after the first m:
        (lead, body, built on the rest)."""
        r = self._rules.get((x, m))
        if r is None:
            r = tuple(split_rule(letters) + (base == 'X',) for letters, base in self.tpl[x][2][m:])
            self._rules[(x, m)] = r
        return r

    def put(self, lead, body, k, base):
        """The entry (pending K's, folded word) that a rule word at level k
        builds on the entry base: the K's pending in front of base follow
        the last letter of the rule word."""
        p, U = base
        if not self.pending:
            p = 0
        if not body:
            return lead + p, U
        last = len(body) - 1
        word = tuple((x, 0 if k + st == 0 else m + (p if i == last else 0), k + st)
                     for i, (x, st, m) in enumerate(body))
        return lead, word + U

    def children(self, V):
        """The children of the folded word V; None if a letter pushes nothing."""
        stack = []
        for i, (x, m, k) in enumerate(V):
            R = V[i + 1:]
            if k == 0:
                return [R] + [U for _, U in stack]
            if m >= self.n(x):
                return None
            a = stack.pop(0) if stack else (0, ())
            stack = [self.put(lead, body, k, (m, R) if on_rest else a)
                     for lead, body, on_rest in self.rule(x, m)] + stack
        return [U for _, U in stack]

    def _closure(self, pattern, cap):
        """The folded letters x/m that occur in the trees, and the counts of
        pending K's; self.why if one pushes nothing or they do not close."""
        kinds = {(x, m) for W in pattern for x, m, k in fold(W) if k}
        pend = {0}
        while True:
            for x, m in sorted(kinds):
                if m >= self.n(x):
                    self.why = f'the folded letter {name(x, m)} pushes nothing'
                    return kinds, pend
            nk, npd = set(kinds), set(pend)
            for x, m in kinds:
                for lead, body, on_rest in self.rule(x, m):
                    ps = {m} if on_rest else pend
                    if not body:
                        npd |= {lead + p for p in ps}
                        continue
                    npd.add(lead)
                    for i, (y, st, mm) in enumerate(body):
                        nk |= {(y, mm + p) for p in ps} if i == len(body) - 1 else {(y, mm)}
            if nk == kinds and npd == pend:
                return kinds, pend
            kinds, pend = nk, npd
            if len(kinds) > cap or max(pend) > cap:
                self.why = 'the folded letters do not close'
                return kinds, pend

    # ------------------------------------------------ Lemma E: the payers

    def restart(self, x, m):
        """The first rule word left to x/m is built on the rest."""
        return self.rule(x, m)[0][2]

    def extender(self, z):
        return z[2] > 0 and not self.restart(z[0], z[1])

    def front(self, U):
        """The leading run of extenders, then the next letter if it restarts;
        a stop ends it and is left out."""
        out = []
        for z in U:
            if z[2] == 0:
                break
            out.append(z)
            if self.restart(z[0], z[1]):
                break
        return tuple(out)

    def payers(self, V):
        """The children of V in order, each with its payer: 'stop' for the
        rest after a stop, 'start' for a word built on the empty word, or
        the index of the letter whose rest it is built on."""
        f, covered = None, []
        for i, (x, m, k) in enumerate(V):
            R = V[i + 1:]
            if k == 0:
                return [(R, 'stop')] + self._flat(f, covered)
            a = f if f is not None else ((0, ()), 'start')
            ents = [(self.put(lead, body, k, (m, R) if on_rest else a[0]), i if on_rest else a[1])
                    for lead, body, on_rest in self.rule(x, m)]
            f, covered = ents[0], [ents[1:]] + covered
        return self._flat(f, covered)

    @staticmethod
    def _flat(f, covered):
        if f is None:
            return []
        return [(e[1], pay) for e, pay in [f] + [c for grp in covered for c in grp]]

    def own(self, y, s):
        """The prefixes that Lemma E charges to y, whose rest has the front
        s: those of its rule words on the rest after the first, and, if y
        restarts, those built on its chain through s."""
        x, m, k = y
        ents = [(self.put(lead, body, k, (m, ())), on_rest) for lead, body, on_rest in self.rule(x, m)]
        out = [e[1] for e, on_rest in ents[1:] if on_rest]
        if not ents[0][1]:
            return out
        chain = ents[0][0]
        for zx, zm, zk in s:
            ents = [(self.put(lead, body, zk, (zm, ()) if on_rest else chain), on_rest)
                    for lead, body, on_rest in self.rule(zx, zm)]
            out += [e[1] for e, on_rest in ents[1:] if not on_rest]
            if ents[0][1]:
                return out
            chain = ents[0][0]
        return out + [chain[1]]

    # ----------------------------------------------- Theorem L: the weight

    def ctx(self, P, i, s):
        """The front after the letter P[i] in P followed by a rest with front s."""
        rest = P[i + 1:]
        if all(self.extender(z) for z in rest):
            return self.front(rest + s)
        return self.front(rest)

    def w(self, y, s):
        if y[2] == 0:
            return 1
        key = (y, s)
        v = self.memo.get(key)
        if v is not None:
            return v
        if key in self.active:
            raise Loop(key)
        self.calls += 1
        if self.calls > self.cap:
            raise Loop(f'more than {self.cap:,} calls')
        self.active.add(key)
        try:
            v = None
            for P in self.own(y, s):
                f = self.phi(P, s)
                v = f if v is None or f > v else v
            v = 0 if v is None else self.plus + v
        finally:
            self.active.discard(key)
        self.memo[key] = v
        return v

    def phi(self, P, s=()):
        """Φ of P, followed by a rest whose front is s. Plain loops keep the
        recursion off the C stack."""
        total = 0
        for i in range(len(P)):
            total += self.w(P[i], self.ctx(P, i, s))
        return total

    def rank(self, V):
        return top(V), self.phi(V)

    # ---------------------------------------- Lemma Z: the check from the rules

    def bumped(self, body, p):
        """The letters (x, m, step) of a rule body with p more K's after the last."""
        last = len(body) - 1
        return [(x, m + (p if i == last else 0), st) for i, (x, st, m) in enumerate(body)]

    def weighted(self, z):
        """z can have prefixes of its own: it restarts or has a rule word on
        the rest after its first."""
        return self.restart(*z) or any(on for _, _, on in self.rule(*z)[1:])

    def lemma_z(self, strict=False, steps=True):
        """(True, number of size-change graphs) if (S), (NT) and the
        size-change test hold; (False, reason) if not."""
        if self.why:
            return False, self.why
        kinds = sorted(self.kinds)
        if steps:
            for x, m in kinds:
                for lead, body, on_rest in self.rule(x, m):
                    for y, st, mm in body:
                        if st > 0 or (not on_rest and st > -1):
                            return False, (f'(S) fails: {name(x, m)} builds {y} at step {st:+d} on '
                                           + ('the rest' if on_rest else 'the word it takes'))
        restarts = [kd for kd in kinds if self.restart(*kd)]
        if restarts:
            trans = [kd for kd in kinds if not self.restart(*kd)
                     and any(not any(self.restart(y, mm) for y, mm, st in self.bumped(self.rule(*kd)[0][1], p))
                             for p in self.pend)]

            def guarded(kd):
                for y, mm, st in self.bumped(self.rule(*kd)[0][1], kd[1]):
                    if st > -1:
                        return False
                    if self.restart(y, mm):
                        return True
                return False

            lettered = [kd for kd in kinds if any(body and not on for _, body, on in self.rule(*kd))]
            if trans and lettered and not all(guarded(kd) for kd in restarts):
                return False, (f'(NT) fails: the block of {name(*trans[0])} has no restart, a block of '
                               f'{name(*lettered[0])} has a letter, and the first rule word of a restart '
                               f'is not guarded')
        edges = self.edges(kinds)
        if strict:
            edges = [(a, b, frozenset((i, j, True) for i, j, _ in G)) for a, b, G in edges]
        return sct(edges)

    def edges(self, kinds):
        """The size-change graphs of the calls of the recursion that can keep
        the top level, between states (y, letter after y) with parameters
        a = level of y and b = level of the letter after; None for no letter."""
        out = []
        for kd in kinds:
            x, m = kd
            rule = self.rule(x, m)
            for lead, body, on_rest in rule:
                if not on_rest:
                    continue
                L = self.bumped(body, m)
                for i, (zx, zm, zst) in enumerate(L):
                    z = (zx, zm)
                    if not self.weighted(z):
                        continue
                    for lam in [None] + kinds:
                        arc = ('a', 'a', zst < 0)
                        if i + 1 < len(L):
                            nx, nm, nst = L[i + 1]
                            out.append(((kd, lam), (z, (nx, nm)), {arc, ('a', 'b', nst < 0)}))
                            if nst < 0:
                                out.append(((kd, lam), (z, None), {arc}))
                        elif lam is None:
                            out.append(((kd, lam), (z, None), {arc}))
                        else:
                            out.append(((kd, lam), (z, lam), {arc, ('b', 'b', False)}))
            if not self.restart(x, m):
                continue
            lead1, body1, _ = rule[0]
            L1 = self.bumped(body1, m)
            pc = lead1 if body1 else lead1 + m
            for lam in kinds:
                for lb_lead, lb_body, on in self.rule(*lam):
                    if on:
                        continue
                    B = self.bumped(lb_body, pc)
                    for i, (zx, zm, zst) in enumerate(B):
                        z = (zx, zm)
                        after = B[i + 1:]
                        if not self.weighted(z) or any(self.restart(y, mm) for y, mm, st in after):
                            continue
                        arc = ('b', 'a', True)
                        src = (kd, lam)
                        if after:
                            nx, nm, nst = after[0]
                            out.append((src, (z, (nx, nm)), {arc, ('b', 'b', True)}))
                            out.append((src, (z, None), {arc}))
                        elif L1:
                            nx, nm, nst = L1[0]
                            out.append((src, (z, (nx, nm)), {arc, ('a', 'b', nst < 0)}))
                            if nst < 0:
                                out.append((src, (z, None), {arc}))
                        else:
                            out.append((src, (z, lam), {arc, ('b', 'b', False)}))
        return [(src, dst, frozenset((i, j, st) for i, j, st in G
                                     if not (j == 'b' and dst[1] is None) and not (i == 'b' and src[1] is None)))
                for src, dst, G in out]


def compose(G1, G2):
    best = {}
    for i, j, s1 in G1:
        for j2, k, s2 in G2:
            if j == j2:
                best[(i, k)] = best.get((i, k), False) or s1 or s2
    return frozenset((i, k, s) for (i, k), s in best.items())


def sct(edges, cap=200000):
    """The size-change test: close the graphs under composition along paths;
    every idempotent graph from a state to itself needs a strict arc from a
    parameter to itself."""
    closure = set(edges)
    by_src = collections.defaultdict(set)
    for e in closure:
        by_src[e[0]].add(e)
    frontier = list(closure)
    while frontier:
        new = []
        for s1, d1, G1 in frontier:
            for _, d2, G2 in list(by_src[d1]):
                e = (s1, d2, compose(G1, G2))
                if e not in closure:
                    closure.add(e)
                    by_src[s1].add(e)
                    new.append(e)
        frontier = new
        if len(closure) > cap:
            return False, f'more than {cap:,} size-change graphs'
    for s, d, G in closure:
        if s == d and compose(G, G) == G and not any(i == j and st for i, j, st in G):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G)) or 'no arc'
            return False, f'size-change test fails: a loop at {state_name(s)} with {arcs}'
    return True, len(closure)


def state_name(s):
    y, lam = s
    return f'({name(*y)}, {name(*lam) if lam else "-"})'


# ------------------------------------------------------------- the corpus

def processes():
    """(operator, F, process, verdict, label, folded) for each one-word
    head-X process of the corpus; label is the case of Theorem M,
    'unbounded', or 'other' (closed by other means)."""
    out = []
    for n, op, F, proc, V in WCo.corpus():
        if not one_word(proc):
            continue
        if not V.why:
            label = V.case
        elif WCo.unbounded(proc):
            label = 'unbounded'
        else:
            label = 'other'
        out.append((op, F, proc, V, label, folded(proc)))
    return out


def folded(proc, **kw):
    return Folded(proc.tpl, proc.roots(99), **kw)


def words(alphabet, M):
    for length in range(1, M + 1):
        yield from itertools.product(alphabet, repeat=length)


def folded_alphabet(Fd, L):
    return [(x, 0 if k == 0 else m, k) for x, m in sorted(Fd.kinds) for k in range(L + 1)]


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:8s} {detail}', flush=True)


def check_scope(rows):
    labels = collections.Counter(lab for *_, lab, Fd in rows)
    scope = collections.Counter(lab for *_, lab, Fd in rows if not Fd.why)
    why = collections.Counter('pushes nothing' if 'pushes nothing' in Fd.why else Fd.why
                              for *_, Fd in rows if Fd.why)
    ok = (len(rows) == 169 and dict(labels) == {'i': 81, 'ii': 63, 'iii': 8, 'unbounded': 10, 'other': 7}
          and dict(scope) == {'i': 17, 'ii': 45, 'iii': 6, 'unbounded': 8, 'other': 7}
          and dict(why) == {'pushes nothing': 79, 'the folded letters do not close': 7})
    report('scope', ok, f'{len(rows)} one-word head-X processes: '
           + ', '.join(f'{k} {labels[k]}' for k in ('i', 'ii', 'iii', 'other', 'unbounded'))
           + f'; in scope {sum(scope.values())}: '
           + ', '.join(f'{k} {scope[k]}' for k in ('i', 'ii', 'iii', 'other', 'unbounded'))
           + '; out of scope: ' + ', '.join(f'{k} {v}' for k, v in sorted(why.items())))


def check_fold(rows, Fl, mutant=False):
    """Lemma P on short words; with mutant, the fold forgets pending K's and
    must fail somewhere."""
    nw = skipped = 0
    bad = []
    for op, F, proc, V, lab, Fd in rows:
        Fm = folded(proc, pending=False) if mutant else Fd
        kinds = sorted(proc.tpl)
        alphabet = [(K, None)] + [(x, k) for x in kinds if x != K for k in range(3)]
        for W in words(alphabet, Fl):
            got = Fm.children(fold(W))
            if got is None:
                skipped += 1
                continue
            nw += 1
            want = [fold(C) for C in proc.children(W)[1]]
            if got != want:
                bad.append((op, W))
                if mutant:
                    return True, op, W
                break
    if mutant:
        return False, None, None
    report('fold', not bad, f'{nw:,} words with levels <= 2 and length <= {Fl} in the 169 processes: '
           f'the fold sends the children of each, in order, to those of its fold; {skipped:,} words '
           f'whose fold has a letter that pushes nothing left out'
           + (f'; fails: {bad[:3]}' if bad else ''))


def weight_holds(Fd, L, M):
    """(True, edges) if the recursion ends and the rank falls on every
    folded word with levels <= L and length <= M; (False, edges) if not."""
    n = 0
    for V in words(folded_alphabet(Fd, L), M):
        try:
            r = Fd.rank(V)
            for C in Fd.children(V):
                n += 1
                if Fd.rank(C) >= r:
                    return False, n
        except Loop:
            return False, n
    return True, n


def check_check(rows, L, M):
    acc = collections.Counter()
    refused = []
    for op, F, proc, V, lab, Fd in rows:
        if Fd.why:
            continue
        ok, info = Fd.lemma_z()
        Fd.verdict = (ok, info)
        if ok:
            acc[lab] += 1
        else:
            refused.append((op, lab, info))
    unb = [r for r in refused if r[1] == 'unbounded']
    closed = [r for r in refused if r[1] != 'unbounded']
    by = collections.Counter('(NT)' if '(NT)' in info else 'size-change' if 'size-change' in info else info
                             for _, _, info in unb)
    holds = [weight_holds(Fd, L, M) for op, F, proc, V, lab, Fd in rows if op in [c[0] for c in closed]]
    ok = (dict(acc) == {'i': 17, 'ii': 45, 'iii': 6, 'other': 6} and len(unb) == 8
          and [op for op, _, _ in closed] == [OUT_OF_SCOPE] and all(h for h, _ in holds))
    report('check', ok, f'Lemma Z accepts {sum(acc.values())} of 83: '
           + ', '.join(f'{k} {acc[k]}' for k in ('i', 'ii', 'iii', 'other'))
           + f'; refuses the {len(unb)} unbounded ones ('
           + ', '.join(f'{v} by {k}' for k, v in sorted(by.items())) + ') and '
           + '; '.join(f'{op} ({info.split(":")[0]})' for op, _, info in closed)
           + ''.join(f', though on its {n:,} edges between folded words with levels <= {L} and length <= {M} '
                     f'the recursion ends and the rank falls' for h, n in holds if h))


def accepted(rows):
    return [r for r in rows if not r[5].why and r[5].verdict[0]]


def payer_fails(Fd, V, kids):
    """The ways in which Lemma E fails on V, as a list of strings."""
    pays = Fd.payers(V)
    if [U for U, _ in pays] != kids:
        return ['the payers list other children']
    bad = []
    by = collections.defaultdict(list)
    for U, pay in pays:
        if pay == 'stop':
            continue
        if pay == 'start':
            if top(U) >= top(V):
                bad.append(f'{U} is built on the empty word without a lower top level')
            continue
        by[pay].append(U)
    for i, z in enumerate(V):
        if z[2] == 0:
            break
        R = V[i + 1:]
        want = sorted(P + R for P in Fd.own(z, Fd.front(R)))
        if sorted(by.get(i, [])) != want:
            bad.append(f'letter {i} of {V} pays for {by.get(i, [])}, not {want}')
    return bad


def check_children_weight(rows, L, M):
    nw = ne = 0
    bad_e, bad_w = [], []
    for op, F, proc, V0, lab, Fd in accepted(rows):
        for V in words(folded_alphabet(Fd, L), M):
            kids = Fd.children(V)
            nw += 1
            bad_e += [(op, b) for b in payer_fails(Fd, V, kids)][:1]
            try:
                r = Fd.rank(V)
                for C in kids:
                    ne += 1
                    if Fd.rank(C) >= r:
                        bad_w.append((op, V, C))
            except Loop as e:
                bad_w.append((op, V, f'loop {e}'))
    report('children', not bad_e, f'{nw:,} folded words with levels <= {L} and length <= {M} in the '
           f'accepted processes: each letter pays exactly for its own prefixes on its rest; the other '
           f'children are the rest after a stop or have a lower top level'
           + (f'; fails: {bad_e[:3]}' if bad_e else ''))
    report('weight', not bad_w, f'on the same words the recursion ends and the rank falls along all '
           f'{ne:,} edges' + (f'; fails: {bad_w[:3]}' if bad_w else ''))


def check_reached(rows, R, cap):
    total = full = 0
    bad = []
    for op, F, proc, V0, lab, Fd in accepted(rows):
        for n in range(1, R + 1):
            seen, todo = set(), list(proc.roots(n))
            while todo and len(seen) < cap:
                W = todo.pop()
                if W in seen:
                    continue
                seen.add(W)
                kids = proc.children(W)[1]
                fW = fold(W)
                try:
                    if Fd.children(fW) != [fold(C) for C in kids]:
                        bad.append((op, n, W, 'fold'))
                    r = Fd.rank(fW)
                    if any(Fd.rank(fold(C)) >= r for C in kids):
                        bad.append((op, n, W, 'rank'))
                except Loop as e:
                    bad.append((op, n, W, f'loop {e}'))
                todo.extend(C for C in kids if C not in seen)
            total += len(seen)
            full += not todo
    n_acc = len(accepted(rows))
    report('reached', not bad, f'{total:,} words reached from the roots for n <= {R} in the {n_acc} '
           f'accepted processes, at most {cap:,} a tree ({full} of {n_acc * R} trees whole): the fold '
           f'commutes and the rank falls' + (f'; fails: {bad[:3]}' if bad else ''))


def check_cycles(rows):
    found, missing = [], []
    for op, F, proc, V0, lab, Fd in rows:
        if Fd.why or lab != 'unbounded':
            continue
        hit = None
        for y in folded_alphabet(Fd, 3):
            for s in [()] + [(z,) for z in folded_alphabet(Fd, 3) if z[2]]:
                if y[2] == 0:
                    continue
                try:
                    Fd.w(y, Fd.front(s))
                except Loop as e:
                    if isinstance(e.args[0], tuple):
                        hit = (op, y, s)
                        break
            if hit:
                break
        (found if hit else missing).append(hit or op)
    report('cycles', len(found) == 8 and not missing,
           f'the recursion of the weight meets a call that it is already making in {len(found)} of the 8 '
           f'unbounded processes in scope, from a letter at level <= 3 and the letter after it'
           + (f'; none found in {missing}' if missing else ''))


def check_sample(rows, S, seed=182):
    rng = random.Random(seed)
    acc = accepted(rows)
    bad = []
    ne = 0
    for t in range(S):
        op, F, proc, V0, lab, Fd = acc[t % len(acc)]
        alphabet = sorted(Fd.kinds)
        V = []
        for _ in range(rng.randint(1, 12)):
            x, m = rng.choice(alphabet)
            k = rng.randint(0, 12) if rng.random() < 0.15 else rng.randint(1, 12)
            V.append((x, 0 if k == 0 else m, k))
        V = tuple(V)
        kids = Fd.children(V)
        bad += [(op, b) for b in payer_fails(Fd, V, kids)][:1]
        try:
            r = Fd.rank(V)
            for C in kids:
                ne += 1
                if Fd.rank(C) >= r:
                    bad.append((op, V, C))
        except Loop as e:
            bad.append((op, V, f'loop {e}'))
    report('sample', not bad, f'{S:,} random folded words with levels <= 12 and length <= 12, seed {seed}: '
           f'Lemma E holds and the rank falls along all {ne:,} edges' + (f'; fails: {bad[:3]}' if bad else ''))


def calls(Fd, y, s):
    """The calls w(P[i] | context) that w(y | s) makes."""
    return {(P[i], Fd.ctx(P, i, s)) for P in Fd.own(y, s) for i in range(len(P))}


def check_mutants(rows, Fl):
    found = []
    ok_fold, op, W = check_fold(rows, Fl, mutant=True)
    found.append(f"the fold without pending K's fails on {op} at {W}" if ok_fold else
                 "the fold without pending K's does not fail")
    hit = None
    for op, F, proc, V0, lab, Fd in accepted(rows):
        Fm = folded(proc, plus=0)
        for V in words(folded_alphabet(Fm, 3), 3):
            try:
                r = Fm.rank(V)
                if any(Fm.rank(C) >= r for C in Fm.children(V)):
                    hit = (op, V)
                    break
            except Loop:
                continue
        if hit:
            break
    found.append(f'the weight without its 1 lets the rank stay on {hit[0]} at {hit[1]}' if hit else
                 'the weight without its 1 does not fail')
    strict = [op for op, F, proc, V0, lab, Fd in rows
              if not Fd.why and lab == 'unbounded' and Fd.lemma_z(strict=True)[0]]
    found.append(f'with every arc strict the check accepts {len(strict)} unbounded processes')
    rising = {'K': (1, 'X', ()), 'Dv': (1, 'X', (((('Gv', 0),), 'X'),)), 'Gv': (1, 'X', (((('Dv', 0),), 0),))}
    Fr = Folded(rising, [(('Dv', 5),)])
    s_on, s_off = Fr.lemma_z()[0], Fr.lemma_z(steps=False)[0]
    d, g = ('Dv', 0, 2), ('Gv', 0, 2)
    loops = all((d, (g,) * (j + 1)) in calls(Fr, d, (g,) * j) for j in range(1, 41))
    found.append(f'without (S) the check {"accepts" if s_off else "refuses"} rules in which '
                 f'w(Dv2 | Gv2^j) {"calls" if loops else "does not always call"} w(Dv2 | Gv2^(j+1)) '
                 f'for j = 1..40, so the recursion does not end; (S) {"refuses" if not s_on else "accepts"} them')
    ok = ok_fold and hit is not None and len(strict) >= 1 and s_off and not s_on and loops
    report('mutants', ok, '; '.join(found))


def show(op):
    F = T.parse(op)
    proc = WP.derive(F)
    if not one_word(proc):
        print(f'{op}: not every letter takes one word with head X')
        return
    Fd = folded(proc)
    print(op)
    print('  rules', proc.tpl)
    if Fd.why:
        print('  refused:', Fd.why)
        return
    for x, m in sorted(Fd.kinds):
        print(f'  {name(x, m):6s} {"restart " if Fd.restart(x, m) else "extender"}',
              [(lead, [(name(y, mm), st) for y, st, mm in body], 'rest' if on else 'taken')
               for lead, body, on in Fd.rule(x, m)])
    print('  pending K counts', sorted(Fd.pend))
    ok, info = Fd.lemma_z()
    print('  Lemma Z:', f'accepts, {info} size-change graphs in the closure' if ok else f'refuses: {info}')
    if ok or 'size-change' in str(info):
        for src, dst, G in sorted(Fd.edges(sorted(Fd.kinds)), key=str):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G))
            print(f'    {state_name(src)} -> {state_name(dst)}: {arcs or "no arc"}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--levels', type=int, default=3)
    ap.add_argument('--length', type=int, default=4)
    ap.add_argument('--fold', type=int, default=4)
    ap.add_argument('--reach', type=int, default=6)
    ap.add_argument('--words', type=int, default=3000)
    ap.add_argument('--sample', type=int, default=3000)
    ap.add_argument('--process', metavar='OPERATOR')
    cfg = ap.parse_args()
    if cfg.process:
        show(cfg.process)
        return 0
    t0 = time.time()
    rows = processes()
    check_scope(rows)
    check_fold(rows, cfg.fold)
    check_check(rows, cfg.levels, cfg.length)
    check_children_weight(rows, cfg.levels, cfg.length)
    check_reached(rows, cfg.reach, cfg.words)
    check_cycles(rows)
    check_sample(rows, cfg.sample)
    check_mutants(rows, cfg.fold)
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
