#!/usr/bin/env python3
"""Normal folds: the look-ahead weight with letters that push nothing (#183).

A folded letter x/m at level >= 1, where x has n <= m rule words, pushes
nothing: its K's take all that it pushes, and m - n entries more. It then acts
on the stack exactly like 1 + m - n K's. Replacing such letters by their K's,
from the right, gives every folded word a normal form in which every letter
x/m has m < n, so every letter pushes a word (Lemma N of
notes/normal-folds.md). The normal reading pushes the normal forms of the
entries. Lemma E, Theorem L and Lemma Z of notes/look-ahead-weights.md then
read the normal rules, and they cover all 169 one-word head-X processes of the
corpus.

The checks:
  scope     every step is -1 or 0; every one of the 169 processes has
            finitely many normal letters; the counts of pending K's on its
            entries close, or pass the point from which they no longer
            change any letter
  normal    Lemma N on every word with levels <= 2 and length <= F of the 169:
            the children of the normal form are the normal forms of the
            children, in order
  check     Lemma Z on the normal rules: the verdicts against the labels of
            Theorem M and against lookahead.py on the 83 in its scope; the
            count with NEED; the weight on short words of the refused closed
            process that look-ahead-weights also refuses
  children  Lemma E on every normal word with levels <= L and length <= M of
            the accepted processes
  weight    on the same words the recursion of the weight ends and the rank
            falls along every edge
  reached   the trees of the roots for n <= R, at most W words a tree: the
            normal form commutes with the children and the rank falls
  cycles    in each of the 10 unbounded processes the recursion of the weight
            meets a call that it is already making
  obstacle  in the two refused processes of case (iii) a normal word is its
            own descendant, and the roots for n <= R do not reach it
  sample    S random normal words with levels <= 12 and length <= 12
  mutants   three naive normal forms fail Lemma N (for F >= 4); the weight
            without its 1; every arc strict; the check without (S)

Usage:
  python3 normalfold.py        the checks; F = 4, L = 3, M = 3, R = 6,
                               W = 3000, S = 3000
  python3 normalfold.py --process 'λx y z.y (x (x z)) (λu.y)'
                               the normal rules of one operator, the verdict of
                               the check, and the size-change graphs
"""

import argparse
import collections
import importlib.util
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


LA = _load('lookahead', HERE / 'lookahead.py')
K, Loop, name, fold, top, words = LA.K, LA.Loop, LA.name, LA.fold, LA.top, LA.words
WP, T = LA.WP, LA.T

LEVELS = (1, 2)    # a builder at level 1 makes its letters of step -1 stops; at level >= 2 none
CAP = 60           # a count of pending K's this large means the counts do not close
OTHER = 'λx y z.y (λu v.y) (x (x z))'
OBSTACLES = ('λx y z.y (x (x z)) (λu.y)', 'λx y z.y (x (x z)) (λu v.y)')


# ------------------------------------------------------- Lemma N: the normal form

def normalize(n, letters, carry=0, mode='normal'):
    """Right to left: a stop drops the K's after it; a letter x/m at level >= 1
    with m + carry >= n(x) is replaced by 1 + m + carry - n(x) K's, which join
    the letter before it. Returns (K's left in front, the letters kept). The
    modes other than 'normal' are the naive forms of the mutants."""
    out = []
    for x, m, k in reversed(letters):
        if k == 0:
            out.append((x, 0, 0))
            if mode != 'nostop':
                carry = 0
            continue
        mm = m + carry
        if mm < n(x):
            out.append((x, mm, k))
            carry = 0
        elif mode == 'normal' or mode == 'nostop':
            carry = 1 + mm - n(x)
        elif mode == 'noone':
            carry = mm - n(x)
        else:
            carry = 0
    return carry, tuple(reversed(out))


class Normal(LA.Folded):
    """The normal reading of a one-word head-X process (Lemma N), with the
    weight of Theorem L and the check of Lemma Z read off the normal rules."""

    def __init__(self, tpl, roots, plus=1, mode='normal'):
        self.tpl, self.plus, self.pending, self.mode = tpl, plus, True, mode
        self._rules = {}
        self.kinds, self.pend, self.cpend = self._nclosure(roots)
        self.memo, self.active, self.calls, self.cap = {}, set(), 0, LA.CALLS
        self.verdict = None

    def normal(self, letters, carry=0):
        return normalize(self.n, letters, carry, self.mode)

    def nf(self, W):
        """(pending K's, normal word) of the unfolded word W."""
        i = 0
        while i < len(W) and W[i][0] == K:
            i += 1
        c, V = self.normal(fold(W))
        return i + c, V

    def put(self, lead, body, k, base):
        """The normal form of the entry that a rule word at level k builds on
        the entry base: the K's pending on base follow the last letter."""
        p, U = base
        if not body:
            return lead + p, U
        last = len(body) - 1
        letters = [(x, 0 if k + st == 0 else m + (p if i == last else 0), k + st)
                   for i, (x, st, m) in enumerate(body)]
        c, kept = self.normal(letters)
        return lead + c, kept + U

    def children(self, V):
        """The children of the normal word V in the normal reading."""
        stack = []
        for i, (x, m, k) in enumerate(V):
            R = V[i + 1:]
            if k == 0:
                return [R] + [U for _, U in stack]
            a = stack.pop(0) if stack else (0, ())
            stack = [self.put(lead, body, k, (m, R) if on_rest else a)
                     for lead, body, on_rest in self.rule(x, m)] + stack
        return [U for _, U in stack]

    def abody(self, body, p, k):
        """(K's left in front, [(x, m, step, stop)]) of a rule body that a
        letter at level k builds with p K's pending after it."""
        c, kept = self.put(0, body, k, (p, ()))
        return c, [(x, m, lv - k, lv == 0) for x, m, lv in kept]

    def saturation(self):
        """A count of pending K's from which on the letters of the normal form
        of every rule word no longer change: past the sum of the numbers of
        rule words of its letters, every letter after its last stop is
        replaced by K's."""
        return 1 + max((sum(self.n(y) for y, st, mm in body)
                        for x in self.tpl for lead, body, on in self.rule(x, 0)), default=0)

    def _nclosure(self, roots):
        """The normal letters x/m that occur in the trees, the counts of
        pending K's on entries, and those on the chains of Lemma E. A count
        that reaches CAP stands for every count: past the saturation the
        letters no longer change, so then every count is taken."""
        assert self.saturation() < CAP
        kinds = {(x, m) for W in roots for x, m, k in self.nf(W)[1] if k}
        pend = {0}
        self.every = False
        while True:
            nk, npd = set(kinds), set(pend)
            for x, m in kinds:
                for lead, body, on_rest in self.rule(x, m):
                    for p in ({m} if on_rest else pend):
                        for k in LEVELS:
                            q, U = self.put(lead, body, k, (p, ()))
                            npd.add(min(q, CAP))
                            nk |= {(y, mm) for y, mm, lv in U if lv}
            if max(npd) >= CAP:
                npd, self.every = set(range(CAP + 1)), True
            if nk == kinds and npd == pend:
                break
            kinds, pend = nk, npd
        cp = {min(self.put(*self.rule(x, m)[0][:2], k, (m, ()))[0], CAP)
              for x, m in kinds if self.restart(x, m) for k in LEVELS}
        while True:
            ncp = cp | {min(self.put(*self.rule(x, m)[0][:2], k, (p, ()))[0], CAP)
                        for x, m in kinds if not self.restart(x, m) for p in cp for k in LEVELS}
            if ncp and max(ncp) >= CAP:
                ncp = set(range(CAP + 1))
            if ncp == cp:
                break
            cp = ncp
        return kinds, pend, cp

    # -------------------------------------------- Lemma Z on the normal rules

    def ends(self, letters):
        return any(stop or self.restart(y, mm) for y, mm, st, stop in letters)

    def lemma_z(self, strict=False, steps=True):
        """(True, number of size-change graphs) if (S), (NT) and the
        size-change test hold on the normal rules; (False, reason) if not."""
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
                     and any(not self.ends(self.abody(self.rule(*kd)[0][1], p, k)[1])
                             for p in self.cpend for k in LEVELS)]

            def guarded(kd):
                for k in LEVELS:
                    ok = False
                    for y, mm, st, stop in self.abody(self.rule(*kd)[0][1], kd[1], k)[1]:
                        if st > -1:
                            break
                        if stop or self.restart(y, mm):
                            ok = True
                            break
                    if not ok:
                        return False
                return True

            lettered = [kd for kd in kinds
                        if any(not on and any(self.abody(body, p, k)[1] for p in self.pend for k in LEVELS)
                               for _, body, on in self.rule(*kd))]
            if trans and lettered and not all(guarded(kd) for kd in restarts):
                return False, (f'(NT) fails: the first rule word of {name(*trans[0])} can hold no restart, '
                               f'a rule word of {name(*lettered[0])} on the word it takes has a letter, and '
                               f'the first rule word of a restart is not guarded')
        edges = self.edges(kinds)
        if strict:
            edges = [(a, b, frozenset((i, j, True) for i, j, _ in G)) for a, b, G in edges]
        return LA.sct(edges)

    def edges(self, kinds):
        """The size-change graphs of the two kinds of call that can keep the
        top level, read off the normal forms of the rule words, for a maker
        at level 1 and at level >= 2."""
        out = []
        for kd in kinds:
            x, m = kd
            rule = self.rule(x, m)
            for lead, body, on_rest in rule:
                if not on_rest:
                    continue
                for k in LEVELS:
                    L = self.abody(body, m, k)[1]
                    for i, (zx, zm, zst, zstop) in enumerate(L):
                        z = (zx, zm)
                        if zstop or not self.weighted(z):
                            continue
                        arc = ('a', 'a', zst < 0)
                        for lam in [None] + kinds:
                            if i + 1 < len(L):
                                nx, nm, nst, nstop = L[i + 1]
                                if nstop:
                                    out.append(((kd, lam), (z, None), {arc}))
                                else:
                                    out.append(((kd, lam), (z, (nx, nm)), {arc, ('a', 'b', nst < 0)}))
                            elif lam is None:
                                out.append(((kd, lam), (z, None), {arc}))
                            else:
                                out.append(((kd, lam), (z, lam), {arc, ('b', 'b', False)}))
            if not self.restart(x, m):
                continue
            lead1, body1, _ = rule[0]
            for ky in LEVELS:
                pc, U1 = self.put(lead1, body1, ky, (m, ()))
                L1 = [(y, mm, lv - ky, lv == 0) for y, mm, lv in U1]
                for lam in kinds:
                    for lb_lead, lb_body, on in self.rule(*lam):
                        if on:
                            continue
                        for kl in LEVELS:
                            B = self.abody(lb_body, pc, kl)[1]
                            for i, (zx, zm, zst, zstop) in enumerate(B):
                                z = (zx, zm)
                                after = B[i + 1:]
                                if zstop or not self.weighted(z) or self.ends(after):
                                    continue
                                arc = ('b', 'a', True)
                                src = (kd, lam)
                                if after:
                                    nx, nm, nst, nstop = after[0]
                                    out.append((src, (z, (nx, nm)), {arc, ('b', 'b', True)}))
                                    out.append((src, (z, None), {arc}))
                                elif L1:
                                    nx, nm, nst, nstop = L1[0]
                                    if nstop:
                                        out.append((src, (z, None), {arc}))
                                    else:
                                        out.append((src, (z, (nx, nm)), {arc, ('a', 'b', nst < 0)}))
                                else:
                                    out.append((src, (z, lam), {arc, ('b', 'b', False)}))
        return [(src, dst, frozenset((i, j, st) for i, j, st in G
                                     if not (j == 'b' and dst[1] is None) and not (i == 'b' and src[1] is None)))
                for src, dst, G in out]


# ------------------------------------------------------------- the corpus

def root_words(proc):
    """The roots for n = 1, where the letters of step -1 are stops, and for
    larger n, where none is."""
    return [r for n in (1, 2, 3, 99) for r in proc.roots(n)]


def normal_of(proc, **kw):
    return Normal(proc.tpl, root_words(proc), **kw)


def processes():
    """(operator, F, process, verdict, label, folded, normal) for each of the
    169 one-word head-X processes; label as in lookahead.py."""
    return [row + (normal_of(row[2]),) for row in LA.processes()]


def alphabet(Nd, L):
    return sorted({(x, 0 if k == 0 else m, k) for x, m in Nd.kinds for k in range(L + 1)})


def unfold(V):
    W = []
    for x, m, k in V:
        W.append((x, k))
        W += [(K, None)] * m
    return tuple(W)


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:8s} {detail}', flush=True)


def check_scope(rows):
    labels = collections.Counter(r[4] for r in rows)
    before = collections.Counter('pushes nothing' if 'pushes nothing' in Fd.why else Fd.why
                                 for *_, Fd, Nd in rows if Fd.why)
    sizes = [len(Nd.kinds) for *_, Nd in rows]
    every = sum(Nd.every for *_, Nd in rows)
    most = max(max(Nd.pend) for *_, Nd in rows if not Nd.every)
    sat = max(Nd.saturation() for *_, Nd in rows)
    steps = {st for *_, Nd in rows for x in Nd.tpl for lead, body, on in Nd.rule(x, 0) for y, st, mm in body}
    rsteps = {k - 99 for r in rows for W in r[2].roots(99) for x, k in W if k is not None}
    ok = (len(rows) == 169 and dict(labels) == {'i': 81, 'ii': 63, 'iii': 8, 'unbounded': 10, 'other': 7}
          and dict(before) == {'pushes nothing': 79, 'the folded letters do not close': 7}
          and steps | rsteps <= {-1, 0} and sat < CAP)
    report('scope', ok, f'{len(rows)} one-word head-X processes: '
           + ', '.join(f'{k} {labels[k]}' for k in ('i', 'ii', 'iii', 'other', 'unbounded'))
           + f'; the 86 that the fold of lookahead.py leaves out ('
           + ', '.join(f'{v} {k}' for k, v in sorted(before.items()))
           + f') included; every step of a rule word or a root is -1 or 0, so builders at levels 1 and 2 '
           f'stand for all; each has {min(sizes)} to {max(sizes)} normal letters; the counts of pending K\'s '
           f'close at most {most} in {len(rows) - every}, and in the other {every} they reach {CAP} and every '
           f'count is taken, which is safe since the normal form of every rule word stops changing from '
           f'{sat} pending K\'s on')


def lemma_n_fails(proc, Nd, Fl):
    """(words, words whose fold has a letter that pushes nothing, the first
    word on which Lemma N fails or None)."""
    kinds = sorted(proc.tpl)
    alpha = [(K, None)] + [(x, k) for x in kinds if x != K for k in range(3)]
    nw = npn = 0
    for W in words(alpha, Fl):
        V = Nd.nf(W)[1]
        nw += 1
        if any(k and m >= Nd.n(x) for x, m, k in fold(W)):
            npn += 1
        if Nd.children(V) != [Nd.nf(C)[1] for C in proc.children(W)[1]]:
            return nw, npn, W
    return nw, npn, None


def check_normal(rows, Fl):
    nw = npn = 0
    bad = []
    for op, F, proc, V0, lab, Fd, Nd in rows:
        a, b, W = lemma_n_fails(proc, Nd, Fl)
        nw, npn = nw + a, npn + b
        if W is not None:
            bad.append((op, W))
    report('normal', not bad, f'{nw:,} words with levels <= 2 and length <= {Fl} in the 169 processes, '
           f'{npn:,} of them with a folded letter that pushes nothing: the children of each normal form '
           f'are the normal forms of the children, in order' + (f'; fails: {bad[:3]}' if bad else ''))


def weight_holds(Nd, L, M):
    """(True, edges) if the recursion ends and the rank falls on every normal
    word with levels <= L and length <= M; (False, edges) if not."""
    n = 0
    for V in words(alphabet(Nd, L), M):
        try:
            r = Nd.rank(V)
            for C in Nd.children(V):
                n += 1
                if Nd.rank(C) >= r:
                    return False, n
        except Loop:
            return False, n
    return True, n


def check_check(rows, L, M):
    acc = collections.Counter()
    refused = []
    for op, F, proc, V, lab, Fd, Nd in rows:
        ok, info = Nd.lemma_z()
        Nd.verdict = (ok, info)
        if ok:
            acc[lab] += 1
        else:
            refused.append((op, lab, info))
    unb = [r for r in refused if r[1] == 'unbounded']
    closed = [r for r in refused if r[1] != 'unbounded']
    by = collections.Counter('(NT)' if '(NT)' in info else 'size-change' if 'size-change' in info else info
                             for _, _, info in unb)
    other = [Nd for op, F, proc, V, lab, Fd, Nd in rows if op == OTHER]
    holds = weight_holds(other[0], L, M)
    old = [(op, Fd.lemma_z()[0], Nd.verdict[0]) for op, F, proc, V, lab, Fd, Nd in rows if not Fd.why]
    changed = [op for op, a, b in old if a != b]
    need = sum(1 for op, F, proc, V, lab, Fd, Nd in rows if Nd.verdict[0] and LA.NEED.certificate(F))
    graphs = max(Nd.verdict[1] for *_, Nd in rows if Nd.verdict[0])
    ok = (dict(acc) == {'i': 81, 'ii': 63, 'iii': 6, 'other': 6} and len(unb) == 10
          and sorted(op for op, _, _ in closed) == sorted(OBSTACLES + (OTHER,)) and holds[0]
          and len(old) == 83 and not changed and need == 88)
    report('check', ok, f'Lemma Z on the normal rules accepts {sum(acc.values())} of 169: '
           + ', '.join(f'{k} {acc[k]}' for k in ('i', 'ii', 'iii', 'other'))
           + f', {need} of them with NEED, with at most {graphs} size-change graphs in a closure; on the '
           + f'{len(old)} processes in the scope of lookahead.py it '
           + ('gives the verdicts of lookahead.py' if not changed else f'changes the verdicts of {changed}')
           + f'; it refuses the {len(unb)} unbounded ones ('
           + ', '.join(f'{v} by {k}' for k, v in sorted(by.items())) + ') and '
           + '; '.join(f'{op} ({lab}, {info.split(":")[0]})' for op, lab, info in closed)
           + (f'; on the {holds[1]:,} edges between normal words of {OTHER} with levels <= {L} and '
              f'length <= {M} the recursion ends and the rank falls' if holds[0] else ''))


def accepted(rows):
    return [r for r in rows if r[6].verdict[0]]


def payer_fails(Nd, V, kids):
    pays = Nd.payers(V)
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
        want = sorted(P + R for P in Nd.own(z, Nd.front(R)))
        if sorted(by.get(i, [])) != want:
            bad.append(f'letter {i} of {V} pays for {by.get(i, [])}, not {want}')
    return bad


def check_children_weight(rows, L, M):
    nw = ne = 0
    bad_e, bad_w = [], []
    for op, F, proc, V0, lab, Fd, Nd in accepted(rows):
        for V in words(alphabet(Nd, L), M):
            kids = Nd.children(V)
            nw += 1
            bad_e += [(op, b) for b in payer_fails(Nd, V, kids)][:1]
            try:
                r = Nd.rank(V)
                for C in kids:
                    ne += 1
                    if Nd.rank(C) >= r:
                        bad_w.append((op, V, C))
            except Loop as e:
                bad_w.append((op, V, f'loop {e}'))
    n_acc = len(accepted(rows))
    report('children', not bad_e, f'{nw:,} normal words with levels <= {L} and length <= {M} in the '
           f'{n_acc} accepted processes: each letter pays exactly for its own prefixes on its rest; the '
           f'other children are the rest after a stop or have a lower top level'
           + (f'; fails: {bad_e[:3]}' if bad_e else ''))
    report('weight', not bad_w, f'on the same words the recursion ends and the rank falls along all '
           f'{ne:,} edges' + (f'; fails: {bad_w[:3]}' if bad_w else ''))


def check_reached(rows, R, cap):
    total = full = 0
    bad = []
    for op, F, proc, V0, lab, Fd, Nd in accepted(rows):
        for n in range(1, R + 1):
            seen, todo = set(), list(proc.roots(n))
            while todo and len(seen) < cap:
                W = todo.pop()
                if W in seen:
                    continue
                seen.add(W)
                kids = proc.children(W)[1]
                V = Nd.nf(W)[1]
                try:
                    if Nd.children(V) != [Nd.nf(C)[1] for C in kids]:
                        bad.append((op, n, W, 'normal form'))
                    r = Nd.rank(V)
                    if any(Nd.rank(Nd.nf(C)[1]) >= r for C in kids):
                        bad.append((op, n, W, 'rank'))
                except Loop as e:
                    bad.append((op, n, W, f'loop {e}'))
                todo.extend(C for C in kids if C not in seen)
            total += len(seen)
            full += not todo
    n_acc = len(accepted(rows))
    report('reached', not bad, f'{total:,} words reached from the roots for n <= {R} in the {n_acc} '
           f'accepted processes, at most {cap:,} a tree ({full} of {n_acc * R} trees whole): the normal '
           f'form commutes and the rank falls' + (f'; fails: {bad[:3]}' if bad else ''))


def check_cycles(rows):
    found, missing = [], []
    for op, F, proc, V0, lab, Fd, Nd in rows:
        if lab != 'unbounded':
            continue
        hit = None
        letters = alphabet(Nd, 3)
        for y in letters:
            if y[2] == 0:
                continue
            for s in [()] + [(z,) for z in letters if z[2]]:
                Nd.memo, Nd.active, Nd.calls = {}, set(), 0
                try:
                    Nd.w(y, Nd.front(s))
                except Loop as e:
                    if isinstance(e.args[0], tuple):
                        hit = (op, y, s)
                        break
            if hit:
                break
        (found if hit else missing).append(hit or op)
    report('cycles', len(found) == 10 and not missing,
           f'the recursion of the weight meets a call that it is already making in {len(found)} of the 10 '
           f'unbounded processes, from a letter at level <= 3 and the letter after it'
           + (f'; none found in {missing}' if missing else ''))


def own_descendant(Nd, V, cap):
    """True if the normal word V is a proper descendant of itself in the
    normal reading, so that its tree is infinite."""
    seen, todo = set(), collections.deque([V])
    while todo and len(seen) < cap:
        for C in Nd.children(todo.popleft()):
            if C == V:
                return True
            if C not in seen:
                seen.add(C)
                todo.append(C)
    return False


def check_obstacle(rows, R, cap):
    out, bad = [], []
    for op, F, proc, V0, lab, Fd, Nd in rows:
        if op not in OBSTACLES:
            continue
        hit = next((V for V in words(alphabet(Nd, 2), 3)
                    if all(k for _, _, k in V) and own_descendant(Nd, V, 300)), None)
        if hit is None:
            bad.append((op, 'no normal word with levels <= 2 and length <= 3 is its own descendant'))
            continue
        W = unfold(hit)
        seen, todo, back = {W}, collections.deque([(W, 0)]), None
        while todo and len(seen) < cap and back is None:
            U, d = todo.popleft()
            for C in proc.children(U)[1]:
                if back is None and Nd.nf(C)[1] == hit:
                    back = d + 1
                if C not in seen:
                    seen.add(C)
                    todo.append((C, d + 1))
        reached, whole = False, 0
        for n in range(1, R + 1):
            seen, todo = set(), list(proc.roots(n))
            while todo and len(seen) < cap:
                U = todo.pop()
                if U in seen:
                    continue
                seen.add(U)
                reached = reached or Nd.nf(U)[1] == hit
                todo.extend(proc.children(U)[1])
            whole += not todo
        Nd.memo, Nd.active, Nd.calls = {}, set(), 0
        try:
            Nd.rank(hit)
            loops = False
        except Loop as e:
            loops = isinstance(e.args[0], tuple)
        if back is None or reached or whole < R or not loops:
            bad.append((op, hit, back, reached, whole, loops))
        out.append(f'{op}: {" ".join(name(x, m) + "_" + str(k) for x, m, k in hit)}, that is the word '
                   f'{" ".join(x + ("" if k is None else "_" + str(k)) for x, k in W)}, which has a '
                   f'descendant {back} steps down with the same normal form')
    report('obstacle', len(out) == 2 and not bad,
           'a normal word is a proper descendant of itself, so its tree is infinite; the unfolded word '
           'confirms it, the recursion of the weight meets itself on it, and no word that the roots reach '
           f'for n <= {R}, in trees explored whole, has its normal form: ' + '; '.join(out)
           + (f'; fails: {bad}' if bad else ''))


def check_sample(rows, S, seed=183):
    rng = random.Random(seed)
    acc = [r for r in accepted(rows) if r[6].kinds]
    bad = []
    ne = 0
    for t in range(S):
        op, F, proc, V0, lab, Fd, Nd = acc[t % len(acc)]
        letters = sorted(Nd.kinds)
        V = []
        for _ in range(rng.randint(1, 12)):
            x, m = rng.choice(letters)
            k = rng.randint(0, 12) if rng.random() < 0.15 else rng.randint(1, 12)
            V.append((x, 0 if k == 0 else m, k))
        V = tuple(V)
        kids = Nd.children(V)
        bad += [(op, b) for b in payer_fails(Nd, V, kids)][:1]
        try:
            r = Nd.rank(V)
            for C in kids:
                ne += 1
                if Nd.rank(C) >= r:
                    bad.append((op, V, C))
        except Loop as e:
            bad.append((op, V, f'loop {e}'))
    report('sample', not bad, f'{S:,} random normal words with levels <= 12 and length <= 12, seed {seed}: '
           f'Lemma E holds and the rank falls along all {ne:,} edges' + (f'; fails: {bad[:3]}' if bad else ''))


def check_mutants(rows, Fl):
    found, ok = [], True
    labels = {r[0]: r[4] for r in rows}
    for mode, what in (('noone', 'carries m + c - n'), ('drop', 'carries nothing'),
                       ('nostop', 'carries through stops')):
        hit, same = None, True
        for op, F, proc, V0, lab, Fd, Nd in rows:
            Nm = normal_of(proc, mode=mode)
            if hit is None:
                W = lemma_n_fails(proc, Nm, Fl)[2]
                if W is not None:
                    hit = (op, W)
            same = same and Nm.lemma_z()[0] == Nd.verdict[0]
        ok = ok and hit is not None
        found.append(f'the normal form that {what} fails Lemma N on {hit[0]} at '
                     f'{" ".join(x + ("" if k is None else str(k)) for x, k in hit[1])}'
                     if hit else f'the normal form that {what} does not fail Lemma N')
        found[-1] += ', and the check gives it ' + ('the same verdicts' if same else 'other verdicts')
    hit = None
    for op, F, proc, V0, lab, Fd, Nd in accepted(rows):
        Nm = normal_of(proc, plus=0)
        for V in words(alphabet(Nm, 3), 3):
            try:
                r = Nm.rank(V)
                if any(Nm.rank(C) >= r for C in Nm.children(V)):
                    hit = (op, V)
                    break
            except Loop:
                continue
        if hit:
            break
    ok = ok and hit is not None
    found.append(f'the weight without its 1 lets the rank stay on {hit[0]}' if hit else
                 'the weight without its 1 does not fail')
    strict = [op for op, F, proc, V0, lab, Fd, Nd in rows if lab == 'unbounded' and Nd.lemma_z(strict=True)[0]]
    ok = ok and len(strict) >= 1
    found.append(f'with every arc strict the check accepts {len(strict)} unbounded processes')
    rising = {'K': (1, 'X', ()), 'Dv': (1, 'X', (((('Gv', 0),), 'X'),)), 'Gv': (1, 'X', (((('Dv', 0),), 0),))}
    Nr = Normal(rising, [(('Dv', 5),)])
    s_on, s_off = Nr.lemma_z()[0], Nr.lemma_z(steps=False)[0]
    d, g = ('Dv', 0, 2), ('Gv', 0, 2)
    loops = all((d, (g,) * (j + 1)) in LA.calls(Nr, d, (g,) * j) for j in range(1, 41))
    ok = ok and s_off and not s_on and loops
    found.append(f'without (S) the check {"accepts" if s_off else "refuses"} rules in which '
                 f'w(Dv2 | Gv2^j) {"calls" if loops else "does not always call"} w(Dv2 | Gv2^(j+1)) '
                 f'for j = 1..40; (S) {"refuses" if not s_on else "accepts"} them')
    report('mutants', ok, '; '.join(found))


def show(op):
    F = T.parse(op)
    proc = WP.derive(F)
    if not LA.one_word(proc):
        print(f'{op}: not every letter takes one word with head X')
        return
    Nd = normal_of(proc)
    print(op)
    print('  rules', proc.tpl)
    for x, m in sorted(Nd.kinds):
        rows = []
        for lead, body, on in Nd.rule(x, m):
            ps = [m] if on else sorted(Nd.pend)
            forms = sorted({(p, k, (lambda c, L: (c, tuple(L)))(*Nd.abody(body, p, k)))
                            for p in ps for k in LEVELS}, key=lambda t: (t[0], t[1]))
            rows.append(('rest' if on else 'taken', [(f'p={p}' if not on else '', f'level {"1" if k == 1 else ">=2"}',
                                                     c + lead, ' '.join(name(y, mm) + ('(stop)' if s else f'{st:+d}')
                                                                        for y, mm, st, s in L))
                                                    for p, k, (c, L) in forms]))
        print(f'  {name(x, m):6s} {"restart " if Nd.restart(x, m) else "extender"}', rows)
    print('  pending K counts on entries', sorted(Nd.pend), 'on chains', sorted(Nd.cpend))
    ok, info = Nd.lemma_z()
    print('  Lemma Z:', f'accepts, {info} size-change graphs in the closure' if ok else f'refuses: {info}')
    if ok or 'size-change' in str(info):
        for src, dst, G in sorted(set(Nd.edges(sorted(Nd.kinds))), key=str):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G))
            print(f'    {LA.state_name(src)} -> {LA.state_name(dst)}: {arcs or "no arc"}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--normal', type=int, default=4, help='F: length of the words for Lemma N')
    ap.add_argument('--levels', type=int, default=3, help='L')
    ap.add_argument('--length', type=int, default=3, help='M')
    ap.add_argument('--reach', type=int, default=6, help='R')
    ap.add_argument('--words', type=int, default=3000, help='W')
    ap.add_argument('--sample', type=int, default=3000, help='S')
    ap.add_argument('--process', metavar='OPERATOR')
    cfg = ap.parse_args()
    if cfg.process:
        show(cfg.process)
        return 0
    t0 = time.time()
    rows = processes()
    check_scope(rows)
    check_normal(rows, cfg.normal)
    check_check(rows, cfg.levels, cfg.length)
    check_children_weight(rows, cfg.levels, cfg.length)
    check_reached(rows, cfg.reach, cfg.words)
    check_cycles(rows)
    check_obstacle(rows, cfg.reach, cfg.words)
    check_sample(rows, cfg.sample)
    check_mutants(rows, cfg.normal)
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
