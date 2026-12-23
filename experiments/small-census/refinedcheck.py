#!/usr/bin/env python3
"""Refined check: Lemma Z on the pairs of letters, with fronts of depth d (#187).

Lemma Z on the front closure (frontcounts.py, severalwords.py, wholestack.py)
reads 414 of the 438 head-X word processes of the derived corpus. It accepts
389, and refuses the 17 unbounded ones and 8 closed ones. Issue #187 asks for
a refinement, with a proof like that of Lemma Z, that accepts the 8 and still
refuses the 17. notes/refined-check.md gives one, in two parts.

- Lemma D: close the pairs (y, f) of a letter y at level >= 1 and what
  follows it (a letter, a stop or the end of the word), from the normal words
  of the roots under the rules, together with the pairs (count, first) of the
  entries that a letter can take. Every normal word in every tree has its
  pairs in the closure A.
- Lemma V: a state is a letter with the first d letters of the front of its
  rest, as A allows them. Calls from the blocks of the first d letters of the
  front get size-change graphs. (NT') asks that no call from the block of a
  later letter, by a letter that can weigh, reach the top level. Under (S),
  (NT') and the size-change test on these states (SC'), the recursion of the
  weight ends on every word whose pairs lie in A.

With d = 2 the check accepts all 397 closed processes that it reads and
refuses the 17 unbounded ones. Through size 14 this is a second route only.
The script imports wholestack.py, and through it the scripts it loads, all
unchanged.

The checks:
  scope     the 414 processes read: 169 one-word, 221 reduced by
            severalwords.py and the 24 P1 of wholestack.py, besides the 24
            that build on two taken words and never on the rest; every step
            is 0 or -1, so builders at levels 1 and 2 stand for all levels;
            the letters of A lie in the front closure, and the counts of E
            among the front counts
  check     Lemma V with d = 2: the verdicts against the labels, the 8 that
            Lemma Z refuses, and the count with NEED
  depths    the verdicts for d = 1, 2, 3, with A and with every pair
  pairs     Lemma D on every normal word with levels <= L and length <= M
            whose pairs lie in A, in all 414: its children have their pairs
            in A; so do the normal words of the roots
  weight    on the same words of the accepted processes: the recursion of
            the weight ends and the rank falls along every edge
  reached   the trees of the roots for n <= R, at most W words a process:
            every word reached has its pairs in A, and in the accepted
            processes the rank falls along every edge; it names the accepted
            processes whose trees it does not explore whole
  sample    S random words with pairs in A, levels <= 12 and length <= 12,
            in the 8: the rank falls along every edge
  cycles    in the 8, on the normal words over the front closure with
            levels <= 3 and length <= 3: in the 5 that the check refuses
            with every pair, the recursion of the weight meets a call that it
            is already making, on a word with a pair outside A; in the other
            3 it ends on every such word
  mutants   A from the roots alone, every arc strict, and chains without
            their counts each accept an unbounded process; the first, and E
            without the entries of first rule words, fail Lemma D on words
            with levels <= 2 and length <= 4; with every pair, or with d = 1,
            the check refuses some of the 8

Usage:
  python3 refinedcheck.py      the checks; d = 2, L = 3, M = 4, R = 6,
                               W = 20000, S = 2000
  python3 refinedcheck.py --process 'λx y z u.y y (x (x u))'
                               the letters of one operator as the check reads
                               them, the closure A, E and the verdicts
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
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


sys.path.insert(0, str(HERE))
WS = _load('wholestack', HERE / 'wholestack.py')
SW, FC, NF, LA = WS.SW, WS.FC, WS.NF, WS.LA
K, Loop, name, words, top = NF.K, NF.Loop, NF.name, NF.words, NF.top
LEVELS, CAP, alphabet = NF.LEVELS, NF.CAP, NF.alphabet
STOP, END = 'stop', 'end'
DEPTH = 2


def status(lab):
    return lab if lab in ('unbounded', 'other') else 'closed'


def sym(z):
    """What a letter (x, m, level) is as the follower of a letter."""
    return STOP if z[2] == 0 else (z[0], z[1])


def symname(f):
    return f if f in (STOP, END) else name(*f)


SUB = str.maketrans('0123456789', '₀₁₂₃₄₅₆₇₈₉')


def wname(V):
    """A normal word, each letter with its level as a subscript."""
    return ' '.join(name(x, m) + str(k).translate(SUB) for x, m, k in V) or 'ε'


# ----------------------------------------------------------- Lemma D: pairs

def pairs_of(V, tail=END):
    """The pairs (y, f) of the letters y of V at level >= 1."""
    out = set()
    for i, z in enumerate(V):
        if z[2]:
            out.add(((z[0], z[1]), sym(V[i + 1]) if i + 1 < len(V) else tail))
    return out


def in_pairs(A, V):
    return pairs_of(V) <= A


def counts(q, p, kept):
    """The counts of an entry built with q K's in front, on an entry with p:
    a count CAP stands for every count from CAP on. From the saturation of
    normalfold.py, which lies below CAP, the letters kept no longer change.
    If none is kept, q grows with p, so the entry can carry every count from
    q on; otherwise q does not depend on p."""
    q = min(q, CAP)
    return range(q, CAP + 1) if p >= CAP and not kept else (q,)


def pair_closure(Nd, roots, mode='exact'):
    """(A, E). A: the pairs (y, f) of a letter y at level >= 1 and what follows
    it; E: the pairs (count, first) of the entries that a letter takes. Both
    start from the normal words of the roots and (0, end), and are closed
    under the rules. A count CAP stands for every count from CAP on, as in
    the front closure (see counts). The modes 'roots' (no closure) and 'noentry' (E stays {(0, end)}) are
    mutants."""
    A, E = set(), {(0, END)}
    for W in roots:
        A |= pairs_of(Nd.nf(W)[1])
    while mode != 'roots':
        nA, nE = set(A), set(E)
        for y, f in sorted(A, key=repr):
            x, m = y
            for j, (lead, body, on_rest) in enumerate(Nd.rule(x, m)):
                for p, g in ([(m, f)] if on_rest else sorted(E, key=repr)):
                    for k in LEVELS:
                        q, kept = Nd.put(lead, body, k, (p, ()))
                        nA |= pairs_of(kept, g)
                        if j == 0 and f not in (STOP, END) and mode != 'noentry':
                            first = sym(kept[0]) if kept else g
                            nE |= {(c, first) for c in counts(q, p, kept)}
        if nA == A and nE == E:
            break
        A, E = nA, nE
    return A, E


# --------------------------------------------- Lemma V: fronts of depth d

def steps_hold(Nd):
    """(S): no step rises, and steps fall on the taken word."""
    for x, m in sorted(Nd.kinds):
        for lead, body, on_rest in Nd.rule(x, m):
            for y, st, mm in body:
                if st > 0 or (not on_rest and st > -1):
                    return False
    return True


def every_pair(Nd):
    ks = sorted(Nd.kinds)
    return {(y, f) for y in ks for f in ks + [STOP, END]}


class Depth:
    """(S), (NT') and (SC') with states (y, t): a letter y and the first d
    letters t of the front of its rest, as the pairs of A allow them. The
    modes 'strict' and 'zero' are mutants: every arc strict, and the blocks
    of the front built on chains without their counts."""

    def __init__(self, Nd, A, d=DEPTH, mode='exact'):
        self.Nd, self.A, self.d, self.mode = Nd, A, d, mode
        self.after = collections.defaultdict(set)
        for y, f in A:
            self.after[y].add(f)

    def letters_after(self, w):
        return sorted((f for f in self.after[w] if f not in (STOP, END)), key=repr)

    def ends_after(self, w):
        return bool(self.after[w] & {STOP, END})

    def restart(self, z):
        return self.Nd.restart(*z)

    def guarded(self, L1):
        """(NT)(d) on one first rule word: it holds a stop or a restart, and
        every letter up to it has step <= -1."""
        for y, mm, st, stop in L1:
            if st > -1:
                return False
            if stop or self.Nd.restart(y, mm):
                return True
        return False

    def fronts(self, y):
        """Each t that A allows as the first d letters of the front of the
        rest of y."""
        out = []

        def grow(t):
            if self.restart(t[-1]) or len(t) == self.d:
                out.append(t)
                return
            if self.ends_after(t[-1]):
                out.append(t)
            for z in self.letters_after(t[-1]):
                grow(t + (z,))

        if self.ends_after(y):
            out.append(())
        for z in self.letters_after(y):
            grow((z,))
        return out

    def target(self, items, t):
        """The first d letters of the front of a context, each with the
        relation of its level to a parameter: the letters of items, then those
        of t. A context that runs past both has fewer than d letters in all,
        so t has fewer than d: the front of the rest ends after t, and so
        does this front."""
        front = []
        for kd, rel, stop in list(items) + [(z, ('b', r + 1, False), False) for r, z in enumerate(t)]:
            if stop:
                break
            front.append((kd, rel))
            if self.restart(kd) or len(front) == self.d:
                break
        return front

    def edges(self):
        """The size-change graphs of the calls that can keep the top level."""
        Nd, out = self.Nd, []

        def arc(rel, j):
            i = 'a' if rel[0] == 'a' else f'b{rel[1]}'
            return (i, j, True if self.mode == 'strict' else rel[-1])

        def emit(src, zp, rel_a, items, t):
            fr = self.target(items, t)
            G = {arc(rel_a, 'a')} | {arc(rel, f'b{r + 1}') for r, (kd, rel) in enumerate(fr)}
            out.append((src, (zp, tuple(kd for kd, rel in fr)), frozenset(G)))

        for y in sorted(Nd.kinds):
            if not self.after[y]:
                continue
            x, m = y
            rule = Nd.rule(x, m)
            for t in self.fronts(y):
                src = (y, t)
                for lead, body, on_rest in rule:
                    if not on_rest:
                        continue
                    for k in LEVELS:
                        L = Nd.abody(body, m, k)[1]
                        for i, (zx, zm, zst, zstop) in enumerate(L):
                            if zstop or not Nd.weighted((zx, zm)):
                                continue
                            items = [((a, b), ('a', st < 0), stp) for a, b, st, stp in L[i + 1:]]
                            emit(src, (zx, zm), ('a', zst < 0), items, t)
                if not Nd.restart(x, m):
                    continue
                lead1, body1, _ = rule[0]
                for ky in LEVELS:
                    q, kept = Nd.put(lead1, body1, ky, (m, ()))
                    L1 = Nd.abody(body1, m, ky)[1]
                    l1 = [((a, b), ('a', st < 0), stp) for a, b, st, stp in L1]
                    for p0 in counts(q, m, kept):
                        self._blocks(src, t, 1, p0, [], l1, self.guarded(L1), emit)
        return out

    def _blocks(self, src, t, r, p, fs, l1, g1, emit):
        """Calls from the blocks of the r-th letter of t, built on the chain
        with p pending K's; fs holds the letters of F_(r-1) ... F_1."""
        Nd = self.Nd
        if r > len(t):
            return
        z = t[r - 1]
        pp = 0 if self.mode == 'zero' else p
        for lead, body, on in Nd.rule(*z):
            if on:
                continue
            for k in LEVELS:
                B = Nd.abody(body, pp, k)[1]
                for i, (zx, zm, zst, zstop) in enumerate(B):
                    if zstop or not Nd.weighted((zx, zm)) or Nd.ends(B[i + 1:]):
                        continue
                    if g1 or any(stp or Nd.restart(*kd) for kd, rel, stp in fs):
                        continue
                    items = [((a, b), ('b', r, True), stp) for a, b, st, stp in B[i + 1:]] + fs + l1
                    emit(src, (zx, zm), ('b', r, True), items, t)
        if Nd.restart(*z):
            return
        lead, body, _ = Nd.rule(*z)[0]
        for k in LEVELS:
            F = Nd.abody(body, pp, k)[1]
            q, kept = Nd.put(lead, body, k, (pp, ()))
            fr = [((a, b), ('b', r, True), stp) for a, b, st, stp in F]
            for c in counts(q, pp, kept):
                self._blocks(src, t, r + 1, c, fr + fs, l1, g1, emit)

    def danger(self):
        """(NT'): None if no chain reaches past d letters of a front through
        first rule words that hold no stop or restart, to a letter with a
        block in which a letter that can weigh has no stop or restart after
        it; otherwise such a chain."""
        Nd, d = self.Nd, self.d
        seen = set()
        for y in sorted(Nd.kinds):
            if not Nd.restart(*y):
                continue
            lead, body, _ = Nd.rule(*y)[0]
            for k in LEVELS:
                if not self.guarded(Nd.abody(body, y[1], k)[1]):
                    q, kept = Nd.put(lead, body, k, (y[1], ()))
                    seen |= {(0, c, y) for c in counts(q, y[1], kept)}
        frontier = set(seen)
        while frontier:
            new = set()
            for dep, p, w in frontier:
                for z in self.letters_after(w):
                    if Nd.restart(*z):
                        continue
                    lead, body, _ = Nd.rule(*z)[0]
                    for k in LEVELS:
                        if Nd.ends(Nd.abody(body, p, k)[1]):
                            continue
                        q, kept = Nd.put(lead, body, k, (p, ()))
                        for c in counts(q, p, kept):
                            s = (min(dep + 1, d), c, z)
                            if s not in seen:
                                seen.add(s)
                                new.add(s)
            frontier = new
        for dep, p, w in sorted(seen, key=repr):
            if dep < d:
                continue
            for z in self.letters_after(w):
                for j, (lead, body, on) in enumerate(Nd.rule(*z)):
                    if on:
                        continue
                    for k in LEVELS:
                        L = Nd.abody(body, p, k)[1]
                        for i, (y, mm, st, stop) in enumerate(L):
                            if not stop and Nd.weighted((y, mm)) and not Nd.ends(L[i + 1:]):
                                return (f'{name(y, mm)} in rule word {j + 1} of {name(*z)}, after {name(*w)} '
                                        f'on a chain with {p} pending')
        return None

    def check(self):
        """(True, number of graphs in the closure) or (False, reason)."""
        if not steps_hold(self.Nd):
            return False, '(S) fails'
        why = self.danger()
        if why:
            return False, f"(NT') fails: {why}"
        return sct(self.edges())


def state_name(s):
    y, t = s
    return '(' + name(*y) + '; ' + (' '.join(name(*z) for z in t) or '-') + ')'


def sct(edges, cap=200000):
    """The size-change test of lookahead.py, on the states of depth d."""
    closure = set(edges)
    by_src = collections.defaultdict(set)
    for e in closure:
        by_src[e[0]].add(e)
    frontier = list(closure)
    while frontier:
        new = []
        for s1, d1, G1 in frontier:
            for _, d2, G2 in list(by_src[d1]):
                e = (s1, d2, LA.compose(G1, G2))
                if e not in closure:
                    closure.add(e)
                    by_src[s1].add(e)
                    new.append(e)
        frontier = new
        if len(closure) > cap:
            return False, f'more than {cap:,} size-change graphs'
    for s, d, G in sorted(closure, key=repr):
        if s == d and LA.compose(G, G) == G and not any(i == j and st for i, j, st in G):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G)) or 'no arc'
            return False, f'size-change test fails: a loop at {state_name(s)} with {arcs}'
    return True, len(closure)


# ------------------------------------------------------------- the corpus

class Row:
    """One process that the check reads: its normal reading Nd (a front
    closure), its roots, the closure A, E and the verdicts."""

    def __init__(self, src, op, F, lab, Nd, roots, rootsof):
        self.src, self.op, self.F, self.lab, self.Nd = src, op, F, lab, Nd
        self.roots, self.rootsof = list(roots), rootsof
        self.A, self.E = pair_closure(Nd, self.roots)
        self.z = Nd.lemma_z()
        self.capped = max(p for p, g in self.E) >= CAP
        self.v = Depth(Nd, self.A).check()
        self.need = bool(LA.NEED.certificate(F))

    @property
    def status(self):
        return status(self.lab)


def rows():
    """The 414 processes read, and the number of those not read."""
    out, unread = [], 0
    for op, F, proc, V, lab, Nd, Fr in FC.processes():
        out.append(Row('one-word', op, F, lab, Fr, NF.root_words(proc), lambda n, p=proc: list(p.roots(n))))
    for op, F, proc, V0, lab, (ins, how, why), Rd in SW.processes():
        if Rd is not None:
            phi = (lambda Ws, i=ins, a=Rd.always: [SW.phi(W, i, a) for W in Ws])
            out.append(Row('reduced', op, F, lab, Rd, phi(NF.root_words(proc)),
                           lambda n, p=proc, f=phi: f(p.roots(n))))
    for op, F, proc, lab, why, row in WS.processes():
        if row is None:
            unread += 1
        else:
            out.append(Row('whole-stack', op, F, lab, row.fr, row.roots, lambda n, p=proc: list(p.roots(n))))
    return out, unread


def gained(rs):
    return [r for r in rs if r.v[0] and not r.z[0]]


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:9s} {detail}', flush=True)


def check_scope(rs, unread):
    by = collections.Counter(r.src for r in rs)
    steps = {st for r in rs for x in r.Nd.tpl for lead, body, on in r.Nd.rule(x, 0) for y, st, mm in body}
    in_kinds = all({y for y, f in r.A} <= set(r.Nd.kinds) for r in rs)
    in_front = all(all(r.Nd.has_count(p) for p, g in r.E) for r in rs)
    capped = [r for r in rs if r.capped]
    ok = (by == {'one-word': 169, 'reduced': 221, 'whole-stack': 24} and unread == 24
          and steps <= {0, -1} and in_kinds and in_front and all(r.Nd.every for r in capped))
    report('scope', ok, f'{len(rs)} processes read ({by["one-word"]} one-word, {by["reduced"]} reduced, '
           f'{by["whole-stack"]} P1 of whole-stack), {unread} not read; every step is 0 or -1 '
           f'({sorted(steps)}); the letters of A lie in the front closure and the counts of E among the '
           f'front counts; in {len(capped)} processes a count of E reaches {CAP}, and the front closure '
           f'takes every count there too; A has at most {max(len(r.A) for r in rs)} pairs')


def check_check(rs):
    closed = [r for r in rs if r.status != 'unbounded']
    unb = [r for r in rs if r.status == 'unbounded']
    acc = [r for r in rs if r.v[0]]
    lost = [r.op for r in rs if r.z[0] and not r.v[0]]
    new = gained(rs)
    ok = all(r.v[0] for r in closed) and not any(r.v[0] for r in unb) and not lost and len(new) == 8
    graphs = [r.v[1] for r in acc]
    report('check', ok, f'Lemma V with d = {DEPTH} accepts {len(acc)} of {len(rs)}: every closed process read '
           f'({len(closed)}), {sum(r.need for r in acc)} of them with NEED; it refuses the {len(unb)} unbounded '
           f'ones; of the {sum(r.z[0] for r in rs)} that Lemma Z accepts it loses {len(lost)}, and it gains '
           f'{len(new)}; a closure has at most {max(graphs)} size-change graphs, and {graphs.count(0)} have none')
    for r in new:
        print(f'          gains {r.op} ({r.src}, {r.lab}, NEED {"yes" if r.need else "no"}): Lemma Z: {r.z[1]}')


def check_depths(rs):
    table, bad = [], []
    for label, pairs in (('A', True), ('every pair', False)):
        for d in (1, 2, 3):
            n_closed = n_unb = 0
            for r in rs:
                v = Depth(r.Nd, r.A if pairs else every_pair(r.Nd), d).check()[0]
                if v and r.status == 'unbounded':
                    n_unb += 1
                    bad.append((label, d, r.op))
                n_closed += v and r.status != 'unbounded'
            table.append(f'{label}, d = {d}: {n_closed} closed and {n_unb} unbounded')
    report('depths', not bad, '; '.join(table) + (f'; accepts unbounded: {bad[:3]}' if bad else ''))


def short_pass(rs, L, M):
    """Lemma D and the weight on every normal word with levels <= L, length
    <= M and pairs in A."""
    nw = ne = nr = 0
    bad_d, bad_w = [], []
    for r in rs:
        Nd = r.Nd
        bad_d += [(r.op, W) for W in r.roots if not in_pairs(r.A, Nd.nf(W)[1])][:1]
        for V in words(alphabet(Nd, L), M):
            if not in_pairs(r.A, V):
                continue
            nw += 1
            kids = Nd.children(V)
            ne += len(kids)
            bad_d += [(r.op, V, C) for C in kids if not in_pairs(r.A, C)][:1]
            if r.v[0]:
                try:
                    rk = Nd.rank(V)
                    for C in kids:
                        nr += 1
                        if Nd.rank(C) >= rk:
                            bad_w.append((r.op, V, C))
                except Loop as e:
                    bad_w.append((r.op, V, f'loop {e}'))
    return nw, ne, nr, bad_d, bad_w


def check_short(rs, L, M):
    nw, ne, nr, bad_d, bad_w = short_pass(rs, L, M)
    n_acc = sum(r.v[0] for r in rs)
    report('pairs', not bad_d, f'{nw:,} normal words with levels <= {L}, length <= {M} and pairs in A, in all '
           f'{len(rs)}: all {ne:,} children have their pairs in A, as do the normal words of the roots'
           + (f'; fails: {bad_d[:3]}' if bad_d else ''))
    report('weight', not bad_w, f'on those words of the {n_acc} accepted processes the recursion ends and the '
           f'rank falls along all {nr:,} edges' + (f'; fails: {bad_w[:3]}' if bad_w else ''))


def check_reached(rs, R, W):
    nw = whole = 0
    bad, capped = [], []
    acc = [r for r in rs if r.v[0]]
    for r in rs:
        Nd = r.Nd
        seen, todo = set(), [Nd.nf(X)[1] for n in range(1, R + 1) for X in r.rootsof(n)]
        while todo and len(seen) < W:
            V = todo.pop()
            if V in seen:
                continue
            seen.add(V)
            if not in_pairs(r.A, V):
                bad.append((r.op, V, 'pairs'))
                break
            kids = Nd.children(V)
            if r.v[0]:
                try:
                    rk = Nd.rank(V)
                    bad += [(r.op, V, C) for C in kids if Nd.rank(C) >= rk][:1]
                except Loop as e:
                    bad.append((r.op, V, f'loop {e}'))
            todo.extend(C for C in kids if C not in seen)
        nw += len(seen)
        if r.v[0]:
            whole += not todo
            capped += [r.op] if todo else []
    report('reached', not bad, f'{nw:,} normal words reached from the roots for n <= {R} in all {len(rs)}, at most '
           f'{W:,} each, have their pairs in A; in the {len(acc)} accepted processes the rank falls along every edge '
           f'reached, and {whole} of them are explored whole'
           + (f'; in {len(capped)} the exploration stops at {W:,} words: {", ".join(capped)}' if capped else '')
           + (f'; fails: {bad[:3]}' if bad else ''))


def random_word(r, rng, levels, length):
    """A random normal word with its pairs in A, or None."""
    after = collections.defaultdict(list)
    for y, f in sorted(r.A, key=repr):
        after[y].append(f)
    starts = sorted({y for y, f in r.A}, key=repr)
    xs = sorted(r.Nd.tpl)
    V, cur = [], rng.choice(starts)
    while len(V) < length:
        V.append((cur[0], cur[1], rng.randint(1, levels)))
        f = rng.choice(after[cur])
        while f == STOP:
            V.append((rng.choice(xs), 0, 0))
            if len(V) >= length or rng.random() < 0.3:
                return tuple(V)
            f = rng.choice(starts + [END])
        if f == END:
            return tuple(V)
        cur = f
    return None


def check_sample(rs, S, seed=187):
    rng = random.Random(seed)
    new = gained(rs)
    nw = ne = 0
    bad = []
    for r in new:
        got = 0
        while got < S:
            V = random_word(r, rng, 12, 12)
            if V is None or not in_pairs(r.A, V):
                continue
            got += 1
            nw += 1
            try:
                rk = r.Nd.rank(V)
                for C in r.Nd.children(V):
                    ne += 1
                    if r.Nd.rank(C) >= rk:
                        bad.append((r.op, V, C))
            except Loop as e:
                bad.append((r.op, V, f'loop {e}'))
    report('sample', not bad, f'{nw:,} random words with pairs in A, levels <= 12 and length <= 12, seed {seed}, '
           f'in the {len(new)} gained: the rank falls along all {ne:,} edges' + (f'; fails: {bad[:3]}' if bad else ''))


def check_cycles(rs, L=3, M=3):
    lines, bad = [], []
    new = gained(rs)
    for r in new:
        need = not Depth(r.Nd, every_pair(r.Nd)).check()[0]
        hit = None
        for V in words(alphabet(r.Nd, L), M):
            try:
                r.Nd.rank(V)
            except Loop as e:
                if isinstance(e.args[0], tuple):
                    hit = (V, e.args[0])
                    break
                raise
        if need != (hit is not None) or (hit is not None and in_pairs(r.A, hit[0])):
            bad.append(r.op)
        if hit is not None:
            V, (y, c) = hit
            lines.append(f'{r.op}: on {wname(V)}, w({wname((y,))} | {wname(c)}) calls itself')
    report('cycles', not bad, f'in {len(lines)} of the {len(new)} gained, those that the check refuses with every '
           f'pair, the recursion of the weight meets a call that it is already making, on a normal word over the '
           f'front closure with a pair outside A; in the other {len(new) - len(lines)} it ends on every normal word '
           f'over the front closure with levels <= {L} and length <= {M}' + (f'; fails: {bad}' if bad else ''))
    for line in lines:
        print(f'          {line}')


def check_mutants(rs, L, M):
    unb = [r for r in rs if r.status == 'unbounded']
    new = gained(rs)
    found = []

    def accepts_unbounded(make):
        return [r.op for r in unb if make(r).check()[0]]

    def step_fails(As):
        for r in rs:
            for V in words(alphabet(r.Nd, L), M):
                if in_pairs(As[r.op], V) and any(not in_pairs(As[r.op], C) for C in r.Nd.children(V)):
                    return f'{wname(V)} in {r.op}'
        return None

    roots_only = {r.op: pair_closure(r.Nd, r.roots, 'roots')[0] for r in rs}
    a = accepts_unbounded(lambda r: Depth(r.Nd, roots_only[r.op]))
    f = step_fails(roots_only)
    found.append(('A from the roots alone', bool(a) and f is not None,
                  f'accepts {len(a)} unbounded, and Lemma D fails on {f}'))
    f = step_fails({r.op: pair_closure(r.Nd, r.roots, 'noentry')[0] for r in rs})
    found.append(('E without the entries of first rule words', f is not None, f'Lemma D fails on {f}'))
    a = accepts_unbounded(lambda r: Depth(r.Nd, r.A, mode='strict'))
    found.append(('every arc strict', bool(a), f'accepts {len(a)} unbounded'))
    a = accepts_unbounded(lambda r: Depth(r.Nd, r.A, mode='zero'))
    found.append(('chains without counts', bool(a), f'accepts {len(a)} unbounded, first {a[0] if a else None}'))
    w = [r.op for r in new if not Depth(r.Nd, every_pair(r.Nd)).check()[0]]
    found.append(('every pair', bool(w), f'refuses {len(w)} of the {len(new)}'))
    w = [r.op for r in new if not Depth(r.Nd, r.A, 1).check()[0]]
    found.append(('d = 1', bool(w), f'refuses {len(w)} of the {len(new)}: {", ".join(w)}'))
    ok = all(f[1] for f in found)
    report('mutants', ok, '; '.join(f'{f[0]}: {f[2]}' for f in found))


# ------------------------------------------------------------ one process

def show(op):
    rs, unread = rows()
    hit = [r for r in rs if r.op == op]
    if not hit:
        print('not read by the check: not a head-X word process of the corpus, or one of the 24 of Theorem M (i)')
        return
    for r in hit:
        Nd = r.Nd
        print(f'{r.op}: {r.src}, label {r.lab}, NEED {"yes" if r.need else "no"}')
        for kd in sorted(Nd.kinds):
            kind = 'restarts' if Nd.restart(*kd) else 'extends'
            weighs = ', can weigh' if Nd.weighted(kd) else ''
            words_ = []
            for lead, body, on in Nd.rule(*kd):
                letters = ' '.join(['K'] * lead + [f'{y}{st:+d}' + (f'/{mm}' if mm else '') for y, st, mm in body])
                words_.append(f'({letters or "-"}) on {"the rest" if on else "the taken word"}')
            print(f'   {name(*kd)} {kind}{weighs}: ' + '; '.join(words_))
        print('   A: ' + ', '.join(f'{name(*y)} {symname(f)}' for y, f in sorted(r.A, key=repr)))
        print('   E: ' + ', '.join(f'({p}, {symname(g)})' for p, g in sorted(r.E, key=repr)))
        print(f'   Lemma Z: {r.z}')
        for d in (1, 2, 3):
            print(f'   Lemma V, d = {d}: with A {Depth(Nd, r.A, d).check()}; '
                  f'with every pair {Depth(Nd, every_pair(Nd), d).check()}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--levels', type=int, default=3, help='L')
    ap.add_argument('--length', type=int, default=4, help='M')
    ap.add_argument('--reach', type=int, default=6, help='R')
    ap.add_argument('--words', type=int, default=20000, help='W')
    ap.add_argument('--sample', type=int, default=2000, help='S')
    ap.add_argument('--process', metavar='OPERATOR')
    cfg = ap.parse_args()
    if cfg.process:
        show(cfg.process)
        return 0
    t0 = time.time()
    rs, unread = rows()
    check_scope(rs, unread)
    check_check(rs)
    check_depths(rs)
    check_short(rs, cfg.levels, cfg.length)
    check_reached(rs, cfg.reach, cfg.words)
    check_sample(rs, cfg.sample)
    check_cycles(rs)
    check_mutants(rs, 2, 4)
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
