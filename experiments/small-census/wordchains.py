#!/usr/bin/env python3
"""WORDCHAINS, closure at every level for passing word processes (#177).

wordlevels.py (#173) proves closure at every level for local word processes,
where no rule puts letters in front of an argument (Lemma L of
notes/repeated-kinds.md). This script imports wordlevels.py, and through it
wordproc.py, unchanged, and extends its context check to two kinds of passing
processes (notes/passing-processes.md).

  heads move  Every head moves into an argument (Lemma L'). The first letter
              other than K takes fresh arguments, and nothing after it is
              read. So a word that its rule builds on an argument is a fixed
              word Q: the letters of the rule at the level k of the letter
              plus their steps. The check adds, for each kind that can come
              first and each k from max(1, its lowest level) to A: each such
              Q has the invariants and has no letter at level k or above.

  chains      Heads X; every letter, K included, takes one argument; after a
              kind that pushes t words, fewer than t K's follow it; and each
              word that a rule builds on an argument is K's, one letter at
              step -1, and K's (Lemma C). Then every child of a word W is the
              rest after a stop, a word P W[j+1:] that a rule builds on the
              rest (Lemma L), or a chain

                  L(c_e) L(c_e-1) ... L(c_b+1) B

              where c_b+1 ... c_e are consecutive letters of W other than K,
              L(c) is the word that the rule of c builds on its argument, and
              B is P W[b+1:] for a rule word P of c_b, or the empty word when
              c_b+1 is the first letter of W. The letter of L(c_j) lies one
              level below c_j. The reading of the chain from the variable end
              is that of W up to c_b+1, then P, then the run c_b+1 ... c_e of
              W read the other way, one level lower.

              The check walks each chain from its front c_e towards c_b, the
              way W is read. It carries a lower bound on the level of the
              current letter, the state of the reading of W, and what the run
              asks of the last peak of the reading of the chain when the
              reading enters it: a level for each direction of entry (Lemma
              R). It keeps each level as a bound above it relative to the
              current letter and one relative to the last peak of W: along a
              run that climbs in W the first stays fixed, and along a run that
              falls the second does. At c_b it checks the junctions, the
              order, and the peaks through P.

Every bound of the walk is sound: a gap of W is exact or a lower bound, and a
level that the run asks is replaced only by a higher one. A step that cannot
be certified fails. So if the check passes, every child of every word with
the invariants has them and lies below its parent, at every level.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  lemma-c   the children of every word with the invariants at levels <= 4,
            and of every word reached for n <= 7, are those of Lemma C, in
            order, for the four processes of the chain check, and those of
            Lemma L' for the 14 whose heads move
  exact     at every chain child of every word with the invariants at levels
            <= 4, read off n <= 6, 4 and 3 (where children fail), for the
            four: the walk along that chain with exact levels and gaps and no
            bounds passes exactly when the child has the invariants and lies
            below its parent; with the bounds of the check it never passes a
            child that fails; when the check passes, every state of that walk
            is one that the check reaches
  chains    A, B and the two other processes of the corpus with one argument
            per letter and argument words of one letter pass; the seven whose
            argument words are only K's are refused; mutations of the rules
            of A and B that fail the closure at levels <= 3 fail the check,
            those that pass it are closed at levels <= 4 with every word
            reached for n <= 7 in the invariants, and for each that the check
            does not refuse the walks agree with every chain child at levels
            <= 3 as in exact
  moves     the 14 passing processes of the corpus whose heads move pass with
            the signs of the steps; mutations of their rules that fail the
            closure at levels <= 4 fail the check, and those that pass it are
            closed at levels <= 5 with every word reached for n <= 7 in the
            invariants

Usage:
  python3 wordchains.py                  the checks
  python3 wordchains.py --operator 'λx y z.y (λu.y) (x (x z))' [--mode peaks]
  python3 wordchains.py --from FILE... [--reach R]
The run over files reads the lines that wordlevels.py --from writes and takes
the passing processes. For each it writes the size, the operator, the class
and NEED, then the check with exact level steps and with their signs, on the
invariants read off the words reached for n <= R (R = 5 by default, as in
those runs).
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


WL = _load('wordlevels', HERE / 'wordlevels.py')
WP, NB, T = WL.WP, WL.NB, WL.T
INF = WP.INF
NOBOUND = (None, None)
HUGE = 10 ** 9


# ------------------------------------------------------------ the rules

def chain_words(proc):
    """{kind: {place: (a, x, b)}} when each word that a rule builds on an
    argument is a K's, one letter x at step -1, and b K's; else None."""
    out = {}
    for kd, (s, hd, temps) in proc.tpl.items():
        out[kd] = {}
        for i, (letters, base) in enumerate(temps):
            if base == 'X':
                continue
            idx = [j for j, (x, _) in enumerate(letters) if x != 'K']
            if len(idx) != 1 or letters[idx[0]][1] != -1:
                return None
            j = idx[0]
            out[kd][i] = (j, letters[j][0], len(letters) - j - 1)
    return out


def few_ks(proc, inv):
    """None if fewer than t K's follow each kind that pushes t words; else a
    run of the invariants that breaks this."""
    for a, b, d, n in sorted(inv.pairs, key=str):
        if n >= len(proc.tpl[a][2]):
            return f'{n} K between {a} and {b}, and {a} pushes {len(proc.tpl[a][2])} words'
    for a, n, b in sorted(inv.kruns, key=str):
        if a != '^' and b == '$' and n >= len(proc.tpl[a][2]):
            return f'{n} K after a last {a}, which pushes {len(proc.tpl[a][2])} words'
    return None


# ------------------------------------------------- the reading of W

# A gap of W, the last peak of its reading less the level of the current
# letter, is INF before the first peak, (g, True) when exact and (g, False)
# when it is at least g.

def cap(g, G):
    if g == INF:
        return g
    return (G, False) if g[0] > G else g


def gap_of(st, B):
    """The gap of a state of wordlevels, where B + 1 stands for every gap
    above B."""
    return INF if st[1] == INF else (st[1], st[1] <= B)


def w_read(dirw, g, r, G):
    """The reading of W steps by r from the current letter: (direction, gap,
    turned), where turned says that the current letter became the last peak;
    None when no word with the invariants reads so: a step 0, or a rise to
    or above the last peak."""
    if r == 0:
        return None
    if r > 0:
        if g == INF:
            return 'up', INF, False
        v, exact = g
        if exact:
            return None if v - r <= 0 else ('up', cap((v - r, True), G), False)
        return 'up', (max(v - r, 1), False), False
    if dirw in (None, 'up'):
        return 'down', cap((-r, True), G), True
    v, exact = g
    return 'down', cap((v - r, exact), G), False


# ------------------------------------- the levels that a run asks

# What a run asks of the last peak p of the reading of the chain when it
# enters a letter is p >= Λ, for one Λ if it enters going up (or first) and
# one if it enters going down; Λ = INF when no p will do. A level is kept as
# (lam, y): Λ <= k + lam, where k is the level of the current letter of W, and
# Λ <= P + y, where P is the last peak of the reading of W; None is no bound.
# (None, None) asks the impossible.

def norm(th, g, LM, YM):
    lam, y = th
    if g == INF:
        y = None
    else:
        v, exact = g
        if lam is not None:
            # Λ - P = (Λ - k) - (P - k) <= lam - v, as P - k >= v
            y = lam - v if y is None else min(y, lam - v)
        if y is not None and exact:
            lam = y + v if lam is None else min(lam, y + v)
    if lam is not None:
        lam = None if lam > LM else max(lam, -LM)
    if y is not None:
        y = None if y > YM else max(y, -YM)
    return lam, y


def shift(th, d, turned, g):
    """The level, seen from the next letter of W, d below the current one;
    turned: the reading of W turns at the current letter, which becomes its
    last peak; g: the gap at the current letter."""
    lam, y = th
    lam2 = None if lam is None else lam + d
    if not turned:
        return lam2, y
    cands = [c for c in (lam, None if (y is None or g == INF or not g[1]) else y + g[0])
             if c is not None]
    return lam2, (min(cands) if cands else None)


def pre(U, D, d, g):
    """Lemma R: the levels at the letter v of the run that the reading of the
    chain reads just before the letter whose levels are U and D, d below it;
    U and D already seen from v; g: the gap of W at v."""
    if d == 0:
        return NOBOUND, NOBOUND
    if d > 0:
        return U, U
    # The reading steps down from v. Entering v going up, it turns at v,
    # which needs p > v, and then has the last peak v, which must meet D.
    # Entering going down, it keeps p, which must meet D and exceeds v.
    lamD, yD = D
    ok = lamD is not None and lamD <= -1
    if not ok and yD is not None and g != INF and g[1] and g[0] <= -1 - yD:
        ok = True
    U2 = (0, None if g == INF else -g[0]) if ok else NOBOUND
    D2 = (None if lamD is None else max(lamD, 0),
          None if (yD is None or g == INF) else max(yD, -g[0]))
    return U2, D2


def meets(peak, th, g):
    """Whether the last peak surely meets the level th. peak is ('k', p), p
    above the current letter, or ('P',), the last peak of W, at the gap g."""
    lam, y = th
    if peak[0] == 'k':
        p = peak[1]
        if lam is not None and p >= lam:
            return True
        return y is not None and g != INF and g[1] and p >= g[0] + y
    if y is not None and y <= 0:
        return True
    return lam is not None and (g == INF or g[0] >= lam)


def c_read(state, v, v2, g):
    """The reading of the chain steps from v to v2, levels relative to the
    letter c_b; its last peak is ('L', p), relative to c_b, or ('W',), the
    last peak of W at c_b, at the gap g above it. None when it fails or
    cannot be certified."""
    dirc, peak = state
    if v2 == v:
        return None
    if v2 > v:
        return 'up', peak
    if dirc in (None, 'up'):
        if peak[0] == 'L':
            if not peak[1] > v:
                return None
        elif g != INF and not g[0] > v:
            return None
        return 'down', ('L', v)
    return 'down', peak


# ------------------------------------------------------------ the check

class Passing(WL.Contexts):
    """The context check of Lemma L for passing processes whose heads move
    (Lemma L') or whose children are chains (Lemma C). With exact=True it
    keeps every gap and level exact, for the walk along one chain."""

    def __init__(self, proc, inv, exact=False):
        super().__init__(proc, inv)
        self.chain = chain_words(proc)
        self.exact = exact
        self.G = HUGE if exact else 2 * self.B + 2
        self.LM = self.YM = HUGE if exact else self.G + 4
        self.into = {}
        for a, b, d, n in sorted(inv.pairs, key=str):
            self.into.setdefault(b, []).append((a, d, n))
        self.seen = set()

    def refusal(self):
        if self.head == 'mixed':
            return 'some heads move into an argument and some do not'
        if self.inv.mode not in ('peaks', 'sign'):
            return f'{self.inv.mode} mode'
        if self.inv.problem():
            return self.inv.problem()
        if any(st is not None and st not in (0, -1) for kd, (s, hd, temps) in self.proc.tpl.items()
               for letters, base in temps for _, st in letters):
            return 'a rule builds a letter with a step other than 0 or -1'
        if not self.proc.rank:
            return 'the kinds cannot be ordered'
        if self.kind == 'local' or self.head == 'moves':
            return None
        if any(s != 1 for s, hd, temps in self.proc.tpl.values()):
            return 'heads X and a letter that takes more than one argument'
        why = few_ks(self.proc, self.inv)
        if why:
            return why
        if self.chain is None:
            return 'heads X and a word built on an argument other than K\'s, one letter at step -1, K\'s'
        if self.inv.mode != 'peaks':
            return 'heads X: the chains need exact level steps'
        return None

    def check(self):
        count, fail = super().check()
        if fail or self.kind == 'local':
            return count, fail
        more, fail = self.check_arguments() if self.head == 'moves' else self.check_chains()
        return count + more, fail

    # ---- heads that move: the words built on fresh arguments
    def check_arguments(self):
        inv, count = self.inv, 0
        for kd in sorted(inv.minlev):
            if kd not in inv.first:
                continue
            for k in range(max(1, inv.minlev[kd]), self.A + 1):
                for letters, base in self.proc.tpl[kd][2]:
                    if base == 'X':
                        continue
                    count += 1
                    Q = tuple((x, None if st is None else k + st) for x, st in letters)
                    if not inv.holds(Q):
                        return count, f'{kd}{k}: the word {WP.fmt(Q)} built on an argument lacks the invariants'
                    if WP.top(Q) >= k:
                        return count, f'{kd}{k}: the word {WP.fmt(Q)} built on an argument is not below it'
        return count, None

    # ---- heads X: the chains
    def start(self, kd, k, n, nxt, sj, r):
        """(state, failure) of the walk at the front c_e = kd of the chain
        that starts with the word built on its r-th argument word; the state
        is None when that word is dropped."""
        inv = self.inv
        if self.dropped(r, k, n, nxt):
            return None, None
        a, x, b = self.chain[kd][r]
        g = gap_of(sj, HUGE if self.exact else self.B)
        th = norm((0, None), g, self.LM, self.YM)
        st = (kd, x, b, k, sj[0], g, th, th)
        if x not in inv.minlev or k - 1 < inv.minlev[x]:
            return st, f'{x}{k - 1} is below the lowest level of its kind'
        if x not in inv.first:
            return st, f'first letter {x}'
        if a and ('^', a, x) not in inv.kruns:
            return st, f'{a} K before the first letter {x}'
        return st, None

    def steps(self, st):
        """(label, next state, failure) for each way W can go on to the left
        of the current letter: ('fresh',) when it is the first letter of W,
        ('base', a, d, n) when the letter a before it, d below it with n K's
        between, built the base, ('wrap', a, d, n) when a continues the
        chain."""
        inv = self.inv
        kind, x, b, kl, dirw, g, U, D = st
        if kind in inv.first:
            fail = None
            if x not in inv.last:
                fail = f'last letter {x} of a chain on a fresh variable'
            elif b and (x, b, '$') not in inv.kruns:
                fail = f'{b} K after the last letter {x} of a chain on a fresh variable'
            elif U == NOBOUND:
                fail = 'the peaks of a chain on a fresh variable'
            yield ('fresh',), None, fail
        for a, d, n in self.into.get(kind, []):
            if n and (a, n, kind) not in inv.kruns:
                continue
            w = w_read(dirw, g, -d, self.G)
            if w is None:
                continue
            letters, base = self.proc.tpl[a][2][n]
            if base == 'X':
                yield ('base', a, d, n), None, self.base(st, a, d, n, letters, w)
                continue
            a2, x2, b2 = self.chain[a][n]
            m = b + a2
            label = ('wrap', a, d, n)
            ka = self.lowest(a, kl - d)
            if x2 not in inv.minlev or ka - 1 < inv.minlev[x2]:
                yield label, None, f'{x2}{ka - 1} is below the lowest level of its kind'
                continue
            if (x, x2, inv.key(-d), m) not in inv.pairs:
                yield label, None, f'pair {x} {x2} (step {-d}) with {m} K in the chain'
                continue
            if m and (x, m, x2) not in inv.kruns:
                yield label, None, f'{m} K between {x} and {x2} in the chain'
                continue
            dir2, g2, turned = w
            U2 = norm(shift(U, d, turned, g), g2, self.LM, self.YM)
            D2 = norm(shift(D, d, turned, g), g2, self.LM, self.YM)
            U3, D3 = pre(U2, D2, d, g2)
            yield label, (a, x2, b2, ka, dir2, g2, norm(U3, g2, self.LM, self.YM),
                          norm(D3, g2, self.LM, self.YM)), None

    def lowest(self, a, k):
        """A lower bound on the level of a letter of kind a that is not a
        stop and lies at level k or above; every bound of A or more is read
        as A, where every lowest level holds."""
        k = max(1, self.inv.minlev[a], k)
        return k if self.exact else min(k, self.A)

    def base(self, st, a, d, n, P, w):
        """None if every chain that ends on P W[b+1:], with c_b = a, d below
        c_b+1 and n K's between them, has the invariants and lies below W;
        else the condition that fails. w: the reading of W at c_b."""
        inv, rank = self.inv, self.proc.rank
        kind, x, b, kl, dirw, g, U, D = st
        dirb, gb, turned = w
        if not P:
            return f'{a} passes the bare rest'
        X, s = P[-1]
        if X != 'K' and not (s < 0 or s == 0 and rank[X] < rank[a]):
            return f'{X} next to the rest is not below {a}'
        kb = self.lowest(a, kl - d)
        nonk = [(i, X, s) for i, (X, s) in enumerate(P) if X != 'K']
        for i, X, s in nonk:
            if X not in inv.minlev or kb + s < inv.minlev[X]:
                return f'{X}{kb + s} in the rule word of {a}{kb} is below the lowest level of its kind'
        for (i1, X1, s1), (i2, X2, s2) in zip(nonk, nonk[1:]):
            m = i2 - i1 - 1
            if (X1, X2, inv.key(s2 - s1), m) not in inv.pairs or m and (X1, m, X2) not in inv.kruns:
                return f'pair {X1} {X2} with {m} K inside the rule word of {a}'
        if nonk:
            i1, X1, s1 = nonk[0]
            m = b + i1
            if (x, X1, inv.key(s1 - d + 1), m) not in inv.pairs or m and (x, m, X1) not in inv.kruns:
                return f'pair {x} {X1} (step {s1 - d + 1}) with {m} K where the chain meets the rule word of {a}'
            iq, Xq, sq = nonk[-1]
            m = len(P) - 1 - iq + n
            if (Xq, kind, inv.key(d - sq), m) not in inv.pairs or m and (Xq, m, kind) not in inv.kruns:
                return f'pair {Xq} {kind} (step {d - sq}) with {m} K after the rule word of {a}'
            if d == sq:
                return 'a level step 0 where the rule word meets the rest'
            # The reading of the chain reaches the last letter of P from
            # c_b+1 as W reaches c_b, in the same direction, with the same
            # last peak (as in Lemma L). Levels relative to c_b from here.
            state, v = (dirb, ('W',)), sq
            for i, X, s in reversed(nonk[:-1]):
                state = c_read(state, v, s, gb)
                if state is None:
                    return f'the peaks inside the rule word of {a}'
                v = s
            state = c_read(state, v, d - 1, gb)
            if state is None:
                return f'the peaks where the rule word of {a} meets the chain'
            dirc, peak = state
            peak = ('k', peak[1] - d) if peak[0] == 'L' else ('k', 0) if turned else ('P',)
        else:
            m = b + len(P) + n
            if (x, kind, inv.key(1), m) not in inv.pairs or m and (x, m, kind) not in inv.kruns:
                return f'pair {x} {kind} (step 1) with {m} K across the rule word of {a}'
            dirc, peak = 'down', (('k', 0) if dirw in (None, 'up') else ('P',))
        th = U if dirc in (None, 'up') else D
        if not meets(peak, th, g):
            return f'the peaks of the chain on the rule word of {a}'
        return None

    def check_chains(self):
        count, work = 0, []
        for kd, k, n, nxt, sj in self.contexts():
            if k == 0:
                continue
            for r in sorted(self.chain[kd]):
                st, fail = self.start(kd, k, n, nxt, sj, r)
                if st is None:
                    continue
                count += 1
                if fail:
                    return count, f'chain from {kd}{k} at place {r}, {n} K, next {nxt}, state {sj}: {fail}'
                if st not in self.seen:
                    self.seen.add(st)
                    work.append(st)
        while work:
            st = work.pop()
            for label, nxt_st, fail in self.steps(st):
                count += 1
                if fail:
                    return count, f'chain at {show(st)}, {label}: {fail}'
                if nxt_st is not None and nxt_st not in self.seen:
                    self.seen.add(nxt_st)
                    work.append(nxt_st)
        return count, None


def show(st):
    kind, x, b, kl, dirw, g, U, D = st
    gs = 'inf' if g == INF else f'{g[0]}' if g[1] else f'>={g[0]}'
    return f'{kind}{kl} or above with {x} and {b} K, W {dirw} gap {gs}, levels up {U} down {D}'


# --------------------------------------------------------------- Lemma C

def lemma_c(proc, W):
    """The children of W by Lemma C, in order, each as (word, chain, base):
    chain lists (position in W, place of the argument word) from c_b+1 to
    c_e; base is ('rest', position, place), ('fresh',) or ('stop',)."""
    nk = [j for j, (kd, _) in enumerate(W) if kd != 'K']
    front, older = None, []
    for idx, j in enumerate(nk):
        kd, k = W[j]
        Y = W[j + 1:]
        if k == 0:
            return [(Y, [], ('stop',))] + ([front] if front else []) + older
        n = (nk[idx + 1] if idx + 1 < len(nk) else len(W)) - j - 1
        new = []
        for i, (letters, base) in enumerate(proc.tpl[kd][2]):
            lt = tuple((x, None if st is None else k + st) for x, st in letters)
            if base == 'X':
                new.append((lt + Y, [], ('rest', j, i)))
            else:
                w, ch, bs = front if front else ((), [], ('fresh',))
                new.append((lt + w, ch + [(j, i)], bs))
        keep = new[n:]
        if idx == len(nk) - 1:
            return keep + older
        front, older = keep[0], keep[1:] + older
    return []


def lemma_l_prime(proc, W):
    """The children of W by Lemma L', when every head moves: the rest after
    a first letter that is a stop, or the words that the rule of the first
    letter other than K builds, on the rest or on an empty argument."""
    for j, (kd, k) in enumerate(W):
        if kd == 'K':
            continue
        Y = W[j + 1:]
        if k == 0:
            return [Y]
        return [tuple((x, None if st is None else k + st) for x, st in letters) + (Y if base == 'X' else ())
                for letters, base in proc.tpl[kd][2]]
    return []


def take(C, st, label):
    for lab, nxt_st, fail in C.steps(st):
        if lab == label:
            return True, nxt_st, fail
    return False, None, None


def replay(C, W, chain, base):
    """The walk of C along one chain child of W: (failure or None, states,
    whether every step was one that the walk lists)."""
    j_e, r = chain[-1]
    kd, k, n, nxt, sj = WL.context_of(W, j_e, 'peaks')
    if not C.exact:
        k, sj = min(k, C.A), WL.cap_state(sj, C.B)
    st, fail = C.start(kd, k, n, nxt, sj, r)
    if st is None:
        return 'dropped', [], False
    states = [st]
    if fail:
        return fail, states, True
    cur = j_e
    for j, i in reversed(chain[:-1]):
        found, st2, fail = take(C, st, ('wrap', W[j][0], W[cur][1] - W[j][1], i))
        if not found:
            return 'not listed', states, False
        if fail:
            return fail, states, True
        st, cur = st2, j
        states.append(st)
    if base[0] == 'fresh':
        found, _, fail = take(C, st, ('fresh',))
    else:
        j = base[1]
        found, _, fail = take(C, st, ('base', W[j][0], W[cur][1] - W[j][1], base[2]))
    return fail, states, found


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


# The passing processes of the corpus that the two lemmas address, from the
# run of #173 over the 286 operators through size 14 whose kinds repeat: heads
# X with one argument per letter, no level step 0, and argument words of one
# letter (STABLE) or of K's only (K_ONLY); and the heads that move (MOVES).
STABLE = ['λx y z.y (λu.y) (x (x z))', 'λx y z.y y (x (x (λu.z)))',
          'λx y z.y (λu.y) (λu.x (x z))', 'λx y z.y (λu v.y) (x (x z))']
K_ONLY = ['λx y z.y (λu v.z) (x (x y))', 'λx y z.y (λu.x (x y)) (λu.z)',
          'λx y z.y (x (x (λu.y))) (λu.z)', 'λx y z.y (x (x y)) (λu v.z)',
          'λx y z.y (λu.z) (x (x y))', 'λx y z.y (x (x y)) (λu.z)',
          'λx y z.y (λu.z) (λu.x (x y))']
MOVES = ['λx y z u.u (λv.z) (x (x y))', 'λx y z u.u (λv.u) (x (x y))',
         'λx y z.z (λu.x (x y)) (λu.z)', 'λx y z u.z (λv.u) (x (x y))',
         'λx y z u.u (x (x y)) (λv.z)', 'λx y z u.z (x (x y)) (λv.u)',
         'λx y z.z (x (x y)) (λu.z)', 'λx y z u.z (x (x y)) (λv.z)',
         'λx y z.z (λu.z) (x (x y))', 'λx y z.z (λu.z) (λu.x (x y))',
         'λx y z u.u (x (x y)) (λv.u)', 'λx y z.z (x (x y)) (λu v.z)',
         'λx y z u.z (λv.z) (x (x y))', 'λx y z.z (λu v.z) (x (x y))']


def check_lemma_c(L=4, R=7):
    detail, ok = [], True
    for s in STABLE:
        proc, inv = WL.setup(T.parse(s), mode='peaks')
        words = list(WL.iter_words(inv, L)) + sorted(WP.reached(proc, R, 400000), key=str)
        bad = sum(proc.children(W)[1] != [c for c, _, _ in lemma_c(proc, W)] for W in words)
        ok = ok and bad == 0
        detail.append(f'{s}: {len(words)} words' + (f', {bad} differ' if bad else ''))
    nm = badm = 0
    for s in MOVES:
        proc, inv = WL.setup(T.parse(s), mode='sign')
        words = list(WL.iter_words(inv, L)) + sorted(WP.reached(proc, R, 400000), key=str)
        nm += len(words)
        badm += sum(proc.children(W)[1] != lemma_l_prime(proc, W) for W in words)
    ok = ok and badm == 0
    detail.append(f"the {len(MOVES)} whose heads move, by Lemma L': {nm} words"
                  + (f', {badm} differ' if badm else ''))
    report('lemma-c', ok, f'levels <= {L} and reached for n <= {R}: ' + '; '.join(detail))


def walk_all(proc, inv, L):
    """Replay every chain child of every word of inv at levels <= L, with
    exact gaps and with the bounds of the check: a dict of counts."""
    Ca, Cx = Passing(proc, inv), Passing(proc, inv, exact=True)
    _, fail = Ca.check()
    out = {'chains': 0, 'fail': 0, 'differ': 0, 'unsound': 0, 'unlisted': 0, 'unreached': 0}
    for W in WL.iter_words(inv, L):
        for child, chain, base in lemma_c(proc, W):
            if not chain:
                continue
            truth = inv.holds(child) and proc.less(child, W)
            fx, _, okx = replay(Cx, W, chain, base)
            fa, states, oka = replay(Ca, W, chain, base)
            out['chains'] += 1
            out['fail'] += not truth
            out['differ'] += (fx is None) != truth
            out['unsound'] += fa is None and not truth
            out['unlisted'] += not (okx and oka)
            out['unreached'] += fail is None and any(st not in Ca.seen for st in states)
    return out


def check_exact():
    detail, ok = [], True
    for s in STABLE:
        for R, L in ((6, 4), (4, 4), (3, 4)):
            proc = WP.derive(T.parse(s))
            inv = WP.Invariant(WP.reached(proc, R, 400000), 'peaks')
            c = walk_all(proc, inv, L)
            good = not (c['differ'] or c['unsound'] or c['unlisted'] or c['unreached'])
            ok = ok and good and c['chains'] > 0
            detail.append(f'{s} off n <= {R}: {c["chains"]} chains, {c["fail"]} fail'
                          + ('' if good else f', {c["differ"]} differ, {c["unsound"]} passed wrongly, '
                             f'{c["unlisted"]} steps not listed, {c["unreached"]} states not reached'))
    report('exact', ok, 'levels <= 4: ' + '; '.join(detail))


def chain_mutations(tpl):
    """wordlevels.mutations of the rule words on the rest; every K added to
    or dropped from a word built on an argument; every other kind for its
    letter."""
    yield from WL.mutations(tpl)
    kinds = sorted(k for k in tpl if k != 'K')
    for kd, (s, hd, temps) in sorted(tpl.items()):
        for ti, (letters, base) in enumerate(temps):
            if base == 'X':
                continue
            variants = []
            for li, (x, st) in enumerate(letters):
                if x == 'K':
                    variants.append(letters[:li] + letters[li + 1:])
                else:
                    variants += [letters[:li] + ((y, st),) + letters[li + 1:] for y in kinds if y != x]
            for li in range(len(letters) + 1):
                variants.append(letters[:li] + (('K', None),) + letters[li:])
            for v in variants:
                t = dict(tpl)
                t[kd] = (s, hd, temps[:ti] + ((v, base),) + temps[ti + 1:])
                yield f'{kd} argument word {ti}: {WP.fmt(tuple((x, 0 if y is None else y) for x, y in v))}', t


def move_mutations(tpl):
    """wordlevels.mutations of the rule words on the rest; every K added to
    or dropped from a word built on an argument; every letter, at step 0 or
    -1, put into it."""
    yield from WL.mutations(tpl)
    kinds = sorted(k for k in tpl if k != 'K')
    for kd, (s, hd, temps) in sorted(tpl.items()):
        for ti, (letters, base) in enumerate(temps):
            if base == 'X':
                continue
            variants = [letters[:li] + letters[li + 1:] for li, (x, _) in enumerate(letters) if x == 'K']
            for li in range(len(letters) + 1):
                variants += [letters[:li] + ((y, st),) + letters[li:]
                             for y in ['K'] + kinds for st in ((None,) if y == 'K' else (0, -1))]
            for v in variants:
                t = dict(tpl)
                t[kd] = (s, hd, temps[:ti] + ((v, base),) + temps[ti + 1:])
                yield f'{kd} argument word {ti}: {WP.fmt(tuple((x, 0 if y is None else y) for x, y in v))}', t


def screen(ops, mode, mutate, L, deepR):
    """Mutations of the rules of ops under the invariants of the original:
    counts of those that fail the closure at levels <= L, and of how the
    check treats them; of those that pass the check, how many close at
    levels <= L + 1 and have every word reached for n <= deepR in I."""
    c = {'fail': 0, 'caught': 0, 'refused': 0, 'wrong': 0, 'passed': 0, 'held': 0, 'unranked': 0,
         'differ': 0, 'strict': 0}
    wrong = []
    for s in ops:
        orig, inv = WL.setup(T.parse(s), mode=mode)
        for name, tpl in mutate(orig.tpl):
            proc = WP.Process(orig.ys, orig.root, tpl)
            if not proc.rank:
                c['unranked'] += 1
                continue
            _, fail = Passing(proc, inv).check()
            r = WL.bounded(proc, inv, L, 400000)
            if r[0] == 'FAIL':
                c['fail'] += 1
                if fail is None:
                    c['wrong'] += 1
                    wrong.append(f'{s} {name}')
                elif fail.startswith('refused'):
                    c['refused'] += 1
                else:
                    c['caught'] += 1
            elif fail is None:
                c['passed'] += 1
                try:
                    deep = WP.reached(proc, deepR, 400000)
                    good = (WL.bounded(proc, inv, L + 1, 2000000)[0] == 'CLOSED'
                            and all(inv.holds(W) for W in deep))
                except (NB.Cycle, NB.TooMany, WP.TooLong, WP.Unsupported):
                    good = False
                c['held'] += good
                if not good:
                    wrong.append(f'{s} {name} (passes, not closed)')
            else:
                c['strict'] += 1
            if mode == 'peaks' and not Passing(proc, inv).refusal():
                w = walk_all(proc, inv, L)
                c['differ'] += w['differ'] + w['unsound'] + w['unlisted']
    return c, wrong


def check_chains():
    detail, ok = [], True
    for s in STABLE:
        proc, inv = WL.setup(T.parse(s), mode='peaks')
        C = Passing(proc, inv)
        nc, fail = C.check()
        ok = ok and fail is None
        detail.append(f'{s}: ' + (f'{nc} steps, {len(C.seen)} states pass' if not fail else fail))
    for s in K_ONLY:
        proc, inv = WL.setup(T.parse(s), mode='peaks')
        _, fail = Passing(proc, inv).check()
        ok = ok and fail is not None and fail.startswith('refused')
    detail.append(f'the {len(K_ONLY)} with argument words of K only: refused')
    c, wrong = screen(STABLE[:2], 'peaks', chain_mutations, 3, 7)
    ok = ok and c['wrong'] == 0 and c['fail'] > 0 and c['held'] == c['passed'] and c['differ'] == 0
    detail.append(f'mutations of A and B that fail the closure at levels <= 3 under the invariants '
                  f'of the original: {c["fail"]}, of which the check fails {c["caught"]}, refuses '
                  f'{c["refused"]} and passes {c["wrong"]}; mutations that pass the check: '
                  f'{c["passed"]}, of which {c["held"]} close at levels <= 4 and have every word '
                  f'reached for n <= 7 in the invariants; {c["strict"]} do not fail the closure at '
                  f'levels <= 3 but fail the check or are refused; {c["unranked"]} without an order '
                  f'of their kinds; the walk differs from the children on {c["differ"]} chains'
                  + (f'; WRONG: {wrong}' if wrong else ''))
    report('chains', ok, '; '.join(detail))


def check_moves():
    detail, ok, npass = [], True, 0
    for s in MOVES:
        proc, inv = WL.setup(T.parse(s), mode='sign')
        nc, fail = Passing(proc, inv).check()
        ok = ok and fail is None
        npass += fail is None
        if fail:
            detail.append(f'{s}: {fail}')
    detail.insert(0, f'{npass} of {len(MOVES)} pass with the signs of the steps')
    c, wrong = screen(MOVES, 'sign', move_mutations, 4, 7)
    ok = ok and c['wrong'] == 0 and c['fail'] > 0 and c['held'] == c['passed']
    detail.append(f'mutations that fail the closure at levels <= 4 under the invariants of the '
                  f'original: {c["fail"]}, of which the check fails {c["caught"]}, refuses '
                  f'{c["refused"]} and passes {c["wrong"]}; mutations that pass the check: '
                  f'{c["passed"]}, of which {c["held"]} close at levels <= 5 and have every word '
                  f'reached for n <= 7 in the invariants; {c["strict"]} do not fail the closure at '
                  f'levels <= 4 but fail the check or are refused; {c["unranked"]} without an order '
                  f'of their kinds'
                  + (f'; WRONG: {wrong}' if wrong else ''))
    report('moves', ok, '; '.join(detail))


def run_one(F, mode):
    proc = WP.derive(F)
    kind, head = WL.classify(proc)
    print(f'class           {kind}, heads {head}')
    for m in ([mode] if mode else ['peaks', 'sign']):
        proc, inv = WL.setup(F, mode=m)
        C = Passing(proc, inv)
        nc, fail = C.check()
        print(f'{m:15s} ' + (fail if fail and fail.startswith('refused') else
                             f'FAIL at one of {nc} steps: {fail}' if fail else
                             f'closed at every level: {nc} steps' + (f', {len(C.seen)} states of the walk'
                                                                     if C.seen else '')))


def run_files(files, R):
    t0, tally = time.time(), {}
    for path in files:
        for line in open(path, encoding='utf-8'):
            r = line.rstrip('\n').split('\t')
            if len(r) < 4 or not r[2].startswith('passing'):
                continue
            out = []
            for mode in ('peaks', 'sign'):
                proc, inv = WL.setup(T.parse(r[1]), R=R, mode=mode)
                nc, fail = Passing(proc, inv).check()
                verdict = 'refused' if fail and fail.startswith('refused') else 'FAIL' if fail else 'PASS'
                tally[mode, verdict] = tally.get((mode, verdict), 0) + 1
                out.append(fail if verdict == 'refused' else
                           f'FAIL at one of {nc} steps: {fail}' if fail else f'PASS {nc} steps')
            print('\t'.join(r[:4] + out), flush=True)
    print('# ' + '; '.join(f'{m}: ' + ', '.join(f'{v} {tally.get((m, v), 0)}'
                                                for v in ('PASS', 'FAIL', 'refused'))
                           for m in ('peaks', 'sign')) + f'; read off n <= {R}; {time.time() - t0:.0f}s')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator')
    ap.add_argument('--mode', choices=['peaks', 'sign'])
    ap.add_argument('--from', dest='files', nargs='+')
    ap.add_argument('--reach', type=int, default=5)
    cfg = ap.parse_args()
    if cfg.operator:
        run_one(T.parse(cfg.operator), cfg.mode)
        return 0
    if cfg.files:
        run_files(cfg.files, cfg.reach)
        return 0
    t0 = time.time()
    check_lemma_c()
    check_exact()
    check_chains()
    check_moves()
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
