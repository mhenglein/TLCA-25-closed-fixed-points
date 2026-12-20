#!/usr/bin/env python3
"""WORDLEVELS, closure at every level for word processes whose kinds repeat
(issue #173).

wordproc.py (#167) derives a word process from an operator and reads
invariants off the words it reaches. When no kind repeats along a word, a shift
(Lemma S) carries closure at one level bound to every level. When the kinds
repeat, wordproc.py only checks closure at levels <= 3. This script imports
wordproc.py unchanged and adds two checks.

  bounded   Closure at levels <= L for larger L. The words with the
            invariants are enumerated lazily, as wordproc.py does, and their
            number is capped. The answer is CLOSED, FAIL with a word and a
            child, or UNKNOWN when the cap is reached. A deep check also tests
            every word reached for n <= R + 2 against the invariants. When the
            invariants have a level step 0 the bounded check is NOT RUN: the
            enumeration, like that of wordproc.py, builds no word with a step
            0, although the invariants accept such words.

  contexts  An argument for every level, for local processes. A process is
            local when no rule puts letters in front of an argument: a word
            that a rule builds on an argument is the argument itself. Then
            every child of a word W is the empty word, the rest W[j+1:] after
            a stop W[j], or P W[j+1:] for a word P that the rule of W[j]
            builds on the rest, with the letters of P at the level of W[j]
            plus their step. Whether such a child has the invariants, and lies
            below W, depends only on the context of j:
              - the kind of W[j], and its level k, every k >= A read as A;
              - the number n of K's after W[j], and the next letter other
                than K with its level step d from k, or the end of the word;
                in sign mode d is 1 or -1, or 2 or -2 for every larger step;
              - the state of the reading of W from the variable end just
                after W[j]: its direction and its gap below the last peak,
                every gap above B read as B + 1.
            The reading of the child reaches the last letter of P in that
            state, with the gap raised by minus the step of the letter. Every
            condition is monotone in k and in the gap, so the cut values are
            the hardest cases. A word that W[j] pushes is skipped when it is
            dropped for certain: by one of the n K's, or by the next letter,
            read at a level >= 1 for certain, which takes it as an argument
            and does not push it back. When every head moves into an
            argument, only the first letter other than K is read, and nothing
            is dropped. The check runs over every context that the invariants
            allow, a finite set that contains every context that occurs. So
            if every context passes, the invariants are closed under the
            children, and every child lies below its parent, at every level
            (Lemma L of notes/repeated-kinds.md).

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  lazy        the lazy enumeration gives the same words as wordproc.py
  bounded-AB  A and B closed at levels <= 4, with the word counts of
              notes/repeated-kinds.md
  exact       for sample local processes, on every word with the invariants
              at levels <= 5 and every position: the context verdict with
              exact gaps and levels equals the invariants and the order of the
              word P W[j+1:]; the verdict with gaps cut at B and levels cut at
              A never passes a word that fails, also with B = 1; the cut
              context of every letter that is read is listed; every child that
              the process computes is empty, a rest after a stop, or such a
              word that the check does not drop, also for words with one or
              two K's put after the first letter when the heads move
  contexts    the sample local processes pass at every level; A and B are
              refused as not local; every mutation of a rule word of the
              sample whose closure fails at levels <= 4 fails the context
              check, and every mutation that passes it is closed at levels
              <= 6, with every word reached for n <= 8 in the invariants
  growing     λx y.y (x (x y)): the invariants with exact level steps close
              at levels <= 5 and fail at level 6, and words reached for n <= 8
              lack them; with the signs of the steps every context passes
  step0       λx y z u.y (x (x z)) (λv.u): with the signs of the steps its
              invariants have a level step 0 and accept Dv1 repeated any
              number of times; the enumeration builds no word with a step 0,
              the bounded check is NOT RUN, and a word reached for n = 6
              lacks the invariants

Usage:
  python3 wordlevels.py                     the checks
  python3 wordlevels.py --operator 'λx y.y (x (x y))' [--levels 4 5 6]
                        [--mode sign] [--reach R]
  python3 wordlevels.py --from FILE... --out FILE [--levels 4 5] [--cap N]
                        [--reach R] [--shard I --of K]
The run over files reads the lines that wordproc.py --sizes writes and takes
those whose invariants close only at levels <= 3. It also takes those that
wordproc.py refuses for a level step 0 (#176), which size runs before that
repair reported as closed with the signs of the steps; their exact steps are
skipped, as before. The invariants are read off
the words reached for n <= R, R = 5 by default as in the size runs of
notes/word-processes.md (--reach); the deep check goes to n <= R + 2. The
checks of the default run read them off n <= 6. It writes the size, the
operator, the class of the process and NEED; then, with exact level steps
(unless the size run already needed their signs) and with the signs of the
steps, the context verdict, the deep check and one column per level bound.
--mode sign with --operator skips the exact steps.
"""

import argparse
import importlib.util
import itertools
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


WP = _load('wordproc', HERE / 'wordproc.py')
NB, T = WP.NB, WP.T
INF = WP.INF


# ------------------------------------------------------------------ bounded

def iter_words(inv, L):
    """The words of Invariant.words(L), one at a time, in the same order."""
    letters = [(kd, k) for kd in sorted(inv.minlev) for k in range(inv.minlev[kd], L + 1)]
    peaks = inv.mode != 'span'
    stack = [((), None, 0, None)]
    while stack:
        Wd, Y, run, pk = stack.pop()
        if Wd and inv._complete(Y, run, pk):
            yield Wd
        if run < inv.maxrun:
            stack.append(((('K', None),) + Wd, Y, run + 1, pk))
        for X in letters:
            if Y is None:
                if X[0] not in inv.last or (run and (X[0], run, '$') not in inv.kruns):
                    continue
            elif ((X[0], Y[0], inv.key(Y[1] - X[1]), run) not in inv.pairs
                  or run and (X[0], run, Y[0]) not in inv.kruns):
                continue
            npk = WP.step_peaks(pk, X[1]) if peaks else None
            if peaks and npk is None:
                continue
            stack.append(((X,) + Wd, X, 0, npk))


def bounded(proc, inv, L, cap):
    """('CLOSED', words) or ('FAIL', words, reason) or ('UNKNOWN', words), or
    ('NOT RUN', reason) when the invariants have a level step 0: iter_words,
    like Invariant.words, builds no word with a step 0, but holds accepts
    such words, so the enumeration would miss part of the invariants."""
    if 0 in inv.steps:
        return ('NOT RUN', 'a level step 0, whose words the enumeration skips')
    n = 0
    for W in iter_words(inv, L):
        n += 1
        if cap is not None and n > cap:
            return ('UNKNOWN', cap)
        try:
            _, kids = proc.children(W)
        except WP.Unsupported as e:
            return ('FAIL', n, f'{WP.fmt(W)}: {e}')
        for K in kids:
            if not inv.holds(K, L):
                return ('FAIL', n, f'child {WP.fmt(K)} of {WP.fmt(W)} lacks the invariants')
            if not proc.less(K, W):
                return ('FAIL', n, f'child {WP.fmt(K)} of {WP.fmt(W)} is not below it')
    return ('CLOSED', n)


def show_bounded(r):
    if r[0] == 'CLOSED':
        return f'CLOSED {r[1]} words'
    if r[0] == 'UNKNOWN':
        return f'UNKNOWN over {r[1]} words'
    if r[0] == 'NOT RUN':
        return f'NOT RUN: {r[1]}'
    return f'FAIL after {r[1]} words: {r[2]}'


# ----------------------------------------------------------------- contexts

def classify(proc):
    """('local' or 'passing', 'X' or 'moves' or 'mixed')."""
    local = all(not letters for kd, (s, hd, temps) in proc.tpl.items()
                for letters, base in temps if base != 'X')
    heads = {hd == 'X' for kd, (s, hd, temps) in proc.tpl.items() if kd != 'K'}
    head = 'X' if heads == {True} else 'moves' if heads == {False} else 'mixed'
    return ('local' if local else 'passing'), head


def rel_step(st, delta):
    """The reading from the variable end, relative to the value just read:
    st = (direction, gap below the last peak), INF before the first peak.
    None when the peaks fail to decrease."""
    d, gap = st
    if delta == 0:
        return None
    if delta > 0:
        return ('up', gap - delta)
    if d in (None, 'up'):
        if not gap > 0:
            return None
        return ('down', -delta)
    return ('down', gap - delta)


def doomed(st):
    """Rising at or above the last peak: no word with this reading has the
    invariants, whatever follows."""
    return st[0] == 'up' and not st[1] > 0


def complete(st):
    return st[0] == 'down' or st[1] > 0


class Contexts:
    """The context check of a local process (Lemma L)."""

    def __init__(self, proc, inv):
        self.proc, self.inv = proc, inv
        self.kind, self.head = classify(proc)
        steps = [abs(d) for _, _, d, _ in inv.pairs] or [0]
        self.A = max(list(inv.minlev.values()) + [0]) + 1
        self.B = 2 * max(steps) + 4

    def refusal(self):
        if self.kind != 'local':
            return 'not local: a rule puts letters in front of an argument'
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
        return None

    # ---- one child
    def child(self, kd, k, n, nxt, sj, P):
        """None if the word P W[j+1:] has the invariants and lies below W, for
        every W in which W[j] = kd at level k has this context; else the
        condition that fails. nxt is (kind, step) of the next letter other
        than K, or None at the end; in sign mode a step of 2 or -2 stands for
        every step of at least 2 in size. sj is the state of the reading of W
        from the variable end just after W[j], with gaps read as given."""
        inv = self.inv
        seq, run = [], 0
        for x, s in P:
            if x == 'K':
                run += 1
                continue
            lev = k + s
            if x not in inv.minlev or lev < inv.minlev[x]:
                return f'{x}{lev} is below the lowest level of its kind'
            seq.append((x, lev, run))
            run = 0
        n2 = run + n
        for (a, la, _), (b, lb, m) in zip(seq, seq[1:]):
            if (a, b, inv.key(lb - la), m) not in inv.pairs:
                return f'pair {a}{la} {b}{lb} with {m} K inside the rule word'
            if m and (a, m, b) not in inv.kruns:
                return f'{m} K between {a} and {b} inside the rule word'
        if seq:
            if seq[0][0] not in inv.first:
                return f'first letter {seq[0][0]}'
            if seq[0][2] and ('^', seq[0][2], seq[0][0]) not in inv.kruns:
                return f'{seq[0][2]} K before the first letter {seq[0][0]}'
            a, la, _ = seq[-1]
            if nxt is not None:
                b, d = nxt
                if (a, b, inv.key(k + d - la), n2) not in inv.pairs:
                    return f'pair {a}{la} {b}(step {k + d - la}) with {n2} K at the junction'
                if n2 and (a, n2, b) not in inv.kruns:
                    return f'{n2} K between {a} and {b} at the junction'
            else:
                if a not in inv.last:
                    return f'last letter {a}'
                if n2 and (a, n2, '$') not in inv.kruns:
                    return f'{n2} K after the last letter {a}'
            # The peaks. The reading of the child is that of W up to the next
            # letter, then the letters of P from the right. It reaches the
            # last letter of P, at k + s, from the next letter as W reaches
            # W[j], in the same direction, so it stands there in the state sj
            # with its gap raised by -s. Then the other letters of P follow.
            if nxt is not None and k + nxt[1] == la:
                return 'a level step 0 at the junction'
            cur = (sj[0], sj[1] + (k - la))
            v = la
            for _, lev, _ in reversed(seq[:-1]):
                cur = rel_step(cur, lev - v)
                if cur is None:
                    return 'the peaks do not decrease'
                v = lev
            if not complete(cur):
                return 'the last peak is not below the one before it'
        elif nxt is not None:
            if nxt[0] not in inv.first:
                return f'first letter {nxt[0]}'
            if n2 and ('^', n2, nxt[0]) not in inv.kruns:
                return f'{n2} K before the first letter {nxt[0]}'
        elif n2 and ('^', n2, '$') not in inv.kruns:
            return f'a word of {n2} K'
        # the order: P W[j+1:] against W[j] W[j+1:]
        if P:
            x, s = P[-1]
            if x != 'K' and not (s < 0 or s == 0 and self.proc.rank[x] < self.proc.rank[kd]):
                return f'{x}{k + s} next to the rest is not below {kd}{k}'
        return None

    def stop(self, n, nxt):
        """The rest after a stop: a suffix of W, so only its front can fail."""
        inv = self.inv
        if nxt is not None:
            if nxt[0] not in inv.first:
                return f'first letter {nxt[0]} after a stop'
            if n and ('^', n, nxt[0]) not in inv.kruns:
                return f'{n} K before the first letter {nxt[0]} after a stop'
        elif n and ('^', n, '$') not in inv.kruns:
            return f'a word of {n} K after a stop'
        return None

    def rule_words(self, kd):
        """(place among the words pushed, letters) of the words that the rule
        of kd builds on the rest."""
        return [(i, letters) for i, (letters, base) in enumerate(self.proc.tpl[kd][2]) if base == 'X']

    def dropped(self, i, k, n, nxt):
        """True if the word pushed i-th by W[j] is dropped for certain before
        it can be a child: by one of the n K's after W[j], or by the next
        letter, read at a level >= 1 for certain, which takes it as an
        argument and builds nothing on it alone. When the heads move, the
        word ends at W[j] and nothing after it is read."""
        if self.head != 'X':
            return False
        if i < n:
            return True
        if nxt is None:
            return False
        b, d = nxt
        lowest = (-INF if self.inv.mode == 'sign' and d <= -2 else k + d) if k < self.A else (
            -INF if self.inv.mode == 'sign' and d <= -2 else self.A + d)
        if max(lowest, self.inv.minlev.get(b, 0)) < 1:
            return False
        s, hd, temps = self.proc.tpl[b]
        q = i - n
        return q < s and not any(not letters and base == q for letters, base in temps)

    # ---- every context
    def steps_of(self, kd, b, n):
        """The steps d from kd to b across n K that the pairs allow; in sign
        mode 1 and 2 stand for 1 and for every step >= 2, and so for -1, -2."""
        out = set()
        for a, b2, d, m in self.inv.pairs:
            if a == kd and b2 == b and m == n:
                out |= {d * 1, d * 2} if self.inv.mode == 'sign' else {d}
        return sorted(out)

    def states(self, d):
        """The states just after W[j] when the reading came from the next
        letter by the step -d (d = None: W[j] is the first letter read). A
        gap of B + 1 stands for every gap above B."""
        if d is None:
            return [(None, INF)]
        top = self.B + 1
        if d > 0:
            # down into W[j]: the gap is at least d (at least 2 for a step of
            # 2 or more in sign mode)
            return [('down', g) for g in range(min(d, top), top + 1)]
        return [('up', INF)] + [('up', g) for g in range(1, top + 1)]

    def contexts(self):
        inv = self.inv
        for kd in sorted(inv.minlev):
            if self.head == 'moves' and kd not in inv.first:
                continue
            for k in range(inv.minlev[kd], self.A + 1):
                for n in range(inv.maxrun + 1):
                    if n and not any(a == kd and m == n for a, m, _ in inv.kruns):
                        continue
                    nexts = []
                    if kd in inv.last and (n == 0 or (kd, n, '$') in inv.kruns):
                        nexts.append(None)
                    for b in sorted({b2 for a, b2, _, m in inv.pairs if a == kd and m == n}):
                        if n and (kd, n, b) not in inv.kruns:
                            continue
                        for d in self.steps_of(kd, b, n):
                            # skip a step that no word allows at this level:
                            # in sign mode 2 stands for steps as large as
                            # needed, and -2 for -2 and below
                            if k < self.A and not (inv.mode == 'sign' and d == 2) \
                                    and k + d < inv.minlev.get(b, 0):
                                continue
                            nexts.append((b, d))
                    for nxt in nexts:
                        for sj in self.states(None if nxt is None else nxt[1]):
                            yield kd, k, n, nxt, sj

    def check(self):
        """(number of contexts, first failure or None)."""
        why = self.refusal()
        if why:
            return 0, f'refused: {why}'
        count = 0
        for kd, k, n, nxt, sj in self.contexts():
            count += 1
            if k == 0:
                fail = self.stop(n, nxt)
                if fail:
                    return count, f'{kd}0, {n} K, next {nxt}: {fail}'
                continue
            for i, P in self.rule_words(kd):
                if self.dropped(i, k, n, nxt):
                    continue
                fail = self.child(kd, k, n, nxt, sj, P)
                if fail:
                    return count, (f'{kd}{k}, {n} K, next {nxt}, state {sj}, rule word '
                                   f'{WP.fmt(tuple((x, None if s is None else k + s) for x, s in P))}: {fail}')
        return count, None


# ------------------------------------------------- the context of a position

def context_of(W, j, mode='peaks'):
    """(kind, level, K's after, next, state just after W[j]) of the letter
    W[j], which is not K, with exact steps and gaps; in sign mode the step is
    cut to 2 in size."""
    kd, k = W[j]
    n, i = 0, j + 1
    while i < len(W) and W[i][0] == 'K':
        n += 1
        i += 1
    st, v = None, None
    for x, lev in reversed(W[j:]):
        if x == 'K':
            continue
        st = (None, INF) if st is None else rel_step(st, lev - v)
        v = lev
    if i == len(W):
        return kd, k, n, None, st
    d = W[i][1] - k
    if mode == 'sign':
        d = max(-2, min(2, d))
    return kd, k, n, (W[i][0], d), st


def cap_state(st, B):
    if st is None or st[1] == INF or st[1] <= B:
        return st
    return (st[0], B + 1)


# ------------------------------------------------------------- one operator

def setup(F, R=6, cap=20000, mode=None):
    proc = WP.derive(F)
    words = WP.reached(proc, R, cap)
    inv = WP.Invariant(words, mode)
    return proc, inv


def one_mode(proc, inv, levels, cap, R):
    out = {}
    nc, fail = Contexts(proc, inv).check()
    out['contexts'] = (fail if fail and fail.startswith('refused') else
                       f'FAIL at one of {nc} contexts: {fail}' if fail else
                       f'closed at every level: {nc} contexts pass')
    try:
        deep = WP.reached(proc, R + 2, 200000)
        bad = sum(not inv.holds(W) for W in deep)
        out['deep'] = (f'all {len(deep)} words for n <= {R + 2} have the invariants' if not bad
                       else f'FAIL: {bad} of {len(deep)} words for n <= {R + 2} lack the invariants')
    except NB.TooMany:
        out['deep'] = f'UNKNOWN: over 200000 words for n <= {R + 2}'
    except (NB.Cycle, WP.TooLong, WP.Unsupported) as e:
        out['deep'] = f'UNKNOWN: {type(e).__name__} for n <= {R + 2}'
    stop = False
    for L in levels:
        if stop:
            out[f'L{L}'] = 'NOT RUN'
            continue
        r = bounded(proc, inv, L, cap)
        out[f'L{L}'] = show_bounded(r)
        stop = r[0] != 'CLOSED'
    return out


def run_operator(F, mode, levels, cap, R=6):
    """A dict of strings for one operator: its class and NEED, then the checks
    with exact steps (unless the size run already needed the signs) and with
    the signs of the steps."""
    out = {}
    try:
        proc = WP.derive(F)
        words = WP.reached(proc, R, 20000)
    except (WP.Unsupported, NB.Cycle, NB.TooMany, WP.TooLong) as e:
        out['class'] = f'not derived again: {type(e).__name__} {e}'
        return out
    kind, head = classify(proc)
    out['class'] = f'{kind}, heads {head}'
    out['need'] = 'need' if WP.NEED.certificate(F) else 'need not shown'
    for m in ('peaks', 'sign'):
        if m == 'peaks' and mode == 'sign':
            continue
        for key, v in one_mode(proc, WP.Invariant(words, m), levels, cap, R).items():
            out[f'{m} {key}'] = v
    return out


# ------------------------------------------------------------------ checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:10s} {detail}', flush=True)


# Local processes of the corpus, with the mode of their invariants: heads X
# with and without arguments, heads that move, and a Gv letter that passes the
# bare rest. Their level steps grow with n, so all but one are read with the
# signs of the steps.
SAMPLE = [('λx y.y (x (x y))', 'sign'), ('λx y z.y (x (x y)) z', 'sign'),
          ('λx y z.y z (λu.x (x y))', 'sign'), ('λx y z u.u (x (x y))', 'sign'),
          ('λx y z.z (λu.x (x y))', 'sign'), ('λx y.y y (x (x y))', 'sign'),
          ('λx y.y (x (x (λz.y)))', None), ('λx y.y (λz u.x (x y))', 'sign'),
          ('λx y z u.y u (x (x y))', 'sign')]


def check_lazy():
    bad = []
    for op in 'AB':
        proc, inv = setup(T.parse(NB.OPS[op]))
        for L in (2, 3):
            if list(iter_words(inv, L)) != inv.words(L):
                bad.append(f'{op} L={L}')
    report('lazy', not bad, 'iter_words equals Invariant.words for A and B at levels <= 2 and <= 3'
           + (f'; differs: {bad}' if bad else ''))


def check_bounded_ab():
    got, ok = [], True
    for op, want in (('A', 97649), ('B', 56461)):
        proc, inv = setup(T.parse(NB.OPS[op]))
        r = bounded(proc, inv, 4, None)
        ok = ok and r == ('CLOSED', want)
        got.append(f'{op}: {show_bounded(r)}')
    report('bounded-AB', ok, 'closure at levels <= 4: ' + '; '.join(got))


def covered(C, W):
    """The words that the context check covers for W: the empty word, the
    rest after a stop, and the rule words on the rest that it does not drop,
    at every letter that is read."""
    words = {()}
    first = True
    for j, (kd, k) in enumerate(W):
        if kd == 'K':
            continue
        read = C.head == 'X' or first
        first = False
        if not read:
            continue
        kd, k, n, nxt, sj = context_of(W, j, C.inv.mode)
        if k == 0:
            words.add(W[j + 1:])
            if C.head != 'X':
                break
            continue
        for i, P in C.rule_words(kd):
            if not C.dropped(i, min(k, C.A), n, nxt):
                words.add(tuple((x, None if t is None else k + t) for x, t in P) + W[j + 1:])
    return words


def unexplained(C, W):
    try:
        _, kids = C.proc.children(W)
    except WP.Unsupported:
        return 1
    cov = covered(C, W)
    return sum(K not in cov for K in kids)


def check_exact(L=5):
    """The context verdict against the invariants and the order of the word
    itself, at every position of every word with the invariants at levels
    <= L; every context that occurs is enumerated; every child is accounted
    for."""
    detail, ok = [], True
    for (s, mode), B in itertools.product(SAMPLE, (None, 1)):
        proc, inv = setup(T.parse(s), mode=mode)
        C = Contexts(proc, inv)
        if B is not None:
            C.B = B
        if C.refusal():
            ok = False
            detail.append(f'{s}: refused ({C.refusal()})')
            continue
        listed = set(C.contexts())
        nw = npos = unexpl = mismatch = unsound = missing = synthetic = 0
        for W in iter_words(inv, L):
            nw += 1
            first = True
            for j, (kd, k) in enumerate(W):
                if kd == 'K':
                    continue
                kd, k, n, nxt, sj = context_of(W, j, inv.mode)
                read = C.head == 'X' or first
                first = False
                ctx = (kd, min(k, C.A), n, nxt, cap_state(sj, C.B))
                if read and ctx not in listed:
                    missing += 1
                if k == 0:
                    continue
                for i, P in C.rule_words(kd):
                    npos += 1
                    child = tuple((x, None if t is None else k + t) for x, t in P) + W[j + 1:]
                    actual = inv.holds(child) and proc.less(child, W)
                    mismatch += (C.child(kd, k, n, nxt, sj, P) is None) != actual
                    unsound += C.child(*ctx, P) is None and not actual
            unexpl += unexplained(C, W)
            if C.head != 'X':
                # words outside the invariants with K's after the first
                # letter: nothing after it is read, so nothing may be dropped
                f = next((j for j, (x, _) in enumerate(W) if x != 'K'), None)
                if f is not None:
                    for m in (1, 2):
                        synthetic += unexplained(C, W[:f + 1] + (('K', None),) * m + W[f + 1:])
        good = not (unexpl or mismatch or unsound or missing or synthetic)
        ok = ok and good
        if B is not None and good:
            continue
        detail.append(f'{s} ({inv.mode}): {nw} words, {npos} rule words' + ('' if good else
                      f', {mismatch} differ, {unsound} passed wrongly, {missing} contexts not listed, '
                      f'{unexpl} children unexplained, {synthetic} with K after the first letter'))
    report('exact', ok, f'levels <= {L}, gap bound as computed and 1: ' + '; '.join(detail))


def mutations(tpl):
    """Every change of one step, and every K added or dropped, in a rule word
    built on the rest."""
    for kd, (s, hd, temps) in sorted(tpl.items()):
        for ti, (letters, base) in enumerate(temps):
            if base != 'X':
                continue
            variants = []
            for li, (x, st) in enumerate(letters):
                if x != 'K':
                    for st2 in (0, -1):
                        if st2 != st:
                            variants.append(letters[:li] + ((x, st2),) + letters[li + 1:])
                else:
                    variants.append(letters[:li] + letters[li + 1:])
            for li in range(len(letters) + 1):
                variants.append(letters[:li] + (('K', None),) + letters[li:])
            for v in variants:
                t = dict(tpl)
                t[kd] = (s, hd, temps[:ti] + ((v, base),) + temps[ti + 1:])
                yield f'{kd} rule word {ti}: {WP.fmt(tuple((x, 0 if y is None else y) for x, y in v))}', t


def check_contexts(L=4):
    detail, ok = [], True
    for s, mode in SAMPLE:
        proc, inv = setup(T.parse(s), mode=mode)
        nc, fail = Contexts(proc, inv).check()
        ok = ok and fail is None
        detail.append(f'{s} ({inv.mode}): ' + (f'{nc} contexts pass' if not fail else fail))
    for op in 'AB':
        proc, inv = setup(T.parse(NB.OPS[op]))
        _, fail = Contexts(proc, inv).check()
        good = fail is not None and 'not local' in fail
        ok = ok and good
        detail.append(f'{op}: ' + (fail if fail else 'NOT refused'))
    caught = total = wrong = passed = held = 0
    for s, mode in SAMPLE:
        base, inv = setup(T.parse(s), mode=mode)
        for name, tpl in mutations(base.tpl):
            proc = WP.Process(base.ys, base.root, tpl)
            if not proc.rank:
                continue
            _, fail = Contexts(proc, inv).check()
            r = bounded(proc, inv, L, 200000)
            if r[0] == 'FAIL':
                total += 1
                if fail and not fail.startswith('refused'):
                    caught += 1
                elif not fail:
                    wrong += 1
            elif not fail:
                # a pass claims every level: test it two levels higher and on
                # every word reached for n <= 8
                passed += 1
                try:
                    deep = WP.reached(proc, 8, 200000)
                    good = (bounded(proc, inv, L + 2, 2000000)[0] == 'CLOSED'
                            and all(inv.holds(W) for W in deep))
                except (NB.Cycle, NB.TooMany, WP.TooLong, WP.Unsupported):
                    good = False
                held += good
    ok = ok and wrong == 0 and total > 0 and held == passed
    detail.append(f'mutations of the rules that fail the closure at levels <= {L} under the '
                  f'invariants of the original: {total}, of which the context check fails '
                  f'{caught}, refuses {total - caught - wrong} and passes {wrong}; mutations '
                  f'that pass the context check: {passed}, of which {held} are closed at levels '
                  f'<= {L + 2} and have every word for n <= 8 in the invariants')
    report('contexts', ok, '; '.join(detail))


def check_growing():
    """λx y.y (x (x y)): the invariants with exact steps read off n <= 6 close
    at levels <= 5, fail at level 6, and words for n <= 8 lack them; with the
    signs of the steps they pass every context."""
    s = 'λx y.y (x (x y))'
    proc, inv = setup(T.parse(s))
    r5, r6 = bounded(proc, inv, 5, None), bounded(proc, inv, 6, None)
    deep = WP.reached(proc, 8, None)
    bad = sum(not inv.holds(W) for W in deep)
    _, f1 = Contexts(proc, inv).check()
    proc2, inv2 = setup(T.parse(s), mode='sign')
    _, f2 = Contexts(proc2, inv2).check()
    bad2 = sum(not inv2.holds(W) for W in deep)
    ok = r5[0] == 'CLOSED' and r6[0] == 'FAIL' and bad > 0 and f1 and not f2 and bad2 == 0
    report('growing', ok, f'{s}, exact steps: levels <= 5 {show_bounded(r5)}; levels <= 6 '
           f'{show_bounded(r6)}; {bad} of {len(deep)} words for n <= 8 lack the invariants; '
           f'contexts: {f1}. Signs of the steps: every context passes, and all {len(deep)} '
           f'words have the invariants' if ok else f'{s}: {r5} {r6} {bad} {f1} {f2} {bad2}')


def step0(W):
    """Whether two letters of W other than K, with only K's between them, have
    the same level."""
    lv = [k for kd, k in W if kd != 'K']
    return any(a == b for a, b in zip(lv, lv[1:]))


def check_step0():
    """λx y z u.y (x (x z)) (λv.u): read off n <= 5 with the signs of the
    steps, its invariants have the level step 0 of Dv_k Dv_k and accept Dv1
    repeated any number of times. The enumeration builds no word with a step
    0, so the bounded check is NOT RUN, and a word reached for n = 6 lacks the
    invariants: the closure at a level bound, run on the words built, would
    pass."""
    s = 'λx y z u.y (x (x z)) (λv.u)'
    proc = WP.derive(T.parse(s))
    inv = WP.Invariant(WP.reached(proc, 5, 20000), 'sign')
    r = bounded(proc, inv, 6, None)
    plateau = all(inv.holds((('Dv', 1),) * m) for m in range(1, 40))
    built = list(iter_words(inv, 6))
    deep = WP.reached(proc, 6, None)
    bad = [W for W in deep if not inv.holds(W)]
    ok = (0 in inv.steps and r[0] == 'NOT RUN' and plateau
          and not any(step0(W) for W in built) and len(bad) > 0)
    report('step0', ok, f'{s}, signs of the steps: the invariants have a level step 0 and '
           f'accept Dv1 repeated 1 to 39 times; the enumeration builds {len(built)} words at '
           f'levels <= 6, none with a step 0; bounded at levels <= 6: {show_bounded(r)}; '
           f'{len(bad)} of {len(deep)} words for n <= 6 lack the invariants, the longest a run '
           f'of {max(len(W) for W in bad)} K' if ok else
           f'{s}: steps {sorted(inv.steps)} {r} plateau {plateau} {len(bad)}')


# --------------------------------------------------------------------- runs

def rows(files):
    """(size, operator, mode) for the lines of the size runs that close only at
    levels <= 3, and for those refused for a level step 0 (#176), which earlier
    size runs reported as closed with the signs of the steps."""
    for f in files:
        for line in open(f):
            r = line.rstrip('\n').split('\t')
            if len(r) < 8:
                continue
            if r[7].startswith('closed at levels <='):
                yield r[0], r[1], ('sign' if 'signs of the steps' in r[7] else None)
            elif r[7].startswith('closure not run: a level step 0'):
                yield r[0], r[1], 'sign'


def file_run(cfg):
    out = open(cfg.out, 'w') if cfg.out else sys.stdout
    t0, count = time.time(), 0
    for i, (size, op, mode) in enumerate(rows(cfg.files)):
        if i % cfg.of != cfg.shard:
            continue
        res = run_operator(T.parse(op), mode, cfg.levels, cfg.cap, cfg.reach)
        count += 1
        cols = [res.get(k, '-') for k in ['class', 'need']
                + [f'{m} {c}' for m in ('peaks', 'sign')
                   for c in ['contexts', 'deep'] + [f'L{L}' for L in cfg.levels]]]
        print('\t'.join([size, op] + cols), file=out, flush=True)
    print(f'# {count} operators; {time.time() - t0:.0f}s', file=out, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator')
    ap.add_argument('--mode', choices=['peaks', 'sign'])
    ap.add_argument('--from', dest='files', nargs='+')
    ap.add_argument('--out')
    ap.add_argument('--levels', type=int, nargs='+', default=[4, 5])
    ap.add_argument('--cap', type=int, default=2000000)
    ap.add_argument('--reach', type=int, default=5)
    ap.add_argument('--shard', type=int, default=0)
    ap.add_argument('--of', type=int, default=1)
    cfg = ap.parse_args()
    if cfg.files:
        file_run(cfg)
        return 0
    if cfg.operator:
        res = run_operator(T.parse(cfg.operator), cfg.mode, cfg.levels, cfg.cap, cfg.reach)
        for k, v in res.items():
            print(f'{k:15s} {v}')
        return 0
    t0 = time.time()
    check_lazy()
    check_bounded_ab()
    check_exact()
    check_contexts()
    check_growing()
    check_step0()
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS, {time.time() - t0:.1f}s')
    return 0 if all(RESULTS) else 1


if __name__ == '__main__':
    sys.setrecursionlimit(10 ** 7)
    threading.stack_size(1 << 29)
    box = []
    th = threading.Thread(target=lambda: box.append(main()))
    th.start()
    th.join()
    sys.exit(box[0] if box else 1)
