#!/usr/bin/env python3
"""Whole stack: letters that take the whole stack, read with one word each (#186).

severalwords.py (#185) reduces 221 of the 269 head-X word processes whose
letters take several words or none to one-word processes. Issue #186 asks
about the other 48. notes/whole-stack.md answers without pair counts. In all
48 the stack holds at most H = 2 words (Lemma Q) and every letter takes at
least 2, so every letter takes the whole stack.

- In 24 a letter builds on two taken words. None of these builds a rule word
  on the rest, so they are case (i) of Theorem M, which reads several words
  directly.
- In the other 24 every letter builds only on its first taken word or on
  the rest. Let P1 be the one-word process with the same rule words, in which
  every letter takes only its first word. Lemma Y: (a) before the first stop
  the stack of P is a prefix of the stack of P1, unless the word has the
  factor of the lemma, a letter followed by as many K's as it has rule words
  and then by a letter at level >= 1; so without the factor, the children of
  a word in P are the first children of the word in P1. (b) The letter of a
  factor clears the stack of P, so the children in P of a word are those of
  its suffix after the last factor. Corollary Y: if Lemma Z accepts the front
  closure of P1, the rank of P1 falls along every edge of every tree of P, so
  every tree of P is finite.

Lemma Z on the front closure of P1 accepts the 20 closed processes among the
24: 8 of case (i), 8 of case (ii), 3 of case (iii), and L2, which
word-families §4 closes. It refuses the 4 unbounded ones. Through size 14
this is a second route only. The script imports severalwords.py, and through
it the scripts it loads, all unchanged.

The checks:
  scope     the 48 processes: the stack bound H and the words that the
            letters take; the 24 that build on two taken words build no rule
            word on the rest; the other 24 build only on their first word or
            on the rest; where else in the 269 the comparison applies
  compare   Lemma Y on every word with levels <= L and length <= M+1 of the
            24: the children of a word in P are those of its suffix after the
            last factor, and they are the first children of that suffix in P1
  check     Lemma Z on the front closure of each P1: the verdicts against
            the labels of Theorem M, and the count with NEED
  reached   the trees of the roots for n <= R, at most W words a tree, in the
            24: Lemma Y holds on every word reached, its normal form in P1 is
            a word of the front closure, and in the accepted processes the
            rank of P1 falls along every edge of P
  invariant Lemma G of notes/front-counts.md on every normal word over the
            letters of the front closure of each P1, with levels <= L and
            length <= M
  weight    on the same words of the accepted processes: Lemma E, and the
            rank falls along every edge
  cycles    in the 4 unbounded processes the recursion of the weight meets a
            call that it is already making
  mutants   four wrong comparisons fail on words with levels <= 2 and length
            <= 5: Lemma Y without the cut of (b); P1 with the rule words on
            the taken word built on the rest; Lemma Y where a letter can take
            fewer words than the stack holds; and, on the words of `compare`
            with two factors at levels <= 2, the cut at the first factor in
            place of the last

Usage:
  python3 wholestack.py        the checks; L = 3, M = 3, R = 6, W = 3000
  python3 wholestack.py --process 'λx y z u.y (λv.y) (x (x z))'
                               P and P1 for one operator, the front closure of
                               P1, the condition (NP) of a first version, and
                               the verdict of Lemma Z
"""

import argparse
import collections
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


SW = _load('severalwords', HERE / 'severalwords.py')
FC, NF, LA = SW.FC, SW.NF, SW.LA
WP, WCo = LA.WP, LA.WCo
K, Loop, name, words, spell = SW.K, SW.Loop, SW.name, SW.words, SW.spell
LEVELS, CAP = FC.LEVELS, FC.CAP
L2 = SW.L2
MUTANTS = {'nocut': 'Lemma Y without the cut of (b)',
           'first': 'the cut at the first factor in place of the last',
           'rest': 'P1 with the rule words on the taken word built on the rest',
           'part': 'Lemma Y where a letter can take fewer words than the stack holds'}


# ------------------------------------------------------------ Lemma Y

def letters_of(tpl):
    return [(x, v) for x, v in sorted(tpl.items()) if x != K]


def bases(tpl):
    return {b for x, (s, hd, rules) in letters_of(tpl) for letters, b in rules}


def whole(tpl):
    """Every letter takes at least H words, H the bound of Lemma Q, so every
    letter takes the whole stack."""
    H = SW.bound(tpl)
    return H is not None and all(s >= H for x, (s, hd, r) in letters_of(tpl))


def one_word(tpl, mode='first'):
    """P1: every letter takes one word, and a rule word built on the first
    taken word is built on it; None if some rule word is built on a later
    taken word. The mode 'rest' is the mutant that builds them on the rest."""
    red = {K: tpl[K]}
    for x, (s, hd, rules) in letters_of(tpl):
        if any(b not in ('X', 0) for letters, b in rules):
            return None
        red[x] = (1, 'X', tuple((letters, 'X' if b == 'X' or mode == 'rest' else 0)
                                for letters, b in rules))
    return red


def factors(tpl, W):
    """The ends of the factors of Lemma Y: for each letter y before the first
    stop that is followed by n(y) or more K's and then by a letter other than
    K at level >= 1, the index of that letter."""
    out, i = [], 0
    while i < len(W):
        x, k = W[i]
        if x == K:
            i += 1
            continue
        if k == 0:
            break
        j = i + 1
        while j < len(W) and W[j][0] == K:
            j += 1
        if j < len(W) and W[j][1] and j - i - 1 >= len(tpl[x][2]):
            out.append(j)
        i = j
    return out


def cut(tpl, W, which=-1):
    """The suffix of W after its last factor (Lemma Y (b)), or W; the mutant
    'first' cuts after the first factor."""
    ends = factors(tpl, W)
    return W[ends[which]:] if ends else W


def np_fails(Fr, roots):
    """Condition (NP) of a first version: in the roots, and in every rule word
    that the front closure builds, at level 1 and at level >= 2, on the counts
    it can be built on (m on the rest, a front count on the taken word), each
    letter at level >= 1 is followed by fewer K's than it has rule words. It
    would keep the factor of Lemma Y out of the words reached in P1. None, or
    the first place where it fails."""
    for W in roots:
        for x, m, k in LA.fold(W):
            if k and m >= Fr.n(x):
                return f'the root {spell(LA.fold(W))}'
    for x, m in sorted(Fr.kinds):
        for j, (lead, body, on_rest) in enumerate(Fr.rule(x, m)):
            for p in sorted({m} if on_rest else Fr.pend):
                for k in LEVELS:
                    for i, (y, st, mm) in enumerate(body):
                        c = mm + (p if i == len(body) - 1 else 0)
                        if k + st >= 1 and c >= Fr.n(y):
                            return (f'rule word {j} of {name(x, m)} at level {k}, built on {p} K\'s: '
                                    f'{y} is followed by {c} K\'s')
    return None


class Row:
    """One of the 24 processes that build only on their first word or on
    the rest: P, P1, the reader of P1, and the front closure of P1."""

    def __init__(self, op, F, proc, lab):
        self.op, self.F, self.proc, self.lab = op, F, proc, lab
        self.red = one_word(proc.tpl)
        self.p1 = WP.Process(proc.ys, proc.root, self.red)
        self.roots = list(NF.root_words(proc))
        self.fr = FC.Front(self.red, self.roots)
        self.fr.verdict = self.fr.lemma_z()
        self.accepted = self.fr.verdict[0]
        self.need = bool(LA.NEED.certificate(F))


def norest(tpl):
    return 'X' not in bases(tpl)


def processes():
    """(operator, F, process, label, why, row) for the 48 processes that
    severalwords.py does not reduce; row is a Row for the 24 that build only
    on their first word or on the rest, otherwise None."""
    out = []
    for op, F, proc, V0, lab, (ins, how, why), Rd in SW.processes():
        if Rd is not None:
            continue
        row = Row(op, F, proc, lab) if one_word(proc.tpl) else None
        out.append((op, F, proc, lab, why, row))
    return out


def rows_of(procs):
    return [r[5] for r in procs if r[5] is not None]


def short_words(tpl, L, M):
    """The words with levels <= L and length <= M."""
    return words([(x, k) for x, v in letters_of(tpl) for k in range(L + 1)] + [(K, None)], M)


def two_factors(tpl, L):
    """The words x K^n(x) y z K^n(z) w, all four letters at one level
    1 <= k <= L: two factors of Lemma Y, the second with a letter before it."""
    xs = [x for x, v in letters_of(tpl)]
    for k in range(1, L + 1):
        for x, y, z, w in itertools.product(xs, repeat=4):
            yield (((x, k),) + ((K, None),) * len(tpl[x][2]) + ((y, k), (z, k))
                   + ((K, None),) * len(tpl[z][2]) + ((w, k),))


def compare_fails(proc, p1, ws, mode='exact', stop=False):
    """(words, children, words where P1 has more children, words with the
    factor, of those how many P1 reads wrongly without the cut, the first
    failure or None) for Lemma Y on the words ws. The modes 'nocut' and
    'first' are the mutants."""
    nw = nc = more = nf = nfd = 0
    first = None
    for W in ws:
        a = proc.children(W)[1]
        C = W if mode == 'nocut' else cut(proc.tpl, W, 0 if mode == 'first' else -1)
        b = p1.children(C)[1]
        ok = b[:len(a)] == a
        if C != W:
            nf += 1
            nfd += p1.children(W)[1][:len(a)] != a
            ok = ok and proc.children(C)[1] == a
        nw += 1
        nc += len(a)
        more += len(b) > len(a)
        if not ok and first is None:
            first = W
            if stop:
                break
    return nw, nc, more, nf, nfd, first


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:9s} {detail}', flush=True)


def word(W):
    return ' '.join(kd if k is None else f'{kd}_{k}' for kd, k in W)


def check_scope(procs, every):
    H = collections.Counter(SW.bound(p[2].tpl) for p in procs)
    wh = sum(whole(p[2].tpl) for p in procs)
    kinds = collections.Counter(p[4][0] for p in procs)
    sev = [p for p in procs if p[4][0] == 'several']
    ear = [p for p in procs if p[4][0] == 'earlier']
    sev_rest = sum(not norest(p[2].tpl) for p in sev)
    sev_lab = collections.Counter(p[3] for p in sev)
    # the entries that a letter of the 24 builds on, the padding words left out
    pads = collections.Counter(
        tuple(sorted({b for b in bases(p[2].tpl) if b != 'X' and b < SW.bound(p[2].tpl)}))
        for p in sev)
    two = sum(any(len({b for letters, b in r if b != 'X' and b < SW.bound(p[2].tpl)}) > 1
                  for x, (s, hd, r) in letters_of(p[2].tpl)) for p in sev)
    ear_p1 = sum(p[5] is not None for p in ear)
    ear_lab = collections.Counter((('rest' if not norest(p[2].tpl) else 'no rest'), p[3]) for p in ear)
    # the 269: where P1 is defined, and where every letter takes the whole stack
    have = [r for r in every if one_word(r[2].tpl)]
    full = [r for r in have if whole(r[2].tpl)]
    full_red = [r for r in full if r[6] is not None]
    lowH = collections.Counter(SW.bound(r[2].tpl) for r in full_red)
    ok = (len(procs) == 48 and H == {2: 48} and wh == 48 and kinds == {'several': 24, 'earlier': 24}
          and sev_rest == 0 and sev_lab == {'i': 24} and ear_p1 == 24
          and ear_lab == {('no rest', 'i'): 8, ('rest', 'ii'): 8, ('rest', 'iii'): 3, ('rest', 'other'): 1,
                          ('rest', 'unbounded'): 4}
          and len(have) == 187 and len(full) == len(full_red) + 24 and lowH == {0: 49, 1: 30, 2: 8})
    report('scope', ok, f'the {len(procs)} processes that severalwords.py does not reduce: the bound of Lemma Q is '
           + ', '.join(f'{h} in {v}' for h, v in sorted(H.items())) + f', and in {wh} every letter takes at least '
           f'that many words, so it takes the whole stack; {kinds["several"]} build on two taken words, '
           f'{sev_rest} of them on the rest (Theorem M: ' + ', '.join(f'({k}) {v}' for k, v in sorted(sev_lab.items()))
           + f'; the entries they build on, padding words left out: '
           + ', '.join(f'{list(k)} {v}' for k, v in sorted(pads.items()))
           + f'; {two} have a letter that builds on both entries); {kinds["earlier"]} build only on their first word '
           f'or on the rest, so P1 is defined in {ear_p1} of them: ' + ', '.join(f'{a} {b} {v}' for (a, b), v in
                                                                              sorted(ear_lab.items()))
           + f'; in all 269, P1 is defined in {len(have)}, and every letter takes the whole stack in '
           f'{len(full)} of them: the 24, and {len(full_red)} that severalwords.py reduces, with H = '
           + ', '.join(f'{h} in {v}' for h, v in sorted(lowH.items())))


def check_compare(rows, L, M):
    nw = nc = more = nf = nfd = nt = 0
    bad = []
    for r in rows:
        a, b, c, d, e, hit = compare_fails(r.proc, r.p1, short_words(r.proc.tpl, L, M))
        nw, nc, more, nf, nfd = nw + a, nc + b, more + c, nf + d, nfd + e
        if hit:
            bad.append((r.op, word(hit)))
        a, b, c, d, e, hit = compare_fails(r.proc, r.p1, two_factors(r.proc.tpl, L))
        nt += a
        if hit:
            bad.append((r.op, word(hit)))
    report('compare', not bad, f'{nw:,} words with levels <= {L} and length <= {M} in the 24 processes: their '
           f'{nc:,} children in P are the first children in P1 of the word, or of its suffix after the last factor '
           f'of Lemma Y, and P1 has more children in {more:,}; {nf:,} words have the factor, their children in P '
           f'are those of that suffix, and without the cut P1 reads {nfd:,} of them wrongly; the same holds on '
           f'the {nt:,} words x K^n(x) y z K^n(z) w at one level <= {L}, which have two factors'
           + (f'; fails: {bad[:3]}' if bad else ''))


def check_check(rows):
    acc = collections.Counter(r.lab for r in rows if r.accepted)
    refused = [r for r in rows if not r.accepted]
    unb = [r for r in refused if r.lab == 'unbounded']
    graphs = max(r.fr.verdict[1] for r in rows if r.accepted)
    need = sum(r.need for r in rows if r.accepted)
    counts = collections.Counter(tuple(sorted(r.fr.pend))[:3] + (('...',) if len(r.fr.pend) > 3 else ())
                                 for r in rows)
    ok = acc == {'i': 8, 'ii': 8, 'iii': 3, 'other': 1} and len(unb) == 4 and len(refused) == 4
    l2 = [r for r in rows if r.op == L2]
    report('check', ok, f'Lemma Z on the front closure of P1 accepts {sum(acc.values())} of the 24: '
           + ', '.join(f'({k}) {v}' for k, v in sorted(acc.items()) if k != 'other')
           + f' of Theorem M and {L2} ({l2[0].fr.verdict[1] if l2 else "?"} size-change graphs); {need} of them '
           f'with NEED; at most {graphs} graphs in a closure; front counts ' + ', '.join(
               f'{{{",".join(map(str, c))}}} {v}' for c, v in sorted(counts.items()))
           + f'; it refuses the {len(unb)} unbounded ones (' + '; '.join(
               f'{r.op}, {str(r.fr.verdict[1]).split(":")[0]}' for r in unb) + ')'
           + (f' and {[(r.op, r.lab) for r in refused if r.lab != "unbounded"]}' if len(refused) > len(unb) else ''))


def check_reached(rows, R, cap):
    nw = whole_ = trees = 0
    bad, cuts = [], [0]
    for r in rows:
        Fr = r.fr

        def test(W, kids):
            C = cut(r.proc.tpl, W)
            cuts[0] += C != W
            got = r.p1.children(C)[1]
            if got[:len(kids)] != list(kids):
                return 'P1 differs'
            V = Fr.nf(W)[1]
            why = Fr.outside(V)
            if why:
                return why
            if r.accepted:
                try:
                    rk = Fr.rank(V)
                    for C in kids:
                        if Fr.rank(Fr.nf(C)[1]) >= rk:
                            return f'the rank does not fall to {word(C)}'
                except Loop as e:
                    return f'loop {e}'
            return None

        for n in range(1, R + 1):
            a, wh, b = FC.explore(r.proc, Fr, n, cap, test)
            nw, trees, whole_ = nw + a, trees + 1, whole_ + wh
            bad += [(r.op, n, word(W), why) for n_, W, why in b][:1]
    acc_trees = [(r, n) for r in rows if r.accepted for n in range(1, R + 1)]
    report('reached', not bad, f'{nw:,} words in the trees of the roots for n <= {R}, at most {cap:,} a tree, in '
           f'the 24 processes, {whole_} of {trees} trees whole: {cuts[0]} of them have the factor of Lemma Y, the '
           f'children in P are the first children in P1 as the lemma says, every normal form is a word of the '
           f'front closure, and in the {len(acc_trees)} trees of the accepted processes the rank of P1 falls '
           f'along every edge of P' + (f'; fails: {bad[:3]}' if bad else ''))


def check_invariant(rows, L, M):
    nw = nt = 0
    bad = []
    for r in rows:
        a, b, hit = FC.invariant_fails(r.fr, L, M)
        nw, nt = nw + a, nt + b
        if hit:
            bad.append((r.op, hit))
    report('invariant', not bad, f'{nw:,} normal words over the letters of the front closure of P1, with levels '
           f'<= {L} and length <= {M}, in the 24: each of the {nt:,} entries that a letter takes has a front count, '
           f'and every child is a word over the letters' + (f'; fails: {bad[:3]}' if bad else ''))


def check_weight(rows, L, M):
    nw = ne = 0
    bad_e, bad_w = [], []
    acc = [r for r in rows if r.accepted]
    for r in acc:
        Fr = r.fr
        for V in words(FC.alphabet(Fr, L), M):
            kids = Fr.children(V)
            nw += 1
            bad_e += [(r.op, b) for b in FC.payer_fails(Fr, V, kids)][:1]
            try:
                rk = Fr.rank(V)
                for C in kids:
                    ne += 1
                    if Fr.rank(C) >= rk:
                        bad_w.append((r.op, spell(V), spell(C)))
            except Loop as e:
                bad_w.append((r.op, spell(V), f'loop {e}'))
    report('weight', not bad_e and not bad_w, f'{nw:,} normal words over the letters of the front closure of P1, '
           f'with levels <= {L} and length <= {M}, in the {len(acc)} accepted processes: each letter pays exactly '
           f'for its own prefixes on its rest (Lemma E), and the rank falls along all {ne:,} edges'
           + (f'; fails: {(bad_e + bad_w)[:3]}' if bad_e or bad_w else ''))


def check_cycles(rows):
    found, missing = [], []
    for r in rows:
        if r.lab != 'unbounded':
            continue
        Fr, hit = r.fr, None
        letters = FC.alphabet(Fr, 3)
        for y in letters:
            if y[2] == 0:
                continue
            for s in [()] + [(z,) for z in letters if z[2]]:
                Fr.memo, Fr.active, Fr.calls = {}, set(), 0
                try:
                    Fr.w(y, Fr.front(s))
                except Loop as e:
                    if isinstance(e.args[0], tuple):
                        hit = (r.op, spell((y,)), spell(s))
                        break
            if hit:
                break
        (found if hit else missing).append(hit or r.op)
    report('cycles', len(found) == 4 and not missing,
           f'the recursion of the weight meets a call that it is already making in {len(found)} of the 4 '
           f'unbounded processes, from a letter of the front closure of P1 at level <= 3 and the letter after it: '
           + '; '.join(f'{op} at w({y} | {s})' for op, y, s in found)
           + (f'; none found in {missing}' if missing else ''))


def check_mutants(rows, every, L, M):
    lines, ok = [], True
    for mode, what in MUTANTS.items():
        hits, tried = [], 0
        if mode == 'part':
            cases = [(r[0], r[2], one_word(r[2].tpl)) for r in every
                     if one_word(r[2].tpl) and not whole(r[2].tpl)]
        else:
            cases = [(r.op, r.proc, one_word(r.proc.tpl, 'rest' if mode == 'rest' else 'first')) for r in rows]
        for op, proc, red in cases:
            tried += 1
            p1 = WP.Process(proc.ys, proc.root, red)
            ws = two_factors(proc.tpl, L) if mode == 'first' else short_words(proc.tpl, L, M)
            hit = compare_fails(proc, p1, ws, mode if mode in ('nocut', 'first') else 'exact', stop=True)[5]
            if hit:
                hits.append((op, hit))
        line = f'{what}: fails in {len(hits)} of {tried}'
        if hits:
            line += f', first {hits[0][0]} at {word(hits[0][1])}'
        ok = ok and bool(hits)
        lines.append(line)
    report('mutants', ok, f'on words with levels <= {L} and length <= {M}, and for the cut on the words of '
           f'`compare` with two factors: ' + '; '.join(lines))


# ---------------------------------------------------------- one operator

def show(op):
    F = LA.T.parse(op)
    proc = LA.WP.derive(F)
    tpl = proc.tpl
    print(op)
    print('  rules of P', tpl)
    print('  bound of Lemma Q', SW.bound(tpl), '; every letter takes the whole stack' if whole(tpl)
          else '; some letter takes fewer words than the stack can hold')
    red = one_word(tpl)
    if red is None:
        print('  P1 is not defined: a rule word is built on a later taken word')
        return
    print('  rules of P1', red)
    if not whole(tpl):
        print('  Lemma Y does not apply')
        return
    roots = list(NF.root_words(proc))
    Fr = FC.Front(red, roots)
    print('  front closure of P1: letters', ', '.join(name(x, m) for x, m in sorted(Fr.kinds)),
          '; front counts', sorted(Fr.pend))
    why = np_fails(Fr, roots)
    print('  condition (NP):', 'holds' if why is None else f'fails: {why}')
    ok, info = Fr.lemma_z()
    print('  Lemma Z on the front closure of P1:', f'accepts, {info} size-change graphs in the closure' if ok
          else f'refuses: {info}')
    if ok or 'size-change' in str(info):
        for src, dst, G in sorted(set(Fr.edges(sorted(Fr.kinds))), key=str):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G))
            print(f'    {LA.state_name(src)} -> {LA.state_name(dst)}: {arcs or "no arc"}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--levels', type=int, default=3, help='L')
    ap.add_argument('--length', type=int, default=3, help='M')
    ap.add_argument('--reach', type=int, default=6, help='R')
    ap.add_argument('--words', type=int, default=3000, help='W')
    ap.add_argument('--process', metavar='OPERATOR')
    cfg = ap.parse_args()
    if cfg.process:
        show(cfg.process)
        return 0
    t0 = time.time()
    every = SW.processes()
    procs = processes()
    rows = rows_of(procs)
    check_scope(procs, every)
    check_compare(rows, cfg.levels, cfg.length + 1)
    check_check(rows)
    check_reached(rows, cfg.reach, cfg.words)
    check_invariant(rows, cfg.levels, cfg.length)
    check_weight(rows, cfg.levels, cfg.length)
    check_cycles(rows)
    check_mutants(rows, every, 2, 5)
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
