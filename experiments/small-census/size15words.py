#!/usr/bin/env python3
"""SIZE15WORDS, the derived word processes of size 15 (#188).

notes/word-processes.md derives a word process from each closed normal
operator with a nested call x (x S), x not free in S, that wordproc.py
supports (#167). Through size 14 there are 1,034, and Theorem M
(derived-corpus), Lemma V (refined-check) and Lemma S close all 1,017 that
the runs do not find unbounded. Issue #188 asks whether Theorem M and Lemma V
close every derived process of size 15 that the runs do not find unbounded.
notes/size-15-words.md answers no. In 8 processes a letter builds on two
taken words and on the rest, a shape that Theorem M refuses and that no
reading of Lemma V covers. Lemma S closes 4 of them, and a family of words,
Lemma I, closes the other 4. The P1 reading of whole-stack rests on Lemma Y,
whose letters take the whole stack. In 21 processes some letter pushes more
words than it takes, and Lemma Y' takes its place. The script imports
refinedcheck.py, and through it the scripts that it loads, all unchanged.

Lemma Y'. Let P be a head-X process in which every letter builds rule
words only on its first taken word or on the rest, no rule word holds a K,
and every letter other than K takes at least one word and pushes at least
one. Let P1 be the process of Lemma Y, in which every letter takes one word.
Then for every word without K, the children in P form a subsequence of the
children in P1. So every tree of P lies in the tree of P1 with the same
root, every edge of it is an edge of P1, and Lemma V on P1 closes P.

Lemma I. In each of the four processes of FAMILY, the children of the words
ε, Dv_k^m and Gv_k Dv_k^m are, as multisets: for k >= 1 and m >= 1, those of
Dv_k^m are Dv_(k-1)^(2m), ε twice, Dv_k^j for 1 <= j < m and Gv_k Dv_k^j for
0 <= j < m; for k >= 1 and m >= 0, those of Gv_k Dv_k^m are
Dv_(k-1)^(2m+1), ε twice, Dv_k^j for 1 <= j <= m and Gv_k Dv_k^j for
0 <= j < m; the only child of the stop Dv_0^m is Dv_0^(m-1); ε has none. So
(k, m, g), with g = 1 if Gv is present, falls lexicographically along every
edge. The root word at level n is Dv_(n-1), so every tree is finite, with
3 * 2^(n-1) - 1 words.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  count     census.normals lists 2,369,982 closed normal terms of size 15,
            as many as a count by recurrence gives, which also gives 563,907
            at size 14 as in #171; 58,285 of them have a nested call, and
            wordproc.py derives a word process from 2,126
  theorem   Theorem M accepts 2,036: (i) 425, (ii) 292, (iii) 25 and (iv)
            1,294; it refuses 90, all head-X; the runs find 35 of them
            unbounded, 31 by a word that reaches itself and 4 by a word that
            grows past 1,000 letters, for some n <= 5
  readings  the 832 head-X processes: 293 one-word, 386 reduced by Lemma J
            or Q, 36 read as P1 by Lemma Y, 21 as P1 by Lemma Y', and 96
            with a letter that builds on two taken words: in 78 no such
            letter builds on the rest
            (Theorem M (i) accepts them), in 6 they push their taken words
            bare (Theorem M (ii) accepts them), and in 12 such a letter
            builds letters on a taken word and on the rest (Theorem M
            refuses them)
  lemmaY'   Lemma Y' in the 21: for n <= 6 the children of every word
            reached in P form a subsequence of its children in P1; Theorem M
            refuses 3 of them that the runs do not find unbounded, and Lemma
            S closes one of the 3; mutant: Lemma Y (a), the first children
            of P1 in order, fails on a word reached in 14 of the 21, the
            other 2 of the 3 among them
  lemmaV    Lemma V on the pair closure, d = 2, accepts all 705 read
            processes that the runs do not find unbounded, the 47 among them
            that Theorem M refuses included (24 one-word, 15 reduced, 5 P1
            by Lemma Y and 3 by Lemma Y'), and refuses the 31 unbounded ones
            that it reads
  left      the 8 processes that neither check closes are the 12 of the
            last kind less the 4 unbounded ones; Lemma S (the invariants of
            wordproc.py) closes 4 at every level, the 4 of FAMILY are the
            others, and Lemma S refuses the 4 unbounded ones
  family    Lemma I: in each of the four, the children of the family for
            k, m <= 40 are as stated, the measure falls along every edge,
            and the trees of the roots for n <= 10 are the family, with
            3 * 2^(n-1) - 1 words; mutants: the orders (k, length) and
            (k, g, m) fail, and the children are not as stated in the 4
            unbounded processes
  reached   for every accepted process and n <= R, the tree has fewer than
            cap words and none reaches itself; the key of Theorem M falls
            along every edge where Theorem M accepts, and the rank of Lemma
            V falls along every edge between normal words where Lemma V
            accepts
  need      need.py gives NEED for 1,474 of the 2,126, and for the 1,446 of
            them that are closed, Lemma O gives infinitely many closed fixed
            classes; the other 28 are among the 35 unbounded
  digest    the counts and the SHA-256 of the listing (--list) are those of
            results/size15-words/summary.json, and refused.tsv there lists
            the 90 that Theorem M refuses

Usage:
  python3 size15words.py              the checks (about a minute, 4 GB)
  python3 size15words.py --list       one line per derived process
  python3 size15words.py --write      rewrite results/size15-words/
"""

import argparse
import collections
import functools
import hashlib
import importlib.util
import json
import pathlib
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE.parent.parent / 'results' / 'size15-words'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


sys.path.insert(0, str(HERE))
RC = _load('refinedcheck', HERE / 'refinedcheck.py')
WS, SW, FC, NF, LA = RC.WS, RC.SW, RC.FC, RC.NF, RC.LA
WCo = LA.WCo
WP, C, T, NB, NEED = WCo.WP, WCo.C, WCo.T, WCo.NB, WCo.NEED

SIZE = 15
FAMILY = ['λx y z u.y z (x (x u)) y', 'λx y z u.y y (x (x u)) z',
          'λx y z u.y (x (x z)) u y', 'λx y z u.y (x (x z)) y u']
D, G = 'Dv', 'Gv'


# ------------------------------------------------------------ enumeration

def count_normals(n, k=0):
    """The number of normal terms of size n with free variables among
    0..k-1, by the recurrence of census.normals, without listing them."""
    @functools.lru_cache(maxsize=None)
    def nf(n, k):
        return (nf(n - 1, k + 1) if n >= 2 else 0) + ne(n, k)

    @functools.lru_cache(maxsize=None)
    def ne(n, k):
        return (k if n == 1 else 0) + sum(ne(f, k) * nf(n - 1 - f, k) for f in range(1, n - 1))
    return nf(n, k)


def headx(proc):
    return all(proc.tpl[kd][1] == 'X' for kd in proc.tpl)


def builds_no_k(tpl):
    return all(kd != 'K' for x, (s, hd, rules) in tpl.items() if x != 'K'
               for letters, b in rules for kd, _ in letters)


def pushes_one(tpl):
    return all(rules for x, (s, hd, rules) in tpl.items() if x != 'K')


def takes_one(tpl):
    return all(s >= 1 for x, (s, hd, rules) in tpl.items() if x != 'K')


def lemma_y(tpl):
    """The hypotheses of Lemma Y (whole-stack §2) other than head X: rule
    words built on the first taken word or the rest, no letter pushing more
    words than it takes, and every letter taking the whole stack."""
    return WS.one_word(tpl) is not None and WS.whole(tpl)


def lemma_y_prime(tpl):
    """The hypotheses of Lemma Y' other than head X: rule words built on the
    first taken word or the rest, no K in a rule word, and every letter other
    than K taking at least one word and pushing at least one."""
    return (WS.one_word(tpl) is not None and builds_no_k(tpl) and takes_one(tpl)
            and pushes_one(tpl))


def subsequence(a, b):
    it = iter(b)
    return all(any(x == y for y in it) for x in a)


class Row:
    """One derived process: Theorem M, the unbounded runs, the reading and
    Lemma V, Lemma S and Lemma I where they apply, and NEED."""

    def __init__(self, op, F, proc):
        self.op, self.F, self.proc = op, F, proc
        self.V = WCo.Heads(proc.tpl, proc.roots(3))
        self.need = bool(NEED.certificate(F))
        self.headx = headx(proc)
        self.unb = WCo.unbounded(proc) if self.V.why else None
        self.src, self.rc, self.why = None, None, None
        self.lemma_s = self.family = None
        if self.headx:
            self.read()

    def read(self):
        proc, op, F = self.proc, self.op, self.F
        lab = self.V.case if not self.V.why else ('unbounded' if self.unb else 'other')
        Nd = None
        if LA.one_word(proc):
            self.src, Nd = 'one-word', FC.front_of(proc)
            roots, rootsof = NF.root_words(proc), (lambda n, p=proc: list(p.roots(n)))
        elif SW.several(proc):
            Rd, (ins, how, why) = SW.reduced_of(proc)
            if Rd is not None:
                phi = (lambda Ws, i=ins, a=Rd.always: [SW.phi(W, i, a) for W in Ws])
                self.src, Nd = 'reduced', Rd
                roots, rootsof = phi(NF.root_words(proc)), (lambda n, p=proc, f=phi: f(p.roots(n)))
            elif lemma_y(proc.tpl) or lemma_y_prime(proc.tpl):
                ws = WS.Row(op, F, proc, lab)
                self.src = 'P1' if lemma_y(proc.tpl) else "P1'"
                Nd, roots = ws.fr, ws.roots
                rootsof = (lambda n, p=proc: list(p.roots(n)))
            elif WS.one_word(proc.tpl):
                self.src = "P1 outside Lemmas Y and Y'"
            else:
                self.src, self.why = 'two taken words', why
        else:
            self.src = 'other shape'
        if Nd is not None:
            self.rc = RC.Row(self.src, op, F, lab, Nd, roots, rootsof)

    @property
    def accepted_m(self):
        return not self.V.why

    @property
    def accepted_v(self):
        return bool(self.rc is not None and self.rc.v[0])

    @property
    def closed(self):
        return self.accepted_m or self.accepted_v or bool(self.lemma_s) or bool(self.family)

    def line(self):
        m = f'({self.V.case})' if self.accepted_m else f'refused ({self.V.code})'
        v = ('-' if self.rc is None else
             'accepts' if self.rc.v[0] else 'refuses: ' + str(self.rc.v[1]).split(':')[0])
        other = ('Lemma S' if self.lemma_s else 'Lemma I' if self.family else '-')
        return '\t'.join([self.op, 'need' if self.need else 'need not shown', m,
                          self.unb or '-', self.src or 'heads move', v, other])


def derived_rows():
    """(totals, rows): the closed normal terms of size 15, those with a
    nested call, the refusals of wordproc.py, and a Row per derived process."""
    total = nested = 0
    refusals = collections.Counter()
    rows = []
    for F in C.normals(SIZE, 0):
        total += 1
        if not WP.has_nested_call(F):
            continue
        nested += 1
        try:
            proc = WP.derive(F)
        except WP.Unsupported as e:
            refusals[str(e)] += 1
            continue
        rows.append(Row(C.show(F), F, proc))
    for r in rows:
        if r.V.why and r.src == 'two taken words' and not r.unb:
            res, _ = WP.run_operator(r.F)
            r.lemma_s = res.get('invariants', '').startswith('closed at all')
            r.family = r.op in FAMILY and family_ok(r.proc)[0]
        elif r.op in FAMILY:
            r.family = family_ok(r.proc)[0]
    return (total, nested, refusals), rows


# ---------------------------------------------------------- Lemma I

def dv(k, m):
    return ((D, k),) * m


def gdv(k, m):
    return ((G, k),) + dv(k, m)


def stated(W):
    """The children of a word of the family, as Lemma I states them."""
    if not W:
        return []
    if W[0][0] == G:
        k, m = W[0][1], len(W) - 1
        return ([dv(k - 1, 2 * m + 1), (), ()] + [dv(k, j) for j in range(1, m + 1)]
                + [gdv(k, j) for j in range(m)])
    k, m = W[0][1], len(W)
    if k == 0:
        return [dv(0, m - 1)]
    return [dv(k - 1, 2 * m), (), ()] + [dv(k, j) for j in range(1, m)] + [gdv(k, j) for j in range(m)]


def measure(W, order='kmg'):
    """(k, m, g) for a word of the family; ε is least."""
    if not W:
        return (-1, 0, 0)
    g = int(W[0][0] == G)
    k, m = W[0][1], len(W) - g
    if order == 'length':
        return (k, len(W))
    return (k, m, g) if order == 'kmg' else (k, g, m)


def family(K, M):
    """The words of the family with level <= K and m <= M."""
    out = [()] + [dv(0, m) for m in range(1, M + 1)]
    for k in range(1, K + 1):
        out += [dv(k, m) for m in range(1, M + 1)] + [gdv(k, m) for m in range(M + 1)]
    return out


def at_level(n):
    """The family reached from the root Dv_(n-1) by Lemma I."""
    out = {()} | {dv(0, m) for m in range(1, 2 ** (n - 1) + 1)}
    for k in range(1, n):
        top = 2 ** (n - 1 - k)
        out |= {dv(k, m) for m in range(1, top + 1)} | {gdv(k, m) for m in range(top)}
    return out


def family_ok(proc, K=40, M=40):
    """(True, words checked) if the children of the family are as stated,
    else (False, the first word where they are not)."""
    n = 0
    for W in family(K, M):
        n += 1
        if sorted(proc.children(W)[1]) != sorted(stated(W)):
            return False, W
    return True, n


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


def check_count(totals, rows):
    total, nested, refusals = totals
    by = count_normals(SIZE), count_normals(SIZE - 1)
    ok = total == by[0] == 2_369_982 and by[1] == 563_907 and nested == 58_285 and len(rows) == 2_126
    top = ', '.join(f'{v:,} {k}' for k, v in refusals.most_common(3))
    report('count', ok, f'{total:,} closed normal terms of size {SIZE} listed, {by[0]:,} counted '
           f'({by[1]:,} at size {SIZE - 1}); {nested:,} with a nested call; {len(rows):,} derived, '
           f'{nested - len(rows):,} refused by wordproc.py, most often: {top}')


def check_theorem(rows):
    cases = collections.Counter(r.V.case for r in rows if r.accepted_m)
    ref = [r for r in rows if not r.accepted_m]
    unb = collections.Counter(r.unb for r in ref if r.unb)
    ok = (dict(cases) == {'i': 425, 'ii': 292, 'iii': 25, 'iv': 1294} and len(ref) == 90
          and all(r.headx for r in ref) and unb == {'cycle': 31, 'long': 4})
    report('theorem', ok, f'Theorem M accepts {sum(cases.values()):,}: '
           + ', '.join(f'({k}) {cases[k]:,}' for k in sorted(cases))
           + f'; it refuses {len(ref)}, {sum(r.headx for r in ref)} of them head-X; the runs find '
           f'{sum(unb.values())} of those unbounded, {unb["cycle"]} with a word that reaches itself and '
           f'{unb["long"]} with one past 1,000 letters, for some n <= 5')


def check_readings(rows):
    hx = [r for r in rows if r.headx]
    by = collections.Counter(r.src for r in hx)
    two = [r for r in hx if r.src == 'two taken words']
    shape = collections.Counter((two_words(r.proc), r.V.case if r.accepted_m else 'refused') for r in two)
    ok = (len(hx) == 832 and by == {'one-word': 293, 'reduced': 386, 'P1': 36, "P1'": 21, 'two taken words': 96}
          and shape == {('no rest', 'i'): 78, ('bare', 'ii'): 6, ('both', 'refused'): 12})
    py = by["P1'"]
    report('readings', ok, f'{len(hx)} head-X processes: {by["one-word"]} one-word, {by["reduced"]} reduced by '
           f'Lemma J or Q, {by["P1"]} read as P1 by Lemma Y, {py} as P1 by Lemma Y\' since some letter pushes more '
           f'words than it takes, and {by["two taken words"]} with a letter that '
           f'builds on two taken words; in {shape["no rest", "i"]} no such letter builds on the rest, and Theorem '
           f'M accepts them by (i); in {shape["bare", "ii"]} they push their taken words bare, and it accepts them '
           f'by (ii); in the other {shape["both", "refused"]} such a letter builds letters on a taken word and on '
           f'the rest, and it refuses them')


def check_lemma_y_prime(rows, R=6, cap=5_000):
    """Lemma Y' on the words reached in the processes that it reads, and
    the mutant: Lemma Y (a) for them."""
    procs = [r for r in rows if r.src == "P1'"]
    words, fails, y_failed = 0, [], []
    for r in procs:
        proc = r.proc
        p1 = WP.Process(proc.ys, proc.root, WS.one_word(proc.tpl))
        first = None
        for n in range(1, R + 1):
            seen, todo = set(), list(proc.roots(n))
            while todo and len(seen) < cap:
                W = todo.pop()
                if W in seen:
                    continue
                seen.add(W)
                a, b = proc.children(W)[1], p1.children(W)[1]
                if not subsequence(a, b):
                    fails.append(f'{r.op}: {WP.fmt(W)}')
                if first is None and list(a) != list(b[:len(a)]):
                    first = W
                todo.extend(a)
            words += len(seen)
        if first is not None:
            y_failed.append(r.op)
    refused = [r for r in procs if not r.accepted_m and not r.unb]
    s_closed = [r.op for r in refused if WP.run_operator(r.F)[0].get('invariants', '').startswith('closed at all')]
    only = [r.op for r in refused if r.op not in s_closed]
    ok = (len(procs) == 21 and all(lemma_y_prime(r.proc.tpl) and not lemma_y(r.proc.tpl) for r in procs)
          and not fails and len(refused) == 3 and len(s_closed) == 1 and len(y_failed) == 14
          and set(only) <= set(y_failed))
    report("lemmaY'", ok, f"Lemma Y' in the {len(procs)} processes that it reads: for n <= {R} the children of each "
           f"of the {words:,} words reached in P (at most {cap:,} per tree) form a subsequence of their children in "
           f"P1; Theorem M refuses {len(refused)} of them that the runs do not find unbounded, and Lemma S closes "
           f"{len(s_closed)} of those ({'; '.join(s_closed)}); mutant: Lemma Y (a), the first children of P1 in order, "
           f"fails on a word reached in {len(y_failed)} of the {len(procs)}, among them "
           f"{sum(op in y_failed for op in only)} of the {len(only)} others ({'; '.join(only)})"
           + ('; fails: ' + '; '.join(fails[:3]) if fails else ''))


def two_words(proc):
    """For the letters that build on two taken words: 'both' if one of
    them builds letters on a taken word and on the rest, 'no rest' if none
    builds on the rest, 'bare' if they push their taken words bare."""
    out = set()
    for kd, (s, head, temps) in proc.tpl.items():
        if len({b for _, b in temps} - {'X'}) < 2:
            continue
        taken = any(letters and b != 'X' for letters, b in temps)
        rest = any(letters and b == 'X' for letters, b in temps)
        out.add('both' if taken and rest else 'bare' if not taken else
                'no rest' if not any(b == 'X' for _, b in temps) else 'other')
    return 'both' if 'both' in out else out.pop() if len(out) == 1 else 'mixed'


def check_lemma_v(rows):
    read = [r for r in rows if r.rc is not None]
    good = [r for r in read if not r.unb]
    bad = [r for r in read if r.unb]
    refused_m = [r for r in good if not r.accepted_m]
    src = collections.Counter(r.src for r in refused_m)
    ok = (all(r.accepted_v for r in good) and not any(r.accepted_v for r in bad)
          and len(good) == 705 and len(refused_m) == 47 and len(bad) == 31
          and src == {'one-word': 24, 'reduced': 15, 'P1': 5, "P1'": 3})
    most = max(r.rc.v[1] for r in good)
    report('lemmaV', ok, f'Lemma V on the pair closure, d = 2, accepts {sum(r.accepted_v for r in good)} of the '
           f'{len(good)} read processes that the runs do not find unbounded, the {len(refused_m)} among them that '
           f'Theorem M refuses included (' + ', '.join(f'{v} {k}' for k, v in sorted(src.items()))
           + f'), with at most {most:,} graphs; it refuses '
           f'{sum(not r.accepted_v for r in bad)} of the {len(bad)} unbounded ones that it reads')


def check_left(rows):
    left = [r for r in rows if not r.accepted_m and not r.accepted_v and not r.unb]
    s = [r.op for r in left if r.lemma_s]
    i = [r.op for r in left if r.family]
    unb = [r for r in rows if r.src == 'two taken words' and r.unb]
    s_unb = []
    for r in unb:
        res, _ = WP.run_operator(r.F)
        if res.get('invariants', '').startswith('closed at all'):
            s_unb.append(r.op)
    ok = (len(left) == 8 and all(r.src == 'two taken words' for r in left) and len(s) == 4
          and sorted(i) == sorted(FAMILY) and not set(s) & set(i) and len(unb) == 4 and not s_unb
          and all(r.closed for r in rows if not r.unb))
    report('left', ok, f'{len(left)} processes pass neither Theorem M nor Lemma V, all with a letter that builds '
           f'on two taken words and on the rest; Lemma S closes {len(s)} at every level ({"; ".join(s)}), and '
           f'Lemma I the other {len(i)}; Lemma S closes none of the {len(unb)} unbounded ones of that kind; so '
           f'every derived process that the runs do not find unbounded is closed at every level')


def check_family(rows, K=40, M=40, R=10):
    byop = {r.op: r for r in rows}
    notes, ok = [], True
    for op in FAMILY:
        proc = byop[op].proc
        good, n = family_ok(proc, K, M)
        falls = all(measure(C_) < measure(W) for W in family(K, M) for C_ in stated(W))
        trees = []
        for lev in range(1, R + 1):
            info, _ = proc.explore(proc.roots(lev))
            trees.append(set(info) == at_level(lev) and len(info) == 3 * 2 ** (lev - 1) - 1
                         and list(proc.roots(lev)) == [dv(lev - 1, 1)])
        ok = ok and good and falls and all(trees)
        if not (good and falls and all(trees)):
            notes.append(f'{op}: {n}')
    # mutants
    size = all(measure(C_, 'length') < measure(W, 'length') for W in family(K, M) for C_ in stated(W))
    kgm = all(measure(C_, 'kgm') < measure(W, 'kgm') for W in family(K, M) for C_ in stated(W))
    unb = [r for r in rows if r.src == 'two taken words' and r.unb]
    differ = [r.op for r in unb if not family_ok(r.proc, 3, 3)[0]]
    mut = not size and not kgm and len(differ) == len(unb) == 4
    report('family', ok and mut, f'Lemma I in the {len(FAMILY)} processes: the children of the '
           f'{len(family(K, M)):,} words of the family with k, m <= {K} are as stated, the measure (k, m, g) '
           f'falls along every edge, and for n <= {R} the tree of the root Dv_(n-1) is the family, with '
           f'3 * 2^(n-1) - 1 words ({3 * 2 ** (R - 1) - 1:,} at n = {R}); mutants: the order (k, length) '
           f'{"falls" if size else "fails"} and the order (k, g, m) {"falls" if kgm else "fails"}, and the children are not as stated in {len(differ)} of the '
           f'{len(unb)} unbounded processes with two taken words and the rest'
           + ('; fails: ' + '; '.join(notes) if notes else ''))


def check_reached(rows, R=6, cap=200_000, W=20_000):
    fails, words, edges, nwords = [], 0, 0, 0
    for r in rows:
        if not r.closed:
            continue
        V, proc = r.V, r.proc
        for n in range(1, R + 1):
            try:
                info, _ = proc.explore(proc.roots(n), cap)
            except (NB.Cycle, NB.TooMany, WP.TooLong) as e:
                fails.append(f'{r.op}, n = {n}: {type(e).__name__}')
                break
            words += len(info)
            if r.accepted_m:
                for X, (_, kids) in info.items():
                    if not V.admits(X):
                        fails.append(f'{r.op}, n = {n}: {WP.fmt(X)} has a K behind a letter')
                    for K_ in kids:
                        edges += 1
                        if not V.key(K_) < V.key(X):
                            fails.append(f'{r.op}, n = {n}: {WP.fmt(X)} -> {WP.fmt(K_)}')
        if r.accepted_v and not r.accepted_m:
            Nd = r.rc.Nd
            seen, todo = set(), [Nd.nf(X)[1] for n in range(1, R + 1) for X in r.rc.rootsof(n)]
            while todo and len(seen) < W:
                X = todo.pop()
                if X in seen:
                    continue
                seen.add(X)
                kids = Nd.children(X)
                try:
                    rk = Nd.rank(X)
                    fails += [f'{r.op}: rank does not fall at {RC.wname(X)}' for C_ in kids
                              if Nd.rank(C_) >= rk][:1]
                except RC.Loop as e:
                    fails.append(f'{r.op}: loop {e}')
                todo.extend(C_ for C_ in kids if C_ not in seen)
            nwords += len(seen)
            if todo:
                fails.append(f'{r.op}: more than {W:,} normal words')
    report('reached', not fails, f'{words:,} words in the trees of the {sum(r.closed for r in rows):,} closed '
           f'processes for n <= {R}, none of them capped at {cap:,} words or reaching itself; {edges:,} edges where '
           f'Theorem M accepts, along each of which its key falls; {nwords:,} normal words where only Lemma V '
           f'accepts, along whose edges its rank falls' + ('; fails: ' + '; '.join(fails[:3]) if fails else ''))


def check_need(rows):
    need = [r for r in rows if r.need]
    closed = [r for r in need if r.closed]
    unb = [r for r in need if r.unb]
    ok = len(need) == 1474 and len(closed) == 1446 and len(closed) + len(unb) == len(need)
    report('need', ok, f'need.py gives NEED for {len(need):,} of the {len(rows):,} derived processes; {len(closed):,} '
           f'of them are closed at every level, so Lemma O gives each of their operators infinitely many closed '
           f'fixed classes; the other {len(unb)} are among the unbounded ones')


def listing(rows):
    return [r.line() for r in rows]


def summary(totals, rows):
    total, nested, refusals = totals
    lines = listing(rows)
    return {
        'issue': 188,
        'size': SIZE,
        'closed_normal_terms': total,
        'with_nested_call': nested,
        'derived': len(rows),
        'theorem_m_accepts': sum(r.accepted_m for r in rows),
        'theorem_m_refuses': sum(not r.accepted_m for r in rows),
        'unbounded': sum(bool(r.unb) for r in rows),
        'lemma_v_accepts_of_refused': sum(r.accepted_v and not r.accepted_m for r in rows),
        'p1_by_lemma_y': sum(r.src == 'P1' for r in rows),
        'p1_by_lemma_y_prime': sum(r.src == "P1'" for r in rows),
        'lemma_s': sum(bool(r.lemma_s) for r in rows),
        'lemma_i': sum(bool(r.family) and not r.accepted_m for r in rows),
        'need': sum(r.need for r in rows),
        'need_and_closed': sum(r.need and r.closed for r in rows),
        'listing_lines': len(lines),
        'listing_sha256': hashlib.sha256(('\n'.join(lines) + '\n').encode()).hexdigest(),
        'columns': 'operator, NEED, Theorem M, unbounded, reading, Lemma V, Lemma S or I',
    }


def refused_table(rows):
    return [r.line() for r in rows if not r.accepted_m]


def check_digest(totals, rows):
    want = json.loads((OUT / 'summary.json').read_text(encoding='utf-8'))
    have = summary(totals, rows)
    table = (OUT / 'refused.tsv').read_text(encoding='utf-8').splitlines()
    rows_ok = [ln for ln in table if not ln.startswith('#')] == refused_table(rows)
    diff = sorted(k for k in set(want) | set(have) if want.get(k) != have.get(k))
    report('digest', not diff and rows_ok, f'the counts and the listing SHA-256 {have["listing_sha256"][:16]}… match '
           f'summary.json; refused.tsv lists the {len(refused_table(rows))} that Theorem M refuses'
           + (f'; differ: {diff}' if diff else '') + ('' if rows_ok else '; refused.tsv differs'))


def write(totals, rows):
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / 'summary.json').write_text(json.dumps(summary(totals, rows), indent=2, ensure_ascii=False) + '\n',
                                      encoding='utf-8')
    head = ('# The 90 derived word processes of size 15 that Theorem M refuses (#188, size15words.py).\n'
            '# Columns: operator, NEED, Theorem M, unbounded (cycle or long, n <= 5), reading, Lemma V, '
            'Lemma S or I.\n')
    (OUT / 'refused.tsv').write_text(head + '\n'.join(refused_table(rows)) + '\n', encoding='utf-8')
    print(f'wrote {OUT / "summary.json"} and {OUT / "refused.tsv"}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--reach', type=int, default=6, help='R of the brute force')
    cfg = ap.parse_args()
    t0 = time.time()
    totals, rows = derived_rows()
    if cfg.list:
        for ln in listing(rows):
            print(ln)
        return
    if cfg.write:
        write(totals, rows)
        return
    check_count(totals, rows)
    check_theorem(rows)
    check_readings(rows)
    check_lemma_y_prime(rows)
    check_lemma_v(rows)
    check_left(rows)
    check_family(rows)
    check_reached(rows, cfg.reach)
    check_need(rows)
    check_digest(totals, rows)
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS, {time.time() - t0:.1f}s')
    sys.exit(0 if all(RESULTS) else 1)


if __name__ == '__main__':
    main()
