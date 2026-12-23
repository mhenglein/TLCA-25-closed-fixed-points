#!/usr/bin/env python3
"""Several words: letters that take several words, reduced to one-word letters (#185).

wordcorpus.py derives 269 word processes in which every head is X and some
letter takes a number of words other than one. Issue #185 asks whether the
check of #184 (notes/front-counts.md) covers them. notes/several-words.md
answers in part, by a reduction (Lemma J). A letter at level >= 1 that takes
j >= 1 words and builds only on its last one acts on the stack exactly like
j - 1 K's followed by a letter that takes one word. A letter that takes no
word acts like a one-word letter that pushes back the word it takes, up to
empty words at the end of the stack. At level 0 a letter is a stop and takes
nothing, so the K's go only before letters at level >= 1. When no letter
pushes more words than it takes, the stack never holds more words than the
most rule words of a letter (Lemma Q). Then a letter that builds only on its
i-th word, with that bound at most i + 1, reduces in the same way with i K's.
These reductions turn 221 of the 269 processes into one-word head-X
processes. The front closure of #184 reads them unchanged, except that a
rule word puts its K's only before letters at level >= 1. Lemma Z accepts 211
of the 221: 210 of the 215 that Theorem M closes, and
λx y z u.y y (x (x (λv.z))). It refuses the 3 unbounded processes among them.
In the other 48 a letter builds on two taken words (24), or on an earlier
word while the stack can hold two (24). No operator is newly settled. The
script imports frontcounts.py, and through it the scripts it loads, all
unchanged.

The checks:
  scope     the 269 processes by the numbers of words that their letters take
            and by their verdict; every step is -1 or 0; how many reduce, how
            many need Lemma Q, and why the others do not
  reduce    Lemma J on every word with levels <= L and length <= M of the 221
            reduced processes: the normal reading of the image of a word has,
            in order, the images of its children, then only empty words; in
            the 32 that use Lemma Q the stack before a letter that builds on
            an earlier word never holds more words than the lemma allows
  invariant Lemma G of notes/front-counts.md on every normal word over the
            letters of the front closure of each reduced process, with levels
            <= L and length <= M
  check     Lemma Z on the front closure of the reduced processes: the
            verdicts against the labels of Theorem M, by the numbers of
            words, and the count with NEED
  reached   the trees of the roots for n <= R, at most W words a tree, in the
            221: Lemma J and Lemma G on every word reached; in the accepted
            processes the rank of the reduced reading falls along every edge
  children  Lemma E on the normal words of `invariant` in the accepted
            processes
  weight    on the same words the recursion of the weight ends and the rank
            falls along every edge
  sample    S random normal words over the letters, with levels <= 12 and
            length <= 12, of the accepted processes
  cycles    in the 3 unbounded reduced processes the recursion of the weight
            meets a call that it is already making
  mutants   four wrong reductions fail `reduce` on words with levels <= 2:
            K's before stops too; a letter that takes no word read as one
            that drops the word it takes; the reduction of a letter that
            builds on an earlier word without the bound of Lemma Q; and such
            a letter given the K's of its last word

Usage:
  python3 severalwords.py      the checks; L = 3, M = 3, R = 6, W = 3000,
                               S = 3000
  python3 severalwords.py --process 'λx y z u.y (x (x u))'
                               the reduction of one operator, the front
                               closure of the reduced process, the verdict of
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


FC = _load('frontcounts', HERE / 'frontcounts.py')
NF, LA = FC.NF, FC.LA
WCo = LA.WCo
K, Loop, name, words, top = FC.K, FC.Loop, FC.name, FC.words, FC.top
LEVELS = FC.LEVELS
alphabet, payer_fails, spell, invariant_fails = FC.alphabet, FC.payer_fails, FC.spell, FC.invariant_fails

L1 = 'λx y z u.y y (x (x (λv.z)))'
L2 = 'λx y z u.y (λv.y) (x (x z))'
MUTANTS = {'always': "K's before stops too",
           'drop': 'a letter that takes no word read as one that drops the word it takes',
           'nobound': 'a letter that builds on an earlier word reduced without the bound of Lemma Q',
           'lastk': "a letter that builds on an earlier word given the K's of its last word"}


# ------------------------------------------------------- Lemmas J and Q

def several(proc):
    """Every head is X and some letter takes a number of words other than one."""
    vals = [v for x, v in proc.tpl.items() if x != K]
    return all(hd == 'X' for s, hd, _ in vals) and any(s != 1 for s, hd, _ in vals)


def word_counts(proc):
    """The numbers of words that the letters take, K's 1 included."""
    return tuple(sorted({s for s, hd, _ in proc.tpl.values()}))


def bound(tpl):
    """Lemma Q: if no letter pushes more words than it takes, the most rule
    words of a letter bounds the stack before every letter; otherwise None."""
    vals = [v for x, v in tpl.items() if x != K]
    if any(len(r) > s for s, hd, r in vals):
        return None
    return max(len(r) for s, hd, r in vals)


def plan(tpl, mode='exact'):
    """(reduced process, ins, how, why). ins[x] K's go before each letter x at
    level >= 1; how[x] says how x reduces: 'one', 'none' (takes no word),
    'last' (builds on its last word or on none) or 'bound' (Lemma Q). If the
    process does not reduce, the reduced process is None and why says why.
    The modes other than 'exact' are the wrong reductions of the mutants."""
    H = bound(tpl)
    red, ins, how, whys = {K: tpl[K]}, {}, {}, []
    for x, (s, hd, rules) in sorted(tpl.items()):
        if x == K:
            continue
        on = sorted({b for letters, b in rules if b != 'X'})
        if s == 0:
            extra = () if mode == 'drop' else (((), 0),)
            red[x], ins[x], how[x] = (1, 'X', tuple(rules) + extra), 0, 'none'
            continue
        if len(on) > 1:
            whys.append(('several', x, tuple(on)))
            continue
        i = on[0] if on else s - 1
        if i < s - 1:
            if mode != 'nobound' and (H is None or H > i + 1):
                whys.append(('earlier', x, i, s, H))
                continue
            how[x] = 'bound'
            if mode == 'lastk':
                i = s - 1
        else:
            how[x] = 'one' if s == 1 else 'last'
        red[x] = (1, 'X', tuple((letters, 'X' if b == 'X' else 0) for letters, b in rules))
        ins[x] = i
    if whys:
        whys.sort(key=lambda w: w[0] != 'several')
        return None, ins, how, whys[0]
    return red, ins, how, None


def phi(W, ins, always=False):
    """The image of a word: ins[x] K's before each letter x at level >= 1, and
    in the mutant before stops too."""
    out = []
    for kd, k in W:
        c = ins.get(kd, 0) if kd != K else 0
        if c and (k or always):
            out.extend([(K, None)] * c)
        out.append((kd, k))
    return tuple(out)


def heights(tpl, W):
    """(letter, words on the stack before it) for each letter of W that the
    reading reaches, stops left out."""
    h, out = 0, []
    for kd, k in W:
        if kd != K and k == 0:
            break
        out.append((kd, h))
        s, hd, rules = tpl[kd]
        h = max(h, s) - s + len(rules)
    return out


class Reduced(FC.Front):
    """The normal reading of the reduced process with the front closure of
    frontcounts.py. A rule word built at level k puts ins[x] K's before each
    of its letters x that it puts at a level >= 1; the rest is unchanged."""

    def __init__(self, red, ins, roots, always=False, fmode='first'):
        self.ins, self.always = ins, always
        super().__init__(red, roots, fmode)

    def put(self, lead, body, k, base):
        if body:
            b = [list(z) for z in body]
            for i, (x, st, m) in enumerate(body):
                c = self.ins.get(x, 0)
                if c and (k + st >= 1 or self.always):
                    if i == 0:
                        lead += c
                    else:
                        b[i - 1][2] += c
            body = tuple(tuple(z) for z in b)
        return super().put(lead, body, k, base)


def reduced_of(proc, mode='exact'):
    """(the reduced reading or None, (ins, how, why))."""
    red, ins, how, why = plan(proc.tpl, mode)
    if red is None:
        return None, (ins, how, why)
    always = mode == 'always'
    roots = [phi(W, ins, always) for W in NF.root_words(proc)]
    return Reduced(red, ins, roots, always), (ins, how, why)


def processes():
    """(operator, F, process, verdict, label, (ins, how, why), reduced) for
    each of the 269 processes; label is the case of Theorem M, 'unbounded' or
    'other' (closed by other means); reduced is None if it does not reduce."""
    out = []
    for n, op, F, proc, V in WCo.corpus():
        if not several(proc):
            continue
        if not V.why:
            lab = V.case
        elif WCo.unbounded(proc):
            lab = 'unbounded'
        else:
            lab = 'other'
        Rd, pl = reduced_of(proc)
        out.append((op, F, proc, V, lab, pl, Rd))
    return out


def status(lab):
    return lab if lab in ('unbounded', 'other') else 'closed'


def reduced(rows):
    return [r for r in rows if r[6] is not None]


def accepted(rows):
    return [r for r in reduced(rows) if r[6].verdict[0]]


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:9s} {detail}', flush=True)


def check_scope(rows):
    by = collections.Counter((word_counts(proc), status(lab)) for op, F, proc, V, lab, pl, Rd in rows)
    steps = {st for op, F, proc, *_ in rows for x, (s, hd, r) in proc.tpl.items()
             for letters, b in r for y, st in letters if st is not None}
    red = reduced(rows)
    hows = collections.Counter(h for r in red for h in r[5][1].values())
    withq = [r for r in red if 'bound' in r[5][1].values()]
    lifted = [r for r in red if 'none' in r[5][1].values()]
    why = collections.Counter(r[5][2][0] for r in rows if r[6] is None)
    out = collections.Counter((r[5][2][0], status(r[4])) for r in rows if r[6] is None)
    red_by = collections.Counter(status(r[4]) for r in red)
    l2 = [r[5][2] for r in rows if r[0] == L2]
    ok = (len(rows) == 269 and steps <= {-1, 0} and len(red) == 221 and len(withq) == 32
          and why == {'several': 24, 'earlier': 24} and red_by == {'closed': 215, 'other': 3, 'unbounded': 3})
    classes = '; '.join(f'{"(" + ",".join(map(str, c)) + ")"} ' + ', '.join(f'{v} {s}' for (c2, s), v in sorted(by.items())
                                                                          if c2 == c)
                        for c in sorted({c for c, s in by}))
    report('scope', ok, f'{len(rows)} processes in which every head is X and some letter takes a number of words '
           f'other than one, by the numbers of words that their letters take: {classes}; every step is -1 or 0; '
           f'{len(red)} reduce ({red_by["closed"]} closed by Theorem M, {red_by["other"]} others, '
           f'{red_by["unbounded"]} unbounded): {len(lifted)} have letters that take no word, {len(withq)} need '
           f'Lemma Q, and their letters reduce as ' + ', '.join(f'{k} {v}' for k, v in sorted(hows.items()))
           + f'; the other {len(rows) - len(red)} do not: ' + ', '.join(f'{k} {v}' for k, v in sorted(why.items()))
           + ' (' + ', '.join(f'{k} {s} {v}' for (k, s), v in sorted(out.items())) + f'), {L2} as {l2[0] if l2 else "?"}')


def lemma_j_fails(proc, Rd, ins, how, L, M, always=False, lemma_q=True):
    """(words, children, words with empty words added, the largest stack
    before a letter of Lemma Q, the first failure or None) for Lemma J on the
    words with levels <= L and length <= M."""
    alpha = [(x, k) for x in sorted(proc.tpl) if x != K for k in range(L + 1)] + [(K, None)]
    tied = {x for x, h in how.items() if h == 'bound'}
    nw = nc = ne = high = 0
    for W in words(alpha, M):
        nw += 1
        kids = proc.children(W)[1]
        nc += len(kids)
        got = Rd.reading(Rd.nf(phi(W, ins, always))[1])[1]
        want = [Rd.nf(phi(C, ins, always))[1] for C in kids]
        if got[:len(want)] != want or any(got[len(want):]):
            return nw, nc, ne, high, (W, 'the reduced reading differs')
        ne += len(got) > len(want)
        if lemma_q and tied:
            for x, h in heights(proc.tpl, W):
                if x in tied:
                    high = max(high, h)
                    if h > ins[x] + 1:
                        return nw, nc, ne, high, (W, f'{h} words on the stack before {x}')
    return nw, nc, ne, high, None


def check_reduce(rows, L, M):
    nw = nc = ne = 0
    highs, bad = collections.Counter(), []
    for op, F, proc, V0, lab, (ins, how, why), Rd in reduced(rows):
        a, b, c, high, hit = lemma_j_fails(proc, Rd, ins, how, L, M)
        nw, nc, ne = nw + a, nc + b, ne + c
        if 'bound' in how.values():
            highs[(high, bound(proc.tpl))] += 1
        if hit:
            bad.append((op, hit))
    report('reduce', not bad, f'{nw:,} words with levels <= {L} and length <= {M} in the 221 reduced processes: '
           f'the normal reading of the image of each has the images of its {nc:,} children in order, then only '
           f'empty words, which it adds to {ne:,} words; in the 32 that use Lemma Q the stack before a letter '
           f'that builds on an earlier word holds at most ' + ', '.join(f'{h} words with bound {H} ({v})'
                                                                       for (h, H), v in sorted(highs.items()))
           + (f'; fails: {bad[:3]}' if bad else ''))


def check_invariant(rows, L, M):
    nw = nt = 0
    bad = []
    for op, F, proc, V0, lab, pl, Rd in reduced(rows):
        a, b, hit = invariant_fails(Rd, L, M)
        nw, nt = nw + a, nt + b
        if hit:
            bad.append((op, hit))
    report('invariant', not bad, f'{nw:,} normal words over the letters of the front closure, with levels '
           f'<= {L} and length <= {M}, in the 221 reduced processes: each of the {nt:,} entries that a letter '
           f'takes has a front count, and every child is a word over the letters' + (f'; fails: {bad[:3]}' if bad else ''))


def check_check(rows):
    acc, refused = collections.Counter(), []
    by_counts = collections.Counter()
    for op, F, proc, V0, lab, pl, Rd in reduced(rows):
        Rd.verdict = Rd.lemma_z()
        if Rd.verdict[0]:
            acc[lab] += 1
            by_counts[word_counts(proc)] += 1
        else:
            refused.append((op, lab, Rd.verdict[1]))
    unb = [r for r in refused if r[1] == 'unbounded']
    rest = [r for r in refused if r[1] != 'unbounded']
    need = sum(1 for op, F, proc, V0, lab, pl, Rd in accepted(rows) if LA.NEED.certificate(F))
    need_all = sum(1 for op, F, proc, V0, lab, pl, Rd in reduced(rows) if LA.NEED.certificate(F))
    by_q = sum(1 for r in accepted(rows) if 'bound' in r[5][1].values())
    graphs = max(Rd.verdict[1] for *_, Rd in accepted(rows))
    closed_acc = sum(v for k, v in acc.items() if k != 'other')
    other_acc = [op for op, F, proc, V0, lab, pl, Rd in accepted(rows) if lab == 'other']
    ok = (closed_acc == 210 and other_acc == [L1] and len(unb) == 3
          and collections.Counter(status(lab) for _, lab, _ in rest) == {'closed': 5, 'other': 2})
    report('check', ok, f'Lemma Z on the front closure of the reduced processes accepts {sum(acc.values())} of 221: '
           + ', '.join(f'({k}) {acc[k]}' for k in sorted(acc) if k != 'other')
           + f' of Theorem M, and {" and ".join(other_acc)}; {need} of them with NEED (of {need_all} reduced), '
           f'{by_q} by Lemma Q, at most {graphs} size-change graphs in a closure; by the numbers of words '
           + ', '.join(f'({",".join(map(str, c))}) {v}' for c, v in sorted(by_counts.items()))
           + f'; it refuses the {len(unb)} unbounded ones ('
           + '; '.join(f'{op}, {str(info).split(":")[0]}' for op, lab, info in unb) + ') and '
           + '; '.join(f'{op} ({status(lab)}, {str(info).split(":")[0]})' for op, lab, info in rest))


def check_reached(rows, R, cap):
    total = whole_acc = trees_acc = 0
    bad = []
    for op, F, proc, V0, lab, (ins, how, why), Rd in reduced(rows):
        acc = Rd.verdict[0]

        def test(W, kids):
            V = Rd.nf(phi(W, ins))[1]
            out = Rd.outside(V)
            if out:
                return out
            got = Rd.reading(V)[1]
            want = [Rd.nf(phi(C, ins))[1] for C in kids]
            if got[:len(want)] != want or any(got[len(want):]):
                return 'Lemma J'
            if not acc:
                return None
            try:
                r = Rd.rank(V)
                if any(Rd.rank(U) >= r for U in got):
                    return 'rank'
            except Loop as e:
                return f'loop {e}'
            return None

        for n in range(1, R + 1):
            a, whole, b = FC.explore(proc, Rd, n, cap, test)
            total += a
            if acc:
                whole_acc, trees_acc = whole_acc + whole, trees_acc + 1
            bad += [(op,) + x for x in b][:1]
    report('reached', not bad, f'{total:,} words reached from the roots for n <= {R} in the 221 reduced '
           f'processes, at most {cap:,} a tree: Lemma J holds at each, and the normal word of its image is a word '
           f'over the letters of the front closure in which every entry taken has a front count; in the '
           f'{len(accepted(rows))} accepted processes the rank falls along every edge ({whole_acc} of {trees_acc} '
           f'of their trees whole)' + (f'; fails: {bad[:3]}' if bad else ''))


def check_children_weight(rows, L, M):
    nw = ne = 0
    bad_e, bad_w = [], []
    for op, F, proc, V0, lab, pl, Rd in accepted(rows):
        for V in words(alphabet(Rd, L), M):
            kids = Rd.children(V)
            nw += 1
            bad_e += [(op, b) for b in payer_fails(Rd, V, kids)][:1]
            try:
                r = Rd.rank(V)
                for C in kids:
                    ne += 1
                    if Rd.rank(C) >= r:
                        bad_w.append((op, V, C))
            except Loop as e:
                bad_w.append((op, V, f'loop {e}'))
    n_acc = len(accepted(rows))
    report('children', not bad_e, f'{nw:,} normal words over the letters of the front closure, with levels '
           f'<= {L} and length <= {M}, in the {n_acc} accepted processes: each letter pays exactly for its own '
           f'prefixes on its rest; the other children are the rest after a stop or have a lower top level'
           + (f'; fails: {bad_e[:3]}' if bad_e else ''))
    report('weight', not bad_w, f'on the same words the recursion ends and the rank falls along all '
           f'{ne:,} edges' + (f'; fails: {bad_w[:3]}' if bad_w else ''))


def check_sample(rows, S, seed=185):
    rng = random.Random(seed)
    acc = [r for r in accepted(rows) if r[6].kinds]
    bad = []
    ne = 0
    for t in range(S):
        op, F, proc, V0, lab, pl, Rd = acc[t % len(acc)]
        letters = sorted(Rd.kinds)
        V = []
        for _ in range(rng.randint(1, 12)):
            x, m = rng.choice(letters)
            k = rng.randint(0, 12) if rng.random() < 0.15 else rng.randint(1, 12)
            V.append((x, 0 if k == 0 else m, k))
        V = tuple(V)
        kids = Rd.children(V)
        bad += [(op, b) for b in payer_fails(Rd, V, kids)][:1]
        if any(Rd.outside(C) for C in kids):
            bad.append((op, V, 'a child outside the front closure'))
        try:
            r = Rd.rank(V)
            for C in kids:
                ne += 1
                if Rd.rank(C) >= r:
                    bad.append((op, V, C))
        except Loop as e:
            bad.append((op, V, f'loop {e}'))
    report('sample', not bad, f'{S:,} random normal words over the letters of the front closure, with levels '
           f'<= 12 and length <= 12, seed {seed}, in the {len(acc)} accepted processes that have letters: the '
           f'children are words over the letters, Lemma E holds and the rank falls along all {ne:,} edges'
           + (f'; fails: {bad[:3]}' if bad else ''))


def check_cycles(rows):
    found, missing = [], []
    for op, F, proc, V0, lab, pl, Rd in reduced(rows):
        if lab != 'unbounded':
            continue
        hit = None
        letters = alphabet(Rd, 3)
        for y in letters:
            if y[2] == 0:
                continue
            for s in [()] + [(z,) for z in letters if z[2]]:
                Rd.memo, Rd.active, Rd.calls = {}, set(), 0
                try:
                    Rd.w(y, Rd.front(s))
                except Loop as e:
                    if isinstance(e.args[0], tuple):
                        hit = (op, spell((y,)), spell(s))
                        break
            if hit:
                break
        (found if hit else missing).append(hit or op)
    report('cycles', len(found) == 3 and not missing,
           f'the recursion of the weight meets a call that it is already making in {len(found)} of the 3 '
           f'unbounded reduced processes, from a letter of the front closure at level <= 3 and the letter after '
           f'it: ' + '; '.join(f'{op} at w({y} | {s})' for op, y, s in found)
           + (f'; none found in {missing}' if missing else ''))


def differs(mode, pl):
    ins, how, why = pl
    if mode == 'always':
        return any(ins.values())
    if mode == 'drop':
        return 'none' in how.values()
    if mode == 'lastk':
        return 'bound' in how.values()
    return why is not None and why[0] == 'earlier'


def check_mutants(rows, M):
    lines, ok = [], True
    for mode, what in MUTANTS.items():
        hits, tried = [], 0
        for op, F, proc, V0, lab, pl, Rd in rows:
            if not differs(mode, pl):
                continue
            Rm, (ins, how, why) = reduced_of(proc, mode)
            if Rm is None:
                continue
            tried += 1
            hit = lemma_j_fails(proc, Rm, ins, how, 2, M, always=mode == 'always', lemma_q=False)[4]
            if hit:
                hits.append((op, hit))
        line = f'{what}: fails in {len(hits)} of the {tried} processes where it differs'
        if hits:
            op, (W, why) = hits[0]
            line += f', first {op} at ' + ' '.join(kd if k is None else f'{kd}_{k}' for kd, k in W)
        ok = ok and bool(hits)
        lines.append(line)
    report('mutants', ok, '; '.join(lines))


# ---------------------------------------------------------- one operator

def show(op):
    F = LA.T.parse(op)
    proc = LA.WP.derive(F)
    if not several(proc):
        print(f'{op}: not a process in which every head is X and some letter takes several words or none')
        return
    Rd, (ins, how, why) = reduced_of(proc)
    print(op)
    print('  rules', proc.tpl)
    print('  numbers of words', word_counts(proc), 'bound of Lemma Q', bound(proc.tpl))
    for x in sorted(how):
        print(f'  {x}: takes {proc.tpl[x][0]}, reduces as {how[x]}, {ins.get(x, 0)} K\'s before it at level >= 1')
    if Rd is None:
        print('  does not reduce:', why)
        return
    print('  reduced rules', Rd.tpl)
    for x, m in sorted(Rd.kinds):
        out = []
        for j, (lead, body, on) in enumerate(Rd.rule(x, m)):
            ps = [m] if on else sorted(Rd.pend)
            forms = sorted({(p, k, (lambda c, L: (c, tuple(L)))(*Rd.abody(body, p, k)))
                            for p in ps for k in LEVELS}, key=lambda t: (t[0], t[1]))
            out.append(('rest' if on else 'taken',
                        [(f'p={p}' if not on else '', f'level {"1" if k == 1 else ">=2"}', c + lead,
                          ' '.join(name(y, mm) + ('(stop)' if s else f'{st:+d}') for y, mm, st, s in L))
                         for p, k, (c, L) in forms]))
        print(f'  {name(x, m):6s} {"restart " if Rd.restart(x, m) else "extender"}', out)
    print('  front counts', sorted(Rd.pend), 'on chains', sorted(Rd.cpend))
    ok, info = Rd.lemma_z()
    print('  Lemma Z on the front closure:', f'accepts, {info} size-change graphs in the closure' if ok
          else f'refuses: {info}')
    if ok or 'size-change' in str(info):
        for src, dst, G in sorted(set(Rd.edges(sorted(Rd.kinds))), key=str):
            arcs = ', '.join(f'{i}{">" if st else ">="}{j}\'' for i, j, st in sorted(G))
            print(f'    {LA.state_name(src)} -> {LA.state_name(dst)}: {arcs or "no arc"}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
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
    check_reduce(rows, cfg.levels, cfg.length)
    check_invariant(rows, cfg.levels, cfg.length)
    check_check(rows)
    check_reached(rows, cfg.reach, cfg.words)
    check_children_weight(rows, cfg.levels, cfg.length)
    check_sample(rows, cfg.sample)
    check_cycles(rows)
    check_mutants(rows, cfg.length)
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
