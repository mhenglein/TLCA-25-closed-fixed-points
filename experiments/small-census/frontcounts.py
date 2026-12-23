#!/usr/bin/env python3
"""Front counts: the closure of normal-folds with the counts that a letter takes (#184).

In the normal reading of notes/normal-folds.md (#183), every letter pushes at
least one entry, in front of the stack. So a letter takes only the front
entry: (0, empty) at the start of a word, and otherwise the entry of the first
rule word left to the letter before it. The closure of normalfold.py gives a
rule word built on a taken word every count of pending K's that any entry can
carry. The *front closure* gives it only the counts that front entries carry.
Its letters L are the letters of a set of words that holds the roots and is
closed under children: the normal words over L (Lemma G of
notes/front-counts.md). So the weight of Theorem L and the check of Lemma Z
need to read only L. With the front closure, Lemma Z accepts both processes of
normal-folds section 5, and it still refuses all 10 unbounded ones.

The checks:
  closure   in each of the 169 processes the front closure lies within the
            closure of normalfold.py; its counts close, or pass the point
            from which no letter changes; the letters of the two processes of
            normal-folds section 5
  invariant Lemma G on every normal word over the letters, with levels <= L
            and length <= M, in all 169: every entry that a letter takes has
            a front count, and every child is a word over the letters
  reached   the trees of the roots for n <= R, at most W words a tree, in all
            169: the normal word of every word reached is over the letters,
            and every entry taken in it has a front count; in the accepted
            processes, the normal form commutes and the rank falls; it also
            counts the front closures whose letters all occur in a word
            reached, and says whether every letter and front count of the
            refused closed process occurs
  check     Lemma Z on the front closure: the verdicts against the labels of
            Theorem M and against normalfold.py, and the count with NEED
  children  Lemma E on every normal word over the letters, with levels <= L
            and length <= M, of the accepted processes
  weight    on the same words the recursion of the weight ends and the rank
            falls along every edge
  sample    S random normal words over the letters, with levels <= 12 and
            length <= 12, of the accepted processes
  cycles    in each of the 10 unbounded processes the recursion of the weight
            meets a call that it is already making, from letters of the front
            closure
  outside   the two words of normal-folds section 5 whose trees are infinite
            are words over the letters of normalfold.py, but not over the
            letters of the front closure
  mutants   three wrong front closures: the counts of the last rule word,
            count 0 alone, and the counts of first rule words built on the
            rest alone; each fails `invariant`, and with count 0 alone Lemma
            Z accepts unbounded processes, in whose trees `reached` finds a
            word outside the mutant's set

Usage:
  python3 frontcounts.py       the checks; L = 3, M = 3, R = 6, W = 3000,
                               S = 3000
  python3 frontcounts.py --process 'λx y z.y (x (x z)) (λu.y)'
                               the front closure of one operator, the verdict
                               of the check, and the size-change graphs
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


NF = _load('normalfold', HERE / 'normalfold.py')
LA = NF.LA
K, Loop, name, words, top = NF.K, NF.Loop, NF.name, NF.words, NF.top
LEVELS, CAP, OTHER, OBSTACLES = NF.LEVELS, NF.CAP, NF.OTHER, NF.OBSTACLES
alphabet, payer_fails, own_descendant = NF.alphabet, NF.payer_fails, NF.own_descendant

# the words of normal-folds section 5 whose trees are infinite
HITS = {OBSTACLES[0]: (('Dv', 2, 1), ('Dv', 0, 2)), OBSTACLES[1]: (('Dv', 1, 1), ('Dv', 0, 2))}

MODES = {'first': 'the counts of the first rule word left to a letter',
         'last': 'the counts of the last rule word left to a letter',
         'zero': 'count 0 alone',
         'rest': 'the counts of first rule words built on the rest alone'}


class Front(NF.Normal):
    """The normal reading of normalfold.py, with the front closure. The mode
    'first' is the front closure; the others are the wrong ones of the
    mutants."""

    def __init__(self, tpl, roots, mode='first'):
        self.fmode = mode
        super().__init__(tpl, roots)

    def _picks(self, j, nrules, on_rest):
        """Whether the j-th rule word left to a letter gives a front entry."""
        return {'first': j == 0, 'last': j == nrules - 1, 'zero': False,
                'rest': j == 0 and on_rest}[self.fmode]

    def _nclosure(self, roots):
        """The normal letters of the front closure, the counts of pending K's
        on front entries, and those on the chains of Lemma E. A count that
        reaches CAP stands for every count, as in normalfold.py."""
        assert self.saturation() < CAP
        kinds = {(x, m) for W in roots for x, m, k in self.nf(W)[1] if k}
        front = {0}
        self.every = False
        while True:
            nk, nfr = set(kinds), set(front)
            for x, m in kinds:
                rule = self.rule(x, m)
                for j, (lead, body, on_rest) in enumerate(rule):
                    for p in ({m} if on_rest else front):
                        for k in LEVELS:
                            q, U = self.put(lead, body, k, (p, ()))
                            if self._picks(j, len(rule), on_rest):
                                nfr.add(min(q, CAP))
                            nk |= {(y, mm) for y, mm, lv in U if lv}
            if max(nfr) >= CAP:
                nfr, self.every = set(range(CAP + 1)), True
            if nk == kinds and nfr == front:
                break
            kinds, front = nk, nfr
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
        return kinds, front, cp

    def has_count(self, c):
        return c in self.pend or (self.every and c >= CAP)

    def reading(self, V):
        """(counts of the entries that the letters of V take, children of V)
        in the normal reading."""
        stack, taken = [], []
        for i, (x, m, k) in enumerate(V):
            R = V[i + 1:]
            if k == 0:
                return taken, [R] + [U for _, U in stack]
            a = stack.pop(0) if stack else (0, ())
            taken.append(a[0])
            stack = [self.put(lead, body, k, (m, R) if on_rest else a)
                     for lead, body, on_rest in self.rule(x, m)] + stack
        return taken, [U for _, U in stack]

    def outside(self, V):
        """None if V is a word over the letters and every entry that a letter
        of V takes has a front count; otherwise what fails."""
        bad = [(x, m) for x, m, k in V if k and (x, m) not in self.kinds]
        if bad:
            return f'letter {name(*bad[0])} is not in the closure'
        taken = self.reading(V)[0]
        bad = [c for c in taken if not self.has_count(c)]
        if bad:
            return f'a letter takes an entry with {bad[0]} pending K\'s'
        return None


def front_of(proc, mode='first'):
    return Front(proc.tpl, NF.root_words(proc), mode)


def processes():
    """(operator, F, process, verdict, label, normal, front) for each of the
    169 one-word head-X processes; normal is the reading of normalfold.py."""
    return [(op, F, proc, V, lab, Nd, front_of(proc)) for op, F, proc, V, lab, Fd, Nd in NF.processes()]


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name_, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name_:9s} {detail}', flush=True)


def check_closure(rows):
    within, smaller, bad = 0, [], []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        ok = (Fr.kinds <= Nd.kinds and (Nd.every or Fr.pend <= Nd.pend)
              and (Fr.every or Fr.cpend <= Fr.pend) and Fr.saturation() < CAP)
        within += ok
        if not ok:
            bad.append(op)
        if Fr.kinds != Nd.kinds or Fr.pend != Nd.pend:
            smaller.append(op)
    sizes = [len(Fr.kinds) for *_, Fr in rows]
    fewer = sum(len(Fr.kinds) < len(Nd.kinds) for *_, Nd, Fr in rows)
    every = sum(Fr.every for *_, Fr in rows)
    every_before = sum(Nd.every for *_, Nd, Fr in rows)
    most = max(max(Fr.pend) for *_, Fr in rows if not Fr.every)
    obst = {op: (sorted(name(*kd) for kd in Fr.kinds), sorted(Fr.pend), sorted(Nd.kinds))
            for op, F, proc, V0, lab, Nd, Fr in rows if op in OBSTACLES}
    two = all(v[0] == ['Dv', 'Gv'] and v[1] == [0] for v in obst.values()) and len(obst) == 2
    ok = within == len(rows) == 169 and two
    report('closure', ok, f'in all {within} processes the front closure lies within the closure of '
           f'normalfold.py; it has {min(sizes)} to {max(sizes)} normal letters, fewer in {fewer} processes, '
           f'and its letters or counts are smaller in {len(smaller)}; the front counts close at most {most} '
           f'in {len(rows) - every}, and in the other {every} (against {every_before} for all entries) they '
           f'reach {CAP} and every count is taken; in the two processes of normal-folds section 5 the letters '
           f'are Dv and Gv, against ' + ' and '.join(str(len(v[2])) for v in obst.values())
           + ' in normalfold.py, and every front count is 0' + (f'; fails: {bad[:3]}' if bad else ''))


def spell(V):
    """A normal word as letters with their levels, such as Dk_2 Dk_2."""
    return ' '.join(name(x, m) + '_' + str(k) for x, m, k in V) or 'the empty word'


def invariant_fails(Fr, L, M):
    """(words, entries taken, the first failure or None) for Lemma G on the
    normal words over the letters of Fr with levels <= L and length <= M."""
    nw = nt = 0
    for V in words(alphabet(Fr, L), M):
        taken, kids = Fr.reading(V)
        nw += 1
        nt += len(taken)
        if kids != Fr.children(V):
            return nw, nt, (V, 'the reading differs from normalfold.py')
        if not all(Fr.has_count(c) for c in taken):
            return nw, nt, (V, f'a letter takes an entry with pending K\'s {taken}')
        for C in kids:
            why = Fr.outside(C)
            if why:
                return nw, nt, (V, f'its child {spell(C)}: {why}')
    return nw, nt, None


def check_invariant(rows, L, M):
    nw = nt = 0
    bad = []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        a, b, hit = invariant_fails(Fr, L, M)
        nw, nt = nw + a, nt + b
        if hit:
            bad.append((op, hit))
    report('invariant', not bad, f'{nw:,} normal words over the letters of the front closure, with levels '
           f'<= {L} and length <= {M}, in the 169 processes: each of the {nt:,} entries that a letter takes '
           f'has a front count, and every child is a word over the letters' + (f'; fails: {bad[:3]}' if bad else ''))


def explore(proc, Fr, n, cap, test):
    """Explore the tree of the roots at level n, at most cap words; test(W,
    kids) returns a failure or None. Returns (words, whole, failures)."""
    seen, todo, bad = set(), list(proc.roots(n)), []
    while todo and len(seen) < cap:
        W = todo.pop()
        if W in seen:
            continue
        seen.add(W)
        kids = proc.children(W)[1]
        why = test(W, kids)
        if why:
            bad.append((n, W, why))
        todo.extend(C for C in kids if C not in seen)
    return len(seen), not todo, bad


def check_reached(rows, R, cap):
    total = full = trees = 0
    whole_acc = trees_acc = 0
    lettered = tight = 0
    other_tight = False
    bad = []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        acc = Fr.verdict[0]
        seen_l, seen_c = set(), set()

        def test(W, kids):
            V = Fr.nf(W)[1]
            letters = {(x, m) for x, m, k in V if k}
            seen_l.update(letters)
            if not letters <= Fr.kinds:
                return f'letter {name(*sorted(letters - Fr.kinds)[0])} is not in the closure'
            taken = Fr.reading(V)[0]
            seen_c.update(taken)
            if not all(Fr.has_count(c) for c in taken):
                return f'a letter takes an entry with pending K\'s {taken}'
            if not acc:
                return None
            try:
                if Fr.children(V) != [Fr.nf(C)[1] for C in kids]:
                    return 'normal form'
                r = Fr.rank(V)
                if any(Fr.rank(Fr.nf(C)[1]) >= r for C in kids):
                    return 'rank'
            except Loop as e:
                return f'loop {e}'
            return None

        for n in range(1, R + 1):
            a, whole, b = explore(proc, Fr, n, cap, test)
            total, full, trees = total + a, full + whole, trees + 1
            if acc:
                whole_acc, trees_acc = whole_acc + whole, trees_acc + 1
            bad += [(op,) + x for x in b][:1]
        if Fr.kinds:
            lettered += 1
            tight += seen_l == Fr.kinds
        if op == OTHER:
            other_tight = seen_l == Fr.kinds and seen_c == Fr.pend
    n_acc = sum(1 for r in rows if r[6].verdict[0])
    report('reached', not bad, f'{total:,} words reached from the roots for n <= {R} in all 169 '
           f'processes, at most {cap:,} a tree: the normal word of each is a word over the letters of the front '
           f'closure, and every entry that a letter takes in it has a front count; in the {n_acc} accepted '
           f'processes the normal form commutes and the rank falls ({whole_acc} of {trees_acc} of their trees '
           f'whole); every letter of the front closure occurs in a word reached in {tight} of the {lettered} '
           f'processes that have letters, and in {OTHER} '
           + ('every letter and every front count occurs' if other_tight else
              'some letter or count does not occur within these bounds')
           + (f'; fails: {bad[:3]}' if bad else ''))


def check_check(rows):
    acc = collections.Counter()
    refused = []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        Fr.verdict = Fr.lemma_z()
        Nd.verdict = Nd.lemma_z()
        if Fr.verdict[0]:
            acc[lab] += 1
        else:
            refused.append((op, lab, Fr.verdict[1]))
    unb = [r for r in refused if r[1] == 'unbounded']
    closed = [r for r in refused if r[1] != 'unbounded']
    by = collections.Counter('(NT)' if '(NT)' in info else 'size-change' if 'size-change' in info else info
                             for _, _, info in unb)
    gained = sorted(op for op, F, proc, V0, lab, Nd, Fr in rows if Fr.verdict[0] and not Nd.verdict[0])
    lost = sorted(op for op, F, proc, V0, lab, Nd, Fr in rows if Nd.verdict[0] and not Fr.verdict[0])
    need = sum(1 for op, F, proc, V0, lab, Nd, Fr in rows if Fr.verdict[0] and LA.NEED.certificate(F))
    need_gained = [op for op, F, proc, V0, lab, Nd, Fr in rows if op in gained and LA.NEED.certificate(F)]
    graphs = max(Fr.verdict[1] for *_, Fr in rows if Fr.verdict[0])
    ok = (dict(acc) == {'i': 81, 'ii': 63, 'iii': 8, 'other': 6} and len(unb) == 10
          and [op for op, _, _ in closed] == [OTHER] and gained == sorted(OBSTACLES) and not lost)
    report('check', ok, f'Lemma Z on the front closure accepts {sum(acc.values())} of 169: '
           + ', '.join(f'{k} {acc[k]}' for k in ('i', 'ii', 'iii', 'other'))
           + f', {need} of them with NEED, with at most {graphs} size-change graphs in a closure; against '
           f'normalfold.py it newly accepts ' + ' and '.join(gained)
           + f' ({len(need_gained)} of them with NEED), and loses none; it refuses the {len(unb)} unbounded ones ('
           + ', '.join(f'{v} by {k}' for k, v in sorted(by.items())) + ') and '
           + '; '.join(f'{op} ({lab}, {info.split(":")[0]})' for op, lab, info in closed))


def accepted(rows):
    return [r for r in rows if r[6].verdict[0]]


def check_children_weight(rows, L, M):
    nw = ne = 0
    bad_e, bad_w = [], []
    for op, F, proc, V0, lab, Nd, Fr in accepted(rows):
        for V in words(alphabet(Fr, L), M):
            kids = Fr.children(V)
            nw += 1
            bad_e += [(op, b) for b in payer_fails(Fr, V, kids)][:1]
            try:
                r = Fr.rank(V)
                for C in kids:
                    ne += 1
                    if Fr.rank(C) >= r:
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


def check_sample(rows, S, seed=184):
    rng = random.Random(seed)
    acc = [r for r in accepted(rows) if r[6].kinds]
    bad = []
    ne = 0
    for t in range(S):
        op, F, proc, V0, lab, Nd, Fr = acc[t % len(acc)]
        letters = sorted(Fr.kinds)
        V = []
        for _ in range(rng.randint(1, 12)):
            x, m = rng.choice(letters)
            k = rng.randint(0, 12) if rng.random() < 0.15 else rng.randint(1, 12)
            V.append((x, 0 if k == 0 else m, k))
        V = tuple(V)
        kids = Fr.children(V)
        bad += [(op, b) for b in payer_fails(Fr, V, kids)][:1]
        if any(Fr.outside(C) for C in kids):
            bad.append((op, V, 'a child outside the front closure'))
        try:
            r = Fr.rank(V)
            for C in kids:
                ne += 1
                if Fr.rank(C) >= r:
                    bad.append((op, V, C))
        except Loop as e:
            bad.append((op, V, f'loop {e}'))
    report('sample', not bad, f'{S:,} random normal words over the letters of the front closure, with levels '
           f'<= 12 and length <= 12, seed {seed}: the children are words over the letters, Lemma E holds and '
           f'the rank falls along all {ne:,} edges' + (f'; fails: {bad[:3]}' if bad else ''))


def check_cycles(rows):
    found, missing = [], []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        if lab != 'unbounded':
            continue
        hit = None
        letters = alphabet(Fr, 3)
        for y in letters:
            if y[2] == 0:
                continue
            for s in [()] + [(z,) for z in letters if z[2]]:
                Fr.memo, Fr.active, Fr.calls = {}, set(), 0
                try:
                    Fr.w(y, Fr.front(s))
                except Loop as e:
                    if isinstance(e.args[0], tuple):
                        hit = (op, y, s)
                        break
            if hit:
                break
        (found if hit else missing).append(hit or op)
    report('cycles', len(found) == 10 and not missing,
           f'the recursion of the weight meets a call that it is already making in {len(found)} of the 10 '
           f'unbounded processes, from a letter of the front closure at level <= 3 and the letter after it'
           + (f'; none found in {missing}' if missing else ''))


def check_outside(rows):
    out, bad = [], []
    for op, F, proc, V0, lab, Nd, Fr in rows:
        if op not in HITS:
            continue
        V = HITS[op]
        in_nd = all((x, m) in Nd.kinds for x, m, k in V if k)
        why = Fr.outside(V)
        inf = own_descendant(Nd, V, 300)
        if not (in_nd and why and inf):
            bad.append((op, in_nd, why, inf))
        out.append(f'{op}: {" ".join(name(x, m) + "_" + str(k) for x, m, k in V)} ({why})')
    report('outside', len(out) == 2 and not bad, 'each of the two words of normal-folds section 5 is a proper '
           'descendant of itself, and a word over the letters of normalfold.py, but not over the letters of '
           'the front closure: ' + '; '.join(out) + (f'; fails: {bad}' if bad else ''))


def check_mutants(rows, L, M, R, cap):
    found, ok = [], True
    for mode in ('last', 'zero', 'rest'):
        hits, unb = [], []
        for op, F, proc, V0, lab, Nd, Fr in rows:
            Fm = front_of(proc, mode)
            hit = invariant_fails(Fm, L, M)[2]
            if hit:
                hits.append((op, hit))
            if lab == 'unbounded' and Fm.lemma_z()[0]:
                unb.append((op, proc, Fm))
        line = f'the closure with {MODES[mode]} fails `invariant` in {len(hits)} processes'
        if hits:
            op, (V, why) = hits[0]
            line += f', first {op} at {spell(V)} ({why})'
        ok = ok and bool(hits)
        if unb:
            shown = []
            for op, proc, Fm in unb:
                b = []
                for n in range(1, R + 1):
                    b = explore(proc, Fm, n, cap, lambda W, kids: Fm.outside(Fm.nf(W)[1]))[2]
                    if b:
                        break
                ok = ok and bool(b)
                shown.append(f'{op}' + (f', in whose tree at n = {b[0][0]} {b[0][2]}' if b else
                                        ', in whose trees no word outside the set was found'))
            line += f'; with it Lemma Z accepts {len(unb)} unbounded processes: ' + '; '.join(shown)
        found.append(line)
    zero = [l for l in found if MODES['zero'] in l]
    ok = ok and bool(zero) and 'accepts' in zero[0]
    report('mutants', ok, '; '.join(found))


# ---------------------------------------------------------- one operator

def show(op):
    F = LA.T.parse(op)
    proc = LA.WP.derive(F)
    if not LA.one_word(proc):
        print(f'{op}: not every letter takes one word with head X')
        return
    Fr = front_of(proc)
    Nd = NF.normal_of(proc)
    print(op)
    print('  rules', proc.tpl)
    print('  normal letters of normalfold.py', sorted(name(*kd) for kd in Nd.kinds),
          'counts on entries', sorted(Nd.pend))
    for x, m in sorted(Fr.kinds):
        out = []
        for j, (lead, body, on) in enumerate(Fr.rule(x, m)):
            ps = [m] if on else sorted(Fr.pend)
            forms = sorted({(p, k, (lambda c, L: (c, tuple(L)))(*Fr.abody(body, p, k)))
                            for p in ps for k in LEVELS}, key=lambda t: (t[0], t[1]))
            out.append(('rest' if on else 'taken',
                        [(f'p={p}' if not on else '', f'level {"1" if k == 1 else ">=2"}', c + lead,
                          ' '.join(name(y, mm) + ('(stop)' if s else f'{st:+d}') for y, mm, st, s in L))
                         for p, k, (c, L) in forms]))
        print(f'  {name(x, m):6s} {"restart " if Fr.restart(x, m) else "extender"}', out)
    print('  front counts', sorted(Fr.pend), 'on chains', sorted(Fr.cpend))
    ok, info = Fr.lemma_z()
    print('  Lemma Z on the front closure:', f'accepts, {info} size-change graphs in the closure' if ok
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
    ap.add_argument('--sample', type=int, default=3000, help='S')
    ap.add_argument('--process', metavar='OPERATOR')
    cfg = ap.parse_args()
    if cfg.process:
        show(cfg.process)
        return 0
    t0 = time.time()
    rows = processes()
    check_closure(rows)
    check_invariant(rows, cfg.levels, cfg.length)
    check_check(rows)
    check_reached(rows, cfg.reach, cfg.words)
    check_children_weight(rows, cfg.levels, cfg.length)
    check_sample(rows, cfg.sample)
    check_cycles(rows)
    check_outside(rows)
    check_mutants(rows, cfg.levels, cfg.length, cfg.reach, cfg.words)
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
