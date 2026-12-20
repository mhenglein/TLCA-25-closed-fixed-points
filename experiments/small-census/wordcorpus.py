#!/usr/bin/env python3
"""WORDCORPUS, Theorem M over every derived word process (#178).

notes/word-processes.md derives a word process from each closed normal
operator with a nested call x (x S) (wordproc.py, #167). Through size 14 there
are 1,034. Theorem M of notes/letter-multisets.md closes a process at every
level from its rules alone, but refuses every process whose heads move. This
script adds a fourth case for them, applies the conditions to every derived
process, and checks the result. It imports wordmultisets.py, and through it
wordweights.py, wordchains.py, wordlevels.py and wordproc.py, unchanged
(notes/derived-corpus.md).

Lemma H. Let every head move into an argument, and let every letter other
than K of every rule word lie below its maker, as in Theorem M: at step -1,
or at step 0 with a kind ranked below the maker's. Then every child of every
word lies below it in the multiset order of Theorem M. Each K at the front of
a word takes a fresh word and builds nothing. At the first other letter, a
stop leaves the rest of the word as the only child. Any other letter takes
fresh words, its head is one of them, and the reading ends there. So each
child is one of its rule words, the letters followed by the rest of the word
(a word built on the rest) or by nothing (one built on an argument).

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  corpus   the derived processes through size 14, enumerated again from
           census.normals: 1,034, 704 of them with NEED; the conditions
           accept 1,006, (i) 212, (ii) 182, (iii) 16 and (iv) 596; the 28
           refused are the 17 whose tree for some n <= 5 has a word that
           reaches itself or grows past 1,000 letters, the 2 that Lemma S
           closes, the 4 chain processes of passing-processes, the 2 that
           #177 leaves, and the 3 below with NEED
  reached  for every process accepted and n <= 8, every edge of the tree of
           words falls, so no word there reaches itself
  heads    for every process of (iv) and every word at levels <= 3 and
           length <= 4, the children are those of Lemma H, and each lies
           below its parent; random rule sets whose heads move: each that
           the conditions accept passes the brute force at levels <= 2
  chain    λx y z.y y (x (x (λu v.z))), refused, with NEED: its rules are
           the three of the note, its root at level n is Dk_(n-1) K, the
           only child of Dk_j K is Dk_(j-1) K (j >= 1) or K (j = 0), and K
           has none; checked for n, j <= 40, and F^n w rebuilt for n <= 3
  left     the other two refused with NEED, λx y z.y y (λu.x (x (λv.z)))
           and λx y z.y (λu.y) (x (x (λu.z))): for n <= 8, some reached
           child arises from its parent by putting letters in, so no order
           in which taking letters out of a word makes it smaller closes
           them

Usage:
  python3 wordcorpus.py                       the checks
  python3 wordcorpus.py --list [--sizes 13 14]
                        one line per derived process: size, operator, NEED,
                        the verdict
  python3 wordcorpus.py --from FILE...
                        the lines that wordproc.py --sizes writes: the
                        verdict of each derived operator, counted by the
                        class that the size run gives it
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


WM = _load('wordmultisets', HERE / 'wordmultisets.py')
WC, WP, NB, T = WM.WC, WM.WP, WM.NB, WM.T
C, NEED = WP.C, WP.NEED


# ------------------------------------------------------------ the conditions

def order_of(kinds, below):
    """A rank of the kinds in which a below b for every (a, b) in below, or
    None if there is none."""
    rank, left = {}, set(kinds)
    while left:
        ready = sorted(k for k in left if not any(a in left and b == k for a, b in below))
        if not ready:
            return None
        rank[ready[0]] = len(rank)
        left.discard(ready[0])
    return rank


class Heads(WM.Multisets):
    """The conditions of Theorem M, with case (iv): every head moves."""

    def _conditions(self, roots):
        heads = [self.tpl[kd][1] for kd in self.kinds]
        if all(h == 'X' for h in heads):
            return super()._conditions(roots)
        if any(h == 'X' for h in heads):
            return 'mixed', 'some heads are X and some move'
        below = set()
        for kd in self.kinds:
            for letters, _ in self.tpl[kd][2]:
                for x, st in letters:
                    if x == 'K' or st == -1:
                        continue
                    if st == 0 and x != kd:
                        below.add((x, kd))
                        continue
                    return 'step', f'{kd} builds {x} at step {st:+d}, not below itself'
        rank = order_of(self.kinds, below)
        if rank is None:
            return 'order', 'the letters at step 0 admit no order of the kinds'
        self.rank, self.below, self.case = rank, below, 'iv'
        return None


def lemma_h(proc, W):
    """The children of W by Lemma H, for a process whose heads all move."""
    for i, (kd, k) in enumerate(W):
        if kd == 'K':
            continue
        if k == 0:
            return [W[i + 1:]]
        s, _, temps = proc.tpl[kd]
        return WP.instantiate(temps, k, W[i + 1:], [()] * s)
    return []


# ------------------------------------------------------------- the corpus

THREE = ['λx y z.y y (x (x (λu v.z)))', 'λx y z.y y (λu.x (x (λv.z)))', 'λx y z.y (λu.y) (x (x (λu.z)))']
LEMMA_S = ['λx y z u.y y (λv.x (x u))', 'λx y z u.y (x (x u)) (λv.y)']
_CORPUS = {}


def corpus(sizes=tuple(range(1, 15))):
    """(size, operator, F, process, verdict) for every closed normal operator
    with a nested call that wordproc.py derives, in census order."""
    if sizes not in _CORPUS:
        out = []
        for n in sizes:
            for F in C.normals(n, 0):
                if not WP.has_nested_call(F):
                    continue
                try:
                    proc = WP.derive(F)
                except WP.Unsupported:
                    continue
                out.append((n, C.show(F), F, proc, Heads(proc.tpl, proc.roots(3))))
        _CORPUS[sizes] = out
    return _CORPUS[sizes]


def unbounded(proc, R=5, cap=20000):
    """'cycle' or 'long' if the tree for some n <= R has a word that reaches
    itself or one of over 1,000 letters, as in the size runs; else None."""
    for n in range(1, R + 1):
        try:
            proc.explore(proc.roots(n), cap)
        except NB.Cycle:
            return 'cycle'
        except WP.TooLong:
            return 'long'
    return None


# ---------------------------------------------------------- the checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


def check_corpus():
    rows = corpus()
    per_size = collections.Counter(n for n, *_ in rows)
    cases, codes, need, need_by = collections.Counter(), collections.Counter(), 0, collections.Counter()
    refused = {}
    for n, op, F, proc, V in rows:
        has = bool(NEED.certificate(F))
        need += has
        if V.why:
            codes[V.code] += 1
            refused[op] = (V.code, has, proc)
        else:
            cases[V.case] += 1
            need_by[V.case] += has
    groups = collections.Counter()
    bad = []
    infinite = {op: unbounded(proc) for op, (_, _, proc) in refused.items()}
    for op, (code, has, proc) in refused.items():
        if infinite[op]:
            groups['infinite or huge'] += 1
        elif op in LEMMA_S:
            groups['closed by Lemma S'] += 1
        elif op in WC.STABLE:
            groups['chain processes'] += 1
        elif op in WM.LEFT:
            groups['left by #177'] += 1
        elif op in THREE:
            groups['three with NEED'] += 1
            if not has:
                bad.append(f'{op} lacks NEED')
        else:
            bad.append(f'{op} is refused ({code}) and in no group')
    for op in LEMMA_S:
        res, _ = WP.run_operator(T.parse(op))
        if not res.get('invariants', '').startswith('closed at all'):
            bad.append(f'{op}: Lemma S does not close it')
    for op in LEMMA_S + WC.STABLE + WM.LEFT + THREE:
        if op not in refused:
            bad.append(f'{op} is not refused, or not in the corpus')
    want_sizes = {9: 1, 10: 6, 11: 22, 12: 73, 13: 230, 14: 702}
    ok = (not bad and dict(per_size) == want_sizes and need == 704
          and dict(cases) == {'i': 212, 'ii': 182, 'iii': 16, 'iv': 596}
          and dict(groups) == {'infinite or huge': 17, 'closed by Lemma S': 2, 'chain processes': 4,
                               'left by #177': 2, 'three with NEED': 3})
    report('corpus', ok, f'{len(rows)} derived processes through size 14 ('
           + ', '.join(f'{v} at size {k}' for k, v in sorted(per_size.items())) + f'), {need} with NEED; '
           f'accepted: ' + ', '.join(f'({k}) {cases[k]}, {need_by[k]} with NEED' for k in sorted(cases))
           + f'; refused {len(refused)}: ' + ', '.join(f'{k} {v}' for k, v in sorted(codes.items()))
           + '; by group: ' + ', '.join(f'{k} {v}' for k, v in groups.items())
           + ('; ' + '; '.join(bad) if bad else ''))


def check_reached(R=8, cap=400000):
    fails, words, edges, biggest = [], 0, 0, (0, None)
    for n0, op, F, proc, V in corpus():
        if V.why:
            continue
        for n in range(1, R + 1):
            try:
                info, _ = proc.explore(proc.roots(n), cap)
            except (NB.Cycle, NB.TooMany, WP.TooLong) as e:
                fails.append(f'{op}, n = {n}: {type(e).__name__}')
                break
            words += len(info)
            if len(info) > biggest[0]:
                biggest = (len(info), f'{len(info)} words, for {op} at n = {n}')
            for W, (_, kids) in info.items():
                if not V.admits(W):
                    fails.append(f'{op}, n = {n}: {WP.fmt(W)} has a K behind a letter')
                for K_ in kids:
                    edges += 1
                    if not V.key(K_) < V.key(W):
                        fails.append(f'{op}, n = {n}: {WP.fmt(W)} -> {WP.fmt(K_)}')
    report('reached', not fails, f'{words} words and {edges} edges for n <= {R} over the 1,006 accepted'
           + ('; ' + '; '.join(fails[:3]) if fails else f', every edge falls; the largest tree: {biggest[1]}'))


def random_heads(rng):
    """A random rule set whose heads all move."""
    tpl = WM.random_rules(rng)
    return {kd: (s, hd if kd == 'K' else rng.randrange(s), temps) for kd, (s, hd, temps) in tpl.items()}


def check_heads(want=300, draws=20000, seed=178):
    words = edges = 0
    fails = []
    n_iv = 0
    for n0, op, F, proc, V in corpus():
        if V.case != 'iv' or V.why:
            continue
        n_iv += 1
        for N in range(5):
            for W in itertools.product(WM.alphabet(V.kinds, 3), repeat=N):
                words += 1
                kids = proc.children(W)[1]
                if kids != lemma_h(proc, W):
                    fails.append(f'{op}: {WP.fmt(W)} has children {[WP.fmt(x) for x in kids]}, not those of Lemma H')
                    break
                kw = V.key(W)
                for K_ in kids:
                    edges += 1
                    if not V.key(K_) < kw:
                        fails.append(f'{op}: {WP.fmt(W)} -> {WP.fmt(K_)}')
    rng, seen, got, refused, plain_fail = random.Random(seed), set(), 0, 0, 0
    for _ in range(draws):
        if got >= want:
            break
        tpl = random_heads(rng)
        sig = repr(sorted(tpl.items()))
        if sig in seen:
            continue
        seen.add(sig)
        V = Heads(tpl)
        L, N = 2, 4 if len(V.kinds) == 2 else 3
        if V.why:
            refused += 1
            if refused % 10 == 0:
                plain_fail += WM.brute(WM.process(tpl), WM.Plain(tpl), L, N)[2] is not None
            continue
        got += 1
        fail = WM.brute(WM.process(tpl), V, L, N)[2]
        if fail:
            fails.append(f'{tpl}: {fail}')
    ok = not fails and n_iv == 596 and got >= want
    report('heads', ok, f'{n_iv} processes of (iv): {words} words at levels <= 3 and length <= 4, {edges} edges; '
           f'children as in Lemma H, each below its parent' if not fails else '; '.join(fails[:3]))
    if not fails:
        print(f'                random: {got} rule sets whose heads move pass the brute force at levels <= 2 and '
              f'length <= 4 (3 for three kinds); of every tenth refused one, {plain_fail} of {refused // 10} fail '
              f'the order alone', flush=True)


def check_chain(N=40):
    op = THREE[0]
    F = T.parse(op)
    proc = WP.derive(F)
    want = {'K': (1, 'X', ()),
            'Gk': (1, 'X', (((('Dk', -1), ('K', None)), 0),)),
            'Dk': (1, 'X', (((('Dk', -1), ('K', None), ('Gk', 0)), 'X'), ((('Dk', -1), ('K', None)), 0)))}
    bad = []
    if proc.tpl != want:
        bad.append(f'rules {proc.tpl}')
    for n in range(1, N + 1):
        if proc.roots(n) != [(('Dk', n - 1), ('K', None))]:
            bad.append(f'root at n = {n}: {proc.roots(n)}')
        info, _ = proc.explore(proc.roots(n))
        if len(info) != n + 1:
            bad.append(f'{len(info)} words at n = {n}')
    for j in range(N + 1):
        kids = proc.children((('Dk', j), ('K', None)))[1]
        if kids != [(('Dk', j - 1), ('K', None)) if j else (('K', None),)]:
            bad.append(f'Dk{j} K -> {[WP.fmt(x) for x in kids]}')
    if proc.children((('K', None),))[1] != []:
        bad.append('K has a child')
    need = bool(NEED.certificate(F))
    rebuilt = WM.rebuilds(F, proc)
    ok = not bad and need and rebuilt
    report('chain', ok, f'{op}: NEED {"yes" if need else "not shown"}; rules as in the note; for n <= {N} the root '
           f'is Dk_(n-1) K and the tree has n + 1 words; Dk_j K -> Dk_(j-1) K for 1 <= j <= {N}, Dk0 K -> K, '
           f'K has no child; nf(F^n w) rebuilt for n <= 3: {"yes" if rebuilt else "NO"}'
           + ('; ' + '; '.join(bad[:3]) if bad else ''))


def check_left(R=8):
    out, ok = [], True
    for op in THREE[1:]:
        F = T.parse(op)
        proc = WP.derive(F)
        V = Heads(proc.tpl, proc.roots(3))
        sizes, edges, put_in, example = [], 0, 0, None
        for n in range(1, R + 1):
            info, _ = proc.explore(proc.roots(n), 400000)
            sizes.append(len(info))
            for W, (_, kids) in info.items():
                for K_ in kids:
                    edges += 1
                    if WM.subword(W, K_):
                        put_in += 1
                        if example is None or len(W) < len(example[0]):
                            example = (W, K_)
        need = bool(NEED.certificate(F))
        ok = ok and V.why is not None and need and put_in > 0
        out.append(f'{op}: refused ({V.code}), NEED {"yes" if need else "not shown"}; words for n = 1..{R}: '
                   f'{sizes}; {put_in} of {edges} edges put letters in'
                   + (f', as {WP.fmt(example[0])} -> {WP.fmt(example[1])}' if example else ''))
    report('left', ok, '; '.join(out))


# ---------------------------------------------------------------- runs

def list_run(sizes):
    tally = collections.Counter()
    for n, op, F, proc, V in corpus(tuple(sizes)):
        has = bool(NEED.certificate(F))
        tally[(V.case if not V.why else 'refused', has)] += 1
        print(f'{n}\t{op}\t{"need" if has else "need not shown"}\t{V.verdict()}', flush=True)
    print('# ' + ', '.join(f'{k[0]}{" with NEED" if k[1] else ""} {v}' for k, v in sorted(tally.items())))


def classes(r):
    """The class that a line of wordproc.py --sizes gives a derived operator."""
    fin, inv = r[6], r[7]
    if not fin.startswith('ok'):
        return 'a word reaches itself or grows past 1,000 letters'
    if inv.startswith('closed at all'):
        return 'closed at every level (Lemma S)'
    if inv.startswith('closed at levels') or inv.startswith('closure not run: a level step 0'):
        return 'closed at levels <= 3 only, or a level step 0'
    return 'not closed'


def from_run(files):
    tally = collections.Counter()
    for path in files:
        for line in open(path, encoding='utf-8'):
            r = line.rstrip('\n').split('\t')
            if len(r) < 8 or r[0].startswith('#') or not r[2].startswith('letters'):
                continue
            proc = WP.derive(T.parse(r[1]))
            V = Heads(proc.tpl, proc.roots(3))
            verdict = f'({V.case})' if not V.why else f'refused: {V.code}'
            tally[(classes(r), verdict, r[3] == 'need')] += 1
    for (cls, verdict, has), v in sorted(tally.items()):
        print(f'{v:5d}  {cls:50s} {verdict:22s} {"NEED" if has else ""}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--sizes', type=int, nargs='+', default=list(range(1, 15)))
    ap.add_argument('--from', dest='files', nargs='+')
    cfg = ap.parse_args()
    if cfg.list:
        list_run(cfg.sizes)
        return 0
    if cfg.files:
        from_run(cfg.files)
        return 0
    t0 = time.time()
    check_corpus()
    check_reached()
    check_heads()
    check_chain()
    check_left()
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
