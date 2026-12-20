#!/usr/bin/env python3
"""WORDS, word processes derived by a script (issue #167).

notes/iterate-normalization.md (#166) proved by hand that F^n w has a normal
form for every n when F is

    A = λx y z.y (λu.y) (x (x z))   or   B = λx y z.y y (x (x (λu.z))).

The proof has four steps: an unfolding of F^n w into letters (§1), the tree of
words (§2), a measure (§3), and invariants that bound the length of a word
(§4). This script derives the first three from the operator. It reads
invariants of the form of §4 off the words that it reaches, and checks their
closure at a level bound.

Write G_k = F^k w and D_k P = G_k (G_k P), and let F = λx y_1 ... y_m.H, where
x occurs only in nested calls x (x S) with x not free in S.

  derive      Symbolic unfolding at a level k >= 1. An argument P of a call has
              shape k (λu.T with u not free in T) or shape v (any other term).
              For each shape, the head normal forms of G_k P and of D_k P are
              computed with the calls of level k-1 left opaque and G_k unfolded.
              An opaque call is classified by the shape of its argument when the
              head normal form is read, after every substitution. These forms
              are the letters: a G letter and a D letter per shape, and
              K = λu.[ ]. At level 0 they are w P and w (w P). The derivation
              stops with a reason when x occurs outside a nested call, when a
              call of level k-1 reaches the head, when the head of a letter is
              not its argument or one of its variables, or when an argument of
              a head normal form is not a word.
  words       The tree of words of these letters rebuilds the normal form of
              F^n w term for term, compared with NbE, for n <= 4.
  measure     Lemma 3 for every level, checked on the rules. A word that a
              letter builds on the rest of the word ends, next to the rest, in a
              letter below that letter. A word that it builds on one of its
              arguments gets only letters one level lower, or K. No letter is
              above the level of the letter that builds it. The order of the
              kinds within a level comes from a topological sort. Then every
              child is below its parent in the order of §3: highest level
              first, then the word read from its variable end.
  finite      The tree of words is finite for n <= R, by exploration, and the
              measure falls on every edge. When the rules do not satisfy
              Lemma 3 but the kinds can be ordered, the measure is only
              checked on the edges.
  invariants  Invariants of the form of §4 are read off the words reached for
              n <= R:
                - neighbouring letters and their level step, across K's or not;
                - the runs of K and what stands around them;
                - the first and the last letter other than K;
                - the lowest level of each kind;
                - strictly decreasing peaks, when the kinds repeat.
              If no kind repeats along a word (the graph of neighbouring kinds
              has no cycle), a word has at most as many letters other than K
              as there are kinds, and its levels span at most s. Closure at
              levels <= s + max(1, lowest levels) then gives closure at every
              level: a word above that bound has no letter of level 0, its
              shift down to the bound has the invariants, the children commute
              with the shift, and the invariants and the order are invariant
              under it. If the kinds repeat, steps of ±1 and decreasing peaks
              bound the length (Lemma 5), and the closure is only checked at
              levels <= L: for A and B the closure for all levels is Lemma 4
              of #166, by hand. Steps of one sign that grow with n are tried
              again with their signs only, again at levels <= L. Outside span
              mode a level step 0 is refused, with the signs of the steps as
              with exact steps: the enumeration builds no word with two equal
              levels, which the invariants accept, so the closure would check
              only part of them (#176). The result is then 'closure not run'.
  route       Lemma O of small-census §4 when the invariants are closed at all
              levels, NEED holds, and the rebuilt terms do not differ from NbE.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  derive-A/B   the letters and rules are those of §1-§2 of #166
  agree-A/B    the children equal those of nbe.py on every word reached, n <= R
  words-A/B    the tree rebuilds nf(F^n w), n <= 4
  measure-A/B  the rules satisfy Lemma 3, with the order of §3
  inv-A/B      the invariants read off are closed at levels <= L and imply
               those of §4
  all-levels   two operators whose kinds never repeat: closure at the bound of
               the shift argument and four levels above it, every word for
               n <= R + 4 has the invariants; a mutation that repeats a kind
               withdraws the claim
  refusals     operators that the derivation must refuse, with their reasons
  mutations    mutated rules of A and B, each caught by a check
  step0        an operator whose invariants, with the signs of the steps,
               have a level step 0: they accept Dv1 repeated any number of
               times, their enumeration builds no word with a step 0 and a
               closure on it passes, yet a word reached for n = R + 1 lacks
               them; the size run reports 'closure not run'

Usage:
  python3 wordproc.py                          the known cases and controls
  python3 wordproc.py --operator 'λx y z.y y (x (x (λu.z)))' [--explain]
  python3 wordproc.py --sizes 9 10 11 12 13 --out FILE [--shard I --of K]
  python3 wordproc.py --recheck FILE --reach 5 --closure 3
The size runs write one line per closed normal operator with a nested call:
the size, the operator, and the columns derive, need, measure, words, finite,
invariants and route.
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


NB = _load('nbe', HERE / 'nbe.py')
NEED = _load('need', HERE / 'need.py')
C, T = NB.C, NB.T
W_ = NB.W_
OPS = NB.OPS


class Unsupported(Exception):
    pass


class TooLong(Exception):
    pass


MAXLEN = 1000   # longest word that explore accepts


# ------------------------------------------------------------- meta-terms
#
# ('var', name), ('lam', name, body), ('app', f, a), and two opaque forms:
#   ('dcall', S)       D_(k-1) S, a nested call one level down;
#   ('glet', shape, P) the G letter of the shape at level k, applied to P.
# Binder names are unique: copy() renames every binder at each substitution.

COUNT = [0]


def fresh(base='v'):
    COUNT[0] += 1
    return f'{base}{COUNT[0]}'


def mkapp(h, args):
    for a in args:
        h = ('app', h, a)
    return h


def spine(t):
    args = []
    while t[0] == 'app':
        args.append(t[2])
        t = t[1]
    return t, args[::-1]


def occurs(x, t):
    tag = t[0]
    if tag == 'var':
        return t[1] == x
    if tag == 'lam':
        return occurs(x, t[2])
    if tag == 'app':
        return occurs(x, t[1]) or occurs(x, t[2])
    return occurs(x, t[-1])


def has_calls(t):
    tag = t[0]
    if tag in ('dcall', 'glet'):
        return True
    if tag == 'var':
        return False
    if tag == 'lam':
        return has_calls(t[2])
    return has_calls(t[1]) or has_calls(t[2])


def copy(t, env):
    """t with fresh binders and env applied to its free variables. A value of
    env is copied, with fresh binders, at each occurrence."""
    tag = t[0]
    if tag == 'var':
        v = env.get(t[1])
        if v is None:
            return t
        return ('var', v) if isinstance(v, str) else copy(v, {})
    if tag == 'lam':
        x = fresh()
        e = dict(env)
        e[t[1]] = x
        return ('lam', x, copy(t[2], e))
    if tag == 'app':
        return ('app', copy(t[1], env), copy(t[2], env))
    if tag == 'dcall':
        return ('dcall', copy(t[1], env))
    return ('glet', t[1], copy(t[2], env))


def show(t):
    tag = t[0]
    if tag == 'var':
        return t[1]
    if tag == 'lam':
        return f'λ{t[1]}.{show(t[2])}'
    if tag == 'app':
        f, a = show(t[1]), show(t[2])
        if t[1][0] == 'lam':
            f = f'({f})'
        if t[2][0] in ('lam', 'app'):
            a = f'({a})'
        return f'{f} {a}'
    if tag == 'dcall':
        return f'D[{show(t[1])}]'
    return f'G{t[1]}[{show(t[2])}]'


def hnf(t, gdefs, fuel=10000):
    """(binders, head, arguments) of the head normal form of t. G letters at
    the head are unfolded; an opaque call at the head is refused."""
    binders = []
    while True:
        if t[0] == 'lam':
            binders.append(t[1])
            t = t[2]
            continue
        h, args = spine(t)
        if h[0] == 'lam' and args:
            t = mkapp(copy(h[2], {h[1]: args[0]}), args[1:])
        elif h[0] == 'glet':
            p, body = gdefs[h[1]]
            t = mkapp(copy(body, {p: h[2]}), args)
        elif h[0] == 'dcall':
            raise Unsupported('a call of level k-1 reaches the head')
        else:
            return binders, h, args
        fuel -= 1
        if fuel < 0:
            raise Unsupported('no head normal form within the fuel')


def shape_of(S):
    if S[0] == 'lam' and not occurs(S[1], S[2]):
        return 'k', S[2]
    return 'v', S


def to_word(t, needed):
    """The term L_1 (L_2 (... (L_m b))) as (letters, b). A letter is (kind,
    step): its level relative to the letter or root that holds the word."""
    letters = []
    while True:
        tag = t[0]
        if tag == 'var':
            return tuple(letters), t[1]
        if tag == 'lam' and not occurs(t[1], t[2]):
            letters.append(('K', None))
            t = t[2]
        elif tag == 'dcall':
            sh, t = shape_of(t[1])
            needed.add(sh)
            letters.append(('D' + sh, -1))
        elif tag == 'glet':
            letters.append(('G' + t[1], 0))
            t = t[2]
        else:
            raise Unsupported(f'an argument is not a word: {show(t)}')


# ------------------------------------------------------------- derivation

def analyse(F):
    """(ys, H) for F = λx y_1 ... y_m.H, each nested call x (x S) as dcall."""
    depth, t = 0, F
    while t[0] == 'l':
        depth += 1
        t = t[1]
    if depth < 2:
        raise Unsupported('F binds fewer than two variables')
    ys = [f'y{i}' for i in range(1, depth)]
    calls = [0]

    def conv(t, env):
        tag = t[0]
        if tag == 'v':
            name = env[len(env) - 1 - t[1]]
            if name == 'x':
                raise Unsupported('x occurs outside a nested call x (x S)')
            return ('var', name)
        if tag == 'l':
            u = fresh('u')
            return ('lam', u, conv(t[1], env + [u]))
        f, a, jx = t[1], t[2], len(env) - 1
        if f == ('v', jx) and a[0] == 'a' and a[1] == ('v', jx) and not C.free_in(a[2], jx):
            calls[0] += 1
            return ('dcall', conv(a[2], env))
        return ('app', conv(f, env), conv(a, env))

    H = conv(t, ['x'] + ys)
    if not calls[0]:
        raise Unsupported('no nested call')
    return ys, H


def skeleton(t, needed):
    """The root λy⃗.H at level n: a normal term with holes, each hole a word."""
    if not has_calls(t):
        return ('atom', t)
    tag = t[0]
    if tag in ('dcall', 'glet'):
        return ('hole',) + to_word(t, needed)
    if tag == 'lam':
        return ('lam', t[1], skeleton(t[2], needed))
    h, args = spine(t)
    if h[0] != 'var':
        raise Unsupported('a call of level n-1 is applied to arguments')
    return ('apps', h[1], tuple(skeleton(a, needed) for a in args))


def letter_body(ys, H, val):
    t = H
    for y in reversed(ys[1:]):
        t = ('lam', y, t)
    return copy(t, {ys[0]: val})


def template(X, binders, h, args, needed):
    """(binders, head, word templates) of a letter. The head is 'X', its
    argument, or the index of one of its binders. A template is (letters,
    base), base 'X' or a binder index."""
    if h == ('var', X):
        hd = 'X'
    elif h[0] == 'var' and h[1] in binders:
        hd = binders.index(h[1])
    else:
        raise Unsupported(f'the head of a letter is {show(h)}')
    temps = []
    for a in args:
        letters, b = to_word(a, needed)
        if b == X:
            base = 'X'
        elif b in binders:
            base = binders.index(b)
        else:
            raise Unsupported('a word of a letter ends in a variable that it does not bind')
        temps.append((letters, base))
    return (len(binders), hd, tuple(temps))


def derive(F):
    """The process of F, or Unsupported with the reason."""
    ys, H = analyse(F)
    needed = set()
    root = skeleton(H, needed)
    gdefs, tpl, done = {}, {'K': (1, 'X', ())}, set()
    while needed - done:
        sh = min(needed - done)
        done.add(sh)
        X = fresh('X')
        val = ('var', X) if sh == 'v' else ('lam', fresh('u'), ('var', X))
        b, h, args = hnf(letter_body(ys, H, val), gdefs)
        body = mkapp(h, args)
        for x in reversed(b):
            body = ('lam', x, body)
        gdefs[sh] = (X, body)
        tpl['G' + sh] = template(X, b, h, args, needed)
        X = fresh('X')
        b, h, args = hnf(letter_body(ys, H, ('glet', sh, ('var', X))), gdefs)
        tpl['D' + sh] = template(X, b, h, args, needed)
    return Process(ys, root, tpl)


# ----------------------------------------------------------- the process
#
# A word is a tuple of letters (kind, level), K with level None, its variable
# implicit. A letter of level 0 other than K is a stop: D of shape v is
# w (w X), of shape k w (w (λu.X)); G is w X or w (λu.X).

def stop_nodes(kind):
    return (4 if kind[0] == 'D' else 2) + (kind[1] == 'k')


def instantiate(temps, k, Y, consumed):
    return [tuple((kd, None if st is None else k + st) for kd, st in letters)
            + (Y if base == 'X' else consumed[base]) for letters, base in temps]


class Process:
    def __init__(self, ys, root, tpl):
        self.ys, self.root, self.tpl = ys, root, tpl
        self.rank, self.why = measure_rules(tpl)

    # ---- the rules of §2
    def children(self, W):
        """(own nodes, children) of the normal form of the word W."""
        if not W:
            return 1, []
        args, nfresh = [], 0
        for i, (kd, k) in enumerate(W):
            Y = W[i + 1:]
            if kd != 'K' and k == 0:
                return nfresh + stop_nodes(kd) + len(args), [Y] + args
            s, hd, temps = self.tpl[kd]
            consumed = []
            for _ in range(s):
                if not args:
                    args.append(())
                    nfresh += 1
                consumed.append(args.pop(0))
            new = instantiate(temps, k, Y, consumed)
            if hd != 'X':
                if consumed[hd]:
                    raise Unsupported('the head moves into an argument word')
                return nfresh + 1 + len(new) + len(args), new + args
            args = new + args
        return nfresh + 1 + len(args), args

    def rebuild(self, W, h, d):
        """The normal form of the word W with variable h = ('b', level), at
        binder depth d, as a de Bruijn term (w free, index W_)."""
        if not W:
            return var_at(h, d)
        args, nfresh, head = [], 0, None
        for i, (kd, k) in enumerate(W):
            Y = W[i + 1:]
            if kd != 'K' and k == 0:
                e = d + nfresh
                inner = (self.rebuild(Y, h, e) if kd[1] == 'v'
                         else ('l', self.rebuild(Y, h, e + 1)))
                head = ('a', ('v', e + W_), inner)
                if kd[0] == 'D':
                    head = ('a', ('v', e + W_), head)
                break
            s, hd, temps = self.tpl[kd]
            consumed = []
            for _ in range(s):
                if not args:
                    args.append(((), ('b', d + nfresh)))
                    nfresh += 1
                consumed.append(args.pop(0))
            new = []
            for letters, base in temps:
                lt = tuple((kd2, None if st is None else k + st) for kd2, st in letters)
                if base == 'X':
                    new.append((lt + Y, h))
                else:
                    new.append((lt + consumed[base][0], consumed[base][1]))
            if hd != 'X':
                if consumed[hd][0]:
                    raise Unsupported('the head moves into an argument word')
                head = var_at(consumed[hd][1], d + nfresh)
                args = new + args
                break
            args = new + args
        if head is None:
            head = var_at(h, d + nfresh)
        e = d + nfresh
        t = head
        for x, hx in args:
            t = ('a', t, self.rebuild(x, hx, e))
        for _ in range(nfresh):
            t = ('l', t)
        return t

    # ---- the root λy⃗.H with the nested calls at level n - 1
    def holes(self, s=None):
        s = self.root if s is None else s
        if s[0] == 'hole':
            return [(s[1], s[2])]
        if s[0] == 'lam':
            return self.holes(s[2])
        if s[0] == 'apps':
            return [h for a in s[2] for h in self.holes(a)]
        return []

    def roots(self, n):
        return [tuple((kd, None if st is None else n + st) for kd, st in letters)
                for letters, _ in self.holes()]

    def root_term(self, n):
        m = len(self.ys)

        def walk(s, env, d):
            tag = s[0]
            if tag == 'atom':
                return dbj(s[1], env, d)
            if tag == 'hole':
                W = tuple((kd, None if st is None else n + st) for kd, st in s[1])
                return self.rebuild(W, ('b', env[s[2]]), d)
            if tag == 'lam':
                e = dict(env)
                e[s[1]] = d
                return ('l', walk(s[2], e, d + 1))
            t = ('v', d - 1 - env[s[1]])
            for a in s[2]:
                t = ('a', t, walk(a, env, d))
            return t

        t = walk(self.root, {y: i for i, y in enumerate(self.ys)}, m)
        for _ in range(m):
            t = ('l', t)
        return t

    def root_size(self, n, size):
        def walk(s):
            tag = s[0]
            if tag == 'atom':
                return named_size(s[1])
            if tag == 'hole':
                return size[tuple((kd, None if st is None else n + st) for kd, st in s[1])]
            if tag == 'lam':
                return 1 + walk(s[2])
            return 1 + len(s[2]) + sum(walk(a) for a in s[2])
        return len(self.ys) + walk(self.root)

    # ---- the tree
    def explore(self, roots, cap=None):
        """Every word reachable from the roots, with its own size and children,
        children first. Cycle if a word reaches itself."""
        info, order, colour = {}, [], {}
        stack = [(r, False) for r in roots]
        while stack:
            W, post = stack.pop()
            if post:
                colour[W] = 2
                order.append(W)
                continue
            c = colour.get(W)
            if c == 2:
                continue
            if c == 1:
                raise NB.Cycle(W)
            colour[W] = 1
            info[W] = self.children(W)
            if cap is not None and len(info) > cap:
                raise NB.TooMany(len(info))
            if any(len(K) > MAXLEN for K in info[W][1]):
                raise TooLong(W)
            stack.append((W, True))
            stack.extend((K, False) for K in info[W][1])
        return info, order

    def nf_size(self, n, cap=None):
        info, order = self.explore(self.roots(n), cap)
        size = {}
        for W in order:
            own, kids = info[W]
            size[W] = own + sum(size[K] for K in kids)
        return self.root_size(n, size), info

    def less(self, Cw, P):
        return less(Cw, P, self.rank)

    def rules_text(self):
        names = 'abcdefgh'
        out = []
        for kd in sorted(self.tpl, key=kind_key):
            s, hd, temps = self.tpl[kd]
            ins = ', '.join(names[:s])

            def word(letters, base):
                ls = ''.join(('K' if st is None else f'{l}_{"k" if st == 0 else "k-1"}') + ' '
                             for l, st in letters)
                return ls + ('rest' if base == 'X' else names[base])
            head = 'rest' if hd == 'X' else names[hd]
            lvl = '' if kd == 'K' else '_k'
            out.append(f'{kd}{lvl} with {ins}, r… → {head} with '
                       + ', '.join(word(l, b) for l, b in temps) + (', r…' if temps else 'r…'))
        return out


def var_at(h, d):
    return ('v', d - 1 - h[1])


def dbj(t, env, d):
    tag = t[0]
    if tag == 'var':
        return ('v', d - 1 - env[t[1]])
    if tag == 'lam':
        e = dict(env)
        e[t[1]] = d
        return ('l', dbj(t[2], e, d + 1))
    return ('a', dbj(t[1], env, d), dbj(t[2], env, d))


def named_size(t):
    if t[0] == 'var':
        return 1
    if t[0] == 'lam':
        return 1 + named_size(t[2])
    return 1 + named_size(t[1]) + named_size(t[2])


def kind_key(kd):
    return (kd == 'K', kd[0] != 'G', kd[1:] != 'k', kd)


# -------------------------------------------------------------- measure

def measure_rules(tpl):
    """Lemma 3 on the rules, for every level. (rank, None) when the rules satisfy
    it, with the order of the kinds within a level; (rank, reason) when they do
    not but the kinds can still be ordered, so that the measure can be checked
    on the edges; (None, reason) when the kinds cannot be ordered."""
    below, why = set(), None
    for kd in sorted(tpl, key=kind_key):
        if kd == 'K':
            continue
        for letters, base in tpl[kd][2]:
            if any(st not in (None, 0, -1) for _, st in letters):
                why = why or f'{kd} builds a letter above its level'
            elif base != 'X':
                if any(l != 'K' and st != -1 for l, st in letters):
                    why = why or f'{kd} puts a letter of its own level on an argument'
            elif not letters:
                why = why or f'{kd} puts the bare rest in an argument'
            else:
                last, st = letters[-1]
                if last != 'K' and st == 0:
                    if last == kd:
                        return None, f'{kd} puts {kd} next to the rest'
                    below.add((last, kd))
    rank, left = {}, {k for k in tpl if k != 'K'}
    while left:
        ready = sorted((k for k in left if not any(a in left and b == k for a, b in below)),
                       key=kind_key)
        if not ready:
            return None, 'no order of the kinds: ' + ', '.join(f'{a}<{b}' for a, b in sorted(below))
        rank[ready[0]] = len(rank)
        left.discard(ready[0])
    return rank, why


def top(W):
    return max((k for kd, k in W if kd != 'K'), default=-1)


def less(Cw, P, rank):
    """The order of §3: highest level first, then the reading from the
    variable end, letters by level and then by rank, K below every letter."""
    tc, tp = top(Cw), top(P)
    if tc != tp:
        return tc < tp
    for (a, i), (b, j) in zip(reversed(Cw), reversed(P)):
        x = (-1, 0) if a == 'K' else (i, rank[a])
        y = (-1, 0) if b == 'K' else (j, rank[b])
        if x != y:
            return x < y
    return len(Cw) < len(P)


# ------------------------------------------------------------ invariants

INF = float('inf')


def shape_of_word(W):
    """(neighbour pairs, K runs, first, last) of W, K's ignored for the last two.
    A pair is (kind, kind, level step, K's between); a run of K is (kind
    before or '^', length, kind after or '$')."""
    pairs, kruns, first, prev, prevk, run = set(), set(), None, '^', None, 0
    for kd, k in W:
        if kd == 'K':
            run += 1
            continue
        if prev != '^':
            pairs.add((prev, kd, k - prevk, run))
        else:
            first = kd
        if run:
            kruns.add((prev, run, kd))
        prev, prevk, run = kd, k, 0
    if run:
        kruns.add((prev, run, '$'))
    return pairs, kruns, first, (prev if prev != '^' else None)


def peaks_decrease(W):
    lv = [k for kd, k in reversed(W) if kd != 'K']
    pk = [lv[s] for s in range(len(lv))
          if (s == 0 or lv[s - 1] < lv[s]) and (s == len(lv) - 1 or lv[s + 1] < lv[s])]
    return all(a > b for a, b in zip(pk, pk[1:]))


def sign(d):
    return (d > 0) - (d < 0)


def longest_path(edges):
    """The number of edges of a longest path of the graph, None if it has a cycle."""
    depth, left = {}, {x for e in edges for x in e}
    while left:
        ready = [x for x in left if not any(a in left and b == x for a, b in edges)]
        if not ready:
            return None
        for x in ready:
            depth[x] = max((depth[a] + 1 for a, b in edges if b == x), default=0)
        left -= set(ready)
    return max(depth.values(), default=0)


class Invariant:
    """The invariants read off a set of words, in one of three modes:
      span   the kinds never repeat along a word, as their graph has no cycle;
             exact level steps and no condition on the peaks;
      peaks  exact level steps, and the peaks decrease;
      sign   only the sign of each step, and the peaks decrease."""

    def __init__(self, words, mode=None):
        exact, self.kruns, self.first, self.last = set(), set(), set(), set()
        self.minlev, self.peaks = {}, True
        for W in words:
            if not W:
                continue
            p, r, f, l = shape_of_word(W)
            exact |= p
            self.kruns |= r
            self.first.add(f)
            self.last.add(l)
            for kd, k in W:
                if kd != 'K':
                    self.minlev[kd] = min(self.minlev.get(kd, k), k)
            self.peaks = self.peaks and peaks_decrease(W)
        self.steps = {d for _, _, d, _ in exact}
        self.maxrun = max((n for _, n, _ in self.kruns), default=0)
        self.longest = longest_path({(a, b) for a, b, _, _ in exact})
        self.mode = mode or ('span' if self.longest is not None else 'peaks')
        self.pairs = {(a, b, self.key(d), n) for a, b, d, n in exact}
        if self.longest is not None:
            self.span = self.longest * max((abs(d) for d in self.steps), default=0)

    def key(self, d):
        return sign(d) if self.mode == 'sign' else d

    def problem(self):
        if self.mode == 'span':
            return None
        if 0 in self.steps:
            return 'a level step 0 on a cycle of kinds'
        if not self.peaks:
            return 'a word reached has peaks that do not decrease'
        return None

    def holds(self, W, L=INF):
        if not W:
            return True
        for kd, k in W:
            if kd != 'K' and not (kd in self.minlev and self.minlev[kd] <= k <= L):
                return False
        p, r, f, l = shape_of_word(W)
        return ({(a, b, self.key(d), n) for a, b, d, n in p} <= self.pairs
                and r <= self.kruns and f in self.first and l in self.last
                and (self.mode == 'span' or peaks_decrease(W)))

    def words(self, L):
        """Every nonempty word with levels <= L that has the invariants, built
        from the variable end."""
        letters = [(kd, k) for kd in sorted(self.minlev) for k in range(self.minlev[kd], L + 1)]
        peaks = self.mode != 'span'
        out = []
        # state: word, leftmost letter other than K, K run to its left, peaks
        stack = [((), None, 0, None)]
        while stack:
            Wd, Y, run, pk = stack.pop()
            if Wd and self._complete(Y, run, pk):
                out.append(Wd)
            if run < self.maxrun:
                stack.append(((('K', None),) + Wd, Y, run + 1, pk))
            for X in letters:
                if Y is None:
                    if X[0] not in self.last or (run and (X[0], run, '$') not in self.kruns):
                        continue
                elif ((X[0], Y[0], self.key(Y[1] - X[1]), run) not in self.pairs
                      or run and (X[0], run, Y[0]) not in self.kruns):
                    continue
                npk = step_peaks(pk, X[1]) if peaks else None
                if peaks and npk is None:
                    continue
                stack.append(((X,) + Wd, X, 0, npk))
        return out

    def _complete(self, Y, run, pk):
        if Y is None:
            return ('^', run, '$') in self.kruns
        if Y[0] not in self.first or (run and ('^', run, Y[0]) not in self.kruns):
            return False
        if self.mode == 'span':
            return True
        v, dr, lp = pk
        return dr == 'down' or v < lp


def step_peaks(pk, r):
    """Extend the reading by r: (value, direction, last peak), or None when a
    peak does not lie below the one before it."""
    if pk is None:
        return (r, None, INF)
    v, dr, lp = pk
    if r > v:
        return (r, 'up', lp)
    if r == v:
        return None
    if dr in (None, 'up'):
        if not v < lp:
            return None
        return (r, 'down', v)
    return (r, 'down', lp)


def closure(proc, inv, L):
    """(words with the invariants at levels <= L, first failure or None)."""
    ws = inv.words(L)
    for W in ws:
        try:
            _, kids = proc.children(W)
        except Unsupported as e:
            return len(ws), f'{fmt(W)}: {e}'
        for K in kids:
            if not inv.holds(K, L):
                return len(ws), f'child {fmt(K)} of {fmt(W)} lacks the invariants'
            if not proc.less(K, W):
                return len(ws), f'child {fmt(K)} of {fmt(W)} is not below it'
    return len(ws), None


def fmt(W):
    return ' '.join('K' if kd == 'K' else f'{kd}{k}' for kd, k in W) or '·'


# -------------------------------------------------------------- one operator

def reached(proc, R, cap):
    """The words reached for n <= R, or the failure."""
    seen = set()
    for n in range(1, R + 1):
        info, _ = proc.explore(proc.roots(n), cap)
        for W, (own, kids) in info.items():
            for K in kids:
                if not proc.less(K, W):
                    raise Unsupported(f'measure fails on the edge {fmt(W)} -> {fmt(K)}')
        seen |= set(info)
    return seen


def invariants(proc, words, L):
    """(result, closed at all levels) for the invariants read off the words.
    Outside span mode a level step 0 is refused, with the signs of the steps
    as with exact steps: Invariant.words builds no word with two equal levels,
    since step_peaks refuses them, but Invariant.holds accepts such words, so
    the closure would check only part of the invariants (#176). When no
    closure ran and none failed, the result is 'closure not run'."""
    inv = Invariant(words)
    refused = fail = fail2 = None
    if inv.mode == 'span':
        L0 = max(L, inv.span + max([1] + list(inv.minlev.values())))
        nw, fail = closure(proc, inv, L0)
        if not fail:
            return (f'closed at all levels: no kind repeats along a word, levels span at most '
                    f'{inv.span}; closed at levels <= {L0}, {nw} words, then shifts'), True
    else:
        refused = inv.problem()
        if not refused:
            nw, fail = closure(proc, inv, L)
            if not fail:
                return f'closed at levels <= {L}, {nw} words', False
    if len({sign(d) for d in inv.steps}) == 1:
        inv = Invariant(words, 'sign')
        p = inv.problem()
        if p:
            refused = refused or p
        else:
            nw, fail2 = closure(proc, inv, L)
            if not fail2:
                return f'closed at levels <= {L} with the signs of the steps only, {nw} words', False
    if fail or fail2:
        return f'not closed: {fail or fail2}', False
    return f'closure not run: {refused}', False


def run_operator(F, R=5, L=3, NW=3, cap=20000, budget=10 ** 6):
    """A dict of the results for one operator, as strings, and its process."""
    out = {}
    try:
        proc = derive(F)
    except Unsupported as e:
        out['derive'] = f'refused: {e}'
        return out, None
    out['derive'] = 'letters ' + ' '.join(sorted(proc.tpl, key=kind_key))
    need = bool(NEED.certificate(F))
    out['need'] = 'need' if need else 'need not shown'
    out['measure'] = ('the rules satisfy Lemma 3' if proc.why is None
                      else f'the rules do not satisfy Lemma 3: {proc.why}'
                      + ('; checked on the edges' if proc.rank else ''))
    bad, mismatch = [], False
    for n in range(1, NW + 1):
        try:
            actual = NB.nbe(NB.iterate(F, n), budget)
        except NB.OutOfBudget:
            bad.append(f'n={n} NbE budget')
            break
        try:
            if proc.root_term(n) != actual:
                bad.append(f'n={n} differs')
                mismatch = True
        except Unsupported as e:
            bad.append(f'n={n} {e}')
            mismatch = True
    out['words'] = f'ok n<={NW}' if not bad else '; '.join(bad)
    if not proc.rank:
        return out, proc
    try:
        words = reached(proc, R, cap)
        out['finite'] = f'ok n<={R}, {len(words)} words'
    except NB.Cycle as e:
        out['finite'] = f'cycle at {fmt(e.args[0])}'
        return out, proc
    except NB.TooMany:
        out['finite'] = f'over {cap} words'
        return out, proc
    except TooLong:
        out['finite'] = f'a word longer than {MAXLEN} letters'
        return out, proc
    except Unsupported as e:
        out['finite'] = str(e)
        return out, proc
    out['invariants'], every = invariants(proc, words, L)
    out['route'] = 'Lemma O' if every and need and not mismatch else '-'
    return out, proc


# ----------------------------------------------------------------- checks

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:11s} {detail}', flush=True)


MAPS = {'A': {'Dv': 'D', 'Dk': 'E', 'Gv': 'U', 'Gk': 'C', 'K': 'K'},
        'B': {'Dk': 'E', 'Gk': 'V'}}
def _tp(*temps):
    return (1, 'X', tuple(temps))


def _wd(base, *letters):
    return (tuple(letters), base)


# The rules of #166 §2, with D = Dv, E = Dk, U = Gv, C = Gk for A and
# E = Dk, V = Gk for B.
EXPECT = {
    'A': {'K': (1, 'X', ()),
          'Dv': _tp(_wd('X', ('K', None)), _wd('X', ('Dk', -1), ('Gv', 0)), _wd(0, ('Dv', -1))),
          'Dk': _tp(_wd('X', ('Dk', -1), ('Gk', 0)), _wd(0, ('Dv', -1))),
          'Gv': _tp(_wd('X', ('K', None)), _wd(0, ('Dv', -1))),
          'Gk': _tp(_wd(0, ('Dv', -1)))},
    'B': {'K': (1, 'X', ()),
          'Dk': _tp(_wd('X', ('Dk', -1), ('Gk', 0)), _wd(0, ('Dk', -1))),
          'Gk': _tp(_wd(0, ('Dk', -1)))}}


def to_nb(W, op):
    m = MAPS[op]
    return tuple((m[kd], 0 if k is None else k) for kd, k in W)


def check_known(R, L, NW):
    for op in 'AB':
        F = T.parse(OPS[op])
        proc = derive(F)
        report(f'derive-{op}', proc.tpl == EXPECT[op],
               ('the letters and rules of #166 §1-§2: ' if proc.tpl == EXPECT[op] else 'differ: ')
               + '; '.join(proc.rules_text()))
        words = reached(proc, R, None)
        bad = 0
        for W in words:
            own, kids = proc.children(W)
            if NB.CHILDREN[op](to_nb(W, op)) != (own, [to_nb(K, op) for K in kids]):
                bad += 1
        report(f'agree-{op}', bad == 0,
               f'{len(words)} words reached for n <= {R}, children and own sizes equal '
               f'those of nbe.py' + (f'; {bad} differ' if bad else ''))
        same = all(proc.root_term(n) == NB.nbe(NB.iterate(F, n), 10 ** 7) for n in range(1, NW + 1))
        sizes = [proc.nf_size(n)[0] for n in range(1, 6)]
        report(f'words-{op}', same,
               f'the tree rebuilds nf(F^n w) term for term, n <= {NW}; sizes n <= 5: '
               + ', '.join(map(str, sizes)))
        order = sorted(proc.rank, key=proc.rank.get)
        hand = {'A': ['Gk', 'Gv', 'Dk', 'Dv'], 'B': ['Gk', 'Dk']}[op]
        report(f'measure-{op}', proc.why is None and order == hand,
               f'the rules satisfy Lemma 3 for every level; order within a level '
               + ' < '.join(MAPS[op][k] for k in order) + ', K below every letter')
        inv = Invariant(words)
        p = inv.problem()
        nw, fail = closure(proc, inv, L) if not p else (0, p)
        mine = {to_nb(W, op) for W in inv.words(L)}
        hand_words = set(NB.words_with_invariants(op, L))
        name = 'I0-I3' if op == 'B' else 'J0, J2-J5'
        extra = {' '.join(t for t, _ in W[:2]) for W in hand_words - mine}
        if mine == hand_words:
            rel = f'the same words as {name} of #166 §4'
        else:
            rel = (f'they imply {name} of #166 §4: {len(hand_words - mine)} words of §4 lack them, '
                   f'all beginning with ' + ' or '.join(sorted(extra)) + ', as no word reached does')
        report(f'inv-{op}', inv.mode == 'peaks' and not fail and mine <= hand_words,
               f'the kinds repeat, so levels <= {L} only: invariants read off n <= {R} '
               f'are closed under the children on all {nw} words '
               f'with levels <= {L}; ' + rel
               + (f'; {len(mine - hand_words)} words lack {name}' if mine - hand_words else '')
               + (f'; {fail}' if fail else ''))


# Operators whose kinds never repeat along a word: closure at the level bound
# that the span gives, a direct check four levels higher, and the tree four
# iterates further, all of whose words must have the invariants.
SPAN = ['λx y z.y (x (x (λu.z))) z', 'λx y z.y (λu v.x (x z))']


def check_all_levels(R, L):
    ok, detail = True, []
    for s in SPAN:
        proc = derive(T.parse(s))
        words = reached(proc, R, None)
        inv = Invariant(words)
        good = inv.mode == 'span'
        if good:
            L0 = max(L, inv.span + max([1] + list(inv.minlev.values())))
            _, f1 = closure(proc, inv, L0)
            _, f2 = closure(proc, inv, L0 + 4)
            deep = reached(proc, R + 4, None)
            good = not f1 and not f2 and all(inv.holds(W) for W in deep)
        ok = ok and good
        detail.append(f'{s}: span {inv.span}, closed at levels <= {L0} and <= {L0 + 4}, '
                      f'all {len(deep)} words for n <= {R + 4} have the invariants'
                      if good else f'{s}: FAIL')
    base = derive(T.parse(SPAN[0]))
    s_, hd, temps = base.tpl['Dk']
    tpl = dict(base.tpl)
    tpl['Dk'] = (s_, hd, ((temps[0][0] * 2, temps[0][1]),) + temps[1:])
    try:
        mode = Invariant(reached(Process(base.ys, base.root, tpl), 3, 5000)).mode
    except (NB.Cycle, NB.TooMany, TooLong):
        mode = 'none'
    ok = ok and mode != 'span'
    detail.append(f'with D_(k-1) doubled on the argument of the first operator the kinds repeat '
                  f'and no all-levels claim is made ({mode} mode)')
    report('all-levels', ok, '; '.join(detail))


REFUSE = [
    ('λx y.y y', 'no nested call'),
    ('λx y.y (x y) (x (x y))', 'x occurs outside a nested call'),
    ('λx y.x (x y) y', 'a call of level n-1 is applied'),
    ('λx y.y (x (x (λz.z z)))', 'an argument is not a word'),
    ('λx.x (x x)', 'fewer than two variables'),
]


def check_refusals():
    bad = []
    for s, why in REFUSE:
        try:
            derive(T.parse(s))
            bad.append(f'{s} derived')
        except Unsupported as e:
            if why not in str(e):
                bad.append(f'{s}: {e}')
    report('refusals', not bad, f'{len(REFUSE)} operators refused with the expected reason'
           + (f'; {bad}' if bad else ''))


def mutate(tpl, kind):
    t = {k: v for k, v in tpl.items()}
    if kind == 'K keeps its argument':
        t['K'] = (1, 'X', (((), 0),))
    elif kind == 'D_(k-1) on the argument becomes D_k':
        s, hd, temps = t['Dk']
        t['Dk'] = (s, hd, temps[:-1] + (((('Dk', 0),), 0),))
    elif kind == 'G_k and D_(k-1) swap places':
        s, hd, temps = t['Dk']
        (l, b), rest = temps[0], temps[1:]
        t['Dk'] = (s, hd, ((l[::-1], b),) + rest)
    elif kind == 'the rest is passed bare':
        s, hd, temps = t['Gk']
        t['Gk'] = (s, hd, temps + (((), 'X'),))
    return t


MUTATIONS = ['K keeps its argument', 'D_(k-1) on the argument becomes D_k',
             'G_k and D_(k-1) swap places', 'the rest is passed bare']


def check_mutations(R, L):
    caught, detail = 0, []
    for op in 'AB':
        base = derive(T.parse(OPS[op]))
        for mk in MUTATIONS:
            if mk == 'K keeps its argument' and op == 'B':
                continue
            tpl = mutate(base.tpl, mk)
            proc = Process(base.ys, base.root, tpl)
            why = None
            if proc.why or not proc.rank:
                why = f'measure ({proc.why})'
            else:
                try:
                    words = reached(proc, R, 5000)
                    inv = Invariant(words)
                    p = inv.problem()
                    if p:
                        why = f'invariants ({p})'
                    else:
                        _, fail = closure(proc, inv, L)
                        if fail:
                            why = 'closure'
                except TooLong:
                    why = f'a word longer than {MAXLEN} letters'
                except NB.Cycle:
                    why = 'cycle'
                except NB.TooMany:
                    why = 'over 5000 words'
                except Unsupported as e:
                    why = str(e)
            caught += why is not None
            detail.append(f'{op}: {mk}: ' + (why or 'NOT caught'))
    report('mutations', caught == len(detail), f'{caught} of {len(detail)} caught: ' + '; '.join(detail))


# A level step 0 (#176). Read with the signs of the steps, the invariants of
# this operator have a step 0. Invariant.holds accepts Dv1 repeated any number
# of times, but Invariant.words builds no word with a step 0, so a closure on
# its words checks only part of the invariants. It passes, although a word
# reached for n = R + 1 lacks them. The size run must not report it as closed.
STEP0 = 'λx y z u.y (x (x z)) (λv.u)'


def has_step0(W):
    return any(d == 0 for _, _, d, _ in shape_of_word(W)[0])


def check_step0(R, L):
    proc = derive(T.parse(STEP0))
    words = reached(proc, R, None)
    verdict, _ = invariants(proc, words, L)
    inv = Invariant(words, 'sign')
    rep = [m for m in range(1, 40) if inv.holds((('Dv', 1),) * m, L)]
    built = inv.words(L)
    _, fail = closure(proc, inv, L)
    deep = reached(proc, R + 1, None)
    lack = [W for W in deep if not inv.holds(W)]
    ok = (0 in inv.steps and rep == list(range(1, 40)) and not any(map(has_step0, built))
          and not fail and bool(lack) and verdict.startswith('closure not run'))
    worst = max(lack, key=len) if lack else ()
    if all(kd == 'K' for kd, _ in worst):
        worst = f'a run of {len(worst)} K'
    else:
        worst = f'{len(worst)} letters, {fmt(worst[:3])} …'
    report('step0', ok,
           f'{STEP0}, signs of the steps: the invariants have a level step 0 and accept Dv1 '
           f'repeated 1 to {len(rep)} times; their enumeration builds {len(built)} words at levels '
           f'<= {L}, none with a step 0, and a closure on them '
           + (f'fails: {fail}' if fail else 'passes')
           + f'; {len(lack)} of the {len(deep)} words reached for n <= {R + 1} '
           + ('lacks' if len(lack) == 1 else 'lack') + ' them'
           + (f', the longest {worst}' if lack else '')
           + f'; size run: {verdict}')


# ------------------------------------------------------------------- runs

def sizes_run(cfg):
    out = open(cfg.out, 'w') if cfg.out else sys.stdout
    t0, count = time.time(), 0
    for n in cfg.sizes:
        for i, F in enumerate(C.normals(n, 0)):
            if i % cfg.of != cfg.shard or not has_nested_call(F):
                continue
            res, _ = run_operator(F, cfg.reach, cfg.closure, cfg.nwords, cfg.cap)
            count += 1
            cols = [res.get(k, '-') for k in ('derive', 'need', 'measure', 'words', 'finite', 'invariants', 'route')]
            print('\t'.join([str(n), C.show(F)] + cols), file=out, flush=True)
    print(f'# {count} operators with a nested call; {time.time() - t0:.0f}s', file=out, flush=True)


def recheck(cfg):
    """For every operator that a size run closes at all levels: closure four
    levels above the bound of Lemma S, and every word for n <= R + 4 has the
    invariants read off n <= R."""
    good = bad = 0
    for line in open(cfg.recheck):
        r = line.rstrip('\n').split('\t')
        if len(r) < 8 or not r[7].startswith('closed at all'):
            continue
        proc = derive(T.parse(r[1]))
        inv = Invariant(reached(proc, cfg.reach, cfg.cap))
        L0 = max(cfg.closure, inv.span + max([1] + list(inv.minlev.values())))
        _, fail = closure(proc, inv, L0 + 4)
        deep = reached(proc, cfg.reach + 4, None)
        if fail or not all(inv.holds(W) for W in deep):
            bad += 1
            print(f'FAIL {r[1]}: {fail or "a word for n <= R + 4 lacks the invariants"}', flush=True)
        else:
            good += 1
    print(f'{good} operators rechecked, {bad} failures')
    return 1 if bad else 0


def has_nested_call(F):
    """F = λx.B and x occurs in B as x (x S) with x not free in S."""
    if F[0] != 'l':
        return False

    def walk(t, j):
        if t[0] == 'v':
            return False
        if t[0] == 'l':
            return walk(t[1], j + 1)
        f, a = t[1], t[2]
        if f == ('v', j) and a[0] == 'a' and a[1] == ('v', j) and not C.free_in(a[2], j):
            return True
        return walk(f, j) or walk(a, j)
    return walk(F[1], 0)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator')
    ap.add_argument('--explain', action='store_true')
    ap.add_argument('--sizes', type=int, nargs='+')
    ap.add_argument('--out')
    ap.add_argument('--shard', type=int, default=0)
    ap.add_argument('--of', type=int, default=1)
    ap.add_argument('--reach', type=int, default=6)
    ap.add_argument('--closure', type=int, default=3)
    ap.add_argument('--nwords', type=int, default=4)
    ap.add_argument('--cap', type=int, default=20000)
    ap.add_argument('--recheck')
    cfg = ap.parse_args()
    if cfg.recheck:
        return recheck(cfg)
    if cfg.sizes:
        cfg.nwords = min(cfg.nwords, 3)
        sizes_run(cfg)
        return 0
    if cfg.operator:
        F = T.parse(cfg.operator)
        res, proc = run_operator(F, cfg.reach, cfg.closure, cfg.nwords, cfg.cap)
        if cfg.explain and proc:
            for line in proc.rules_text():
                print('  ' + line)
        for k, v in res.items():
            print(f'{k:10s} {v}')
        return 0
    t0 = time.time()
    check_known(cfg.reach, cfg.closure, cfg.nwords)
    check_all_levels(cfg.reach, cfg.closure)
    check_refusals()
    check_mutations(min(cfg.reach, 5), cfg.closure)
    check_step0(min(cfg.reach, 5), cfg.closure)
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
