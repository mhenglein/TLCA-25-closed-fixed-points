#!/usr/bin/env python3
"""Template certificate for closed β-normal operators (issue #157).

For F = λx.B and a fresh variable p, the certificate proves that every iterate
Fⁿ p with n ≥ 1 has a normal form containing p. Lemma O of the census then
gives F infinitely many fixed classes. notes/template-iterates.md has the proof.

Slots. Slot 0 is G. Its value at level n is the normal form of Fⁿ⁻¹ p. Every
other slot s has an arity k and a key: a term whose free variables are its k
parameters and which may contain occurrences t⟨A₁ … A_j⟩ of earlier slots t,
one argument per parameter of t. The value of s at level n is the normal form
of its key after each occurrence t⟨A⟩ is replaced by the level-n value of t
with A for its parameters.

Template. T is B with each maximal call x A₁ … A_j replaced by an occurrence of
a slot whose key is the call with G for x and its free variables as parameters,
and with G for every other occurrence of x.

Step. The value of G at level n + 1 is T with level-n values. For every other
slot, put T for G and the level-(n+1) expression of each earlier slot into its
key, and normalize, treating the level-n slots as opaque. A slot occurrence
applied to an argument, or given an argument that could create a redex, is
folded into a new slot whose key is that subterm. Flags record facts about the
value of a slot at every level: its head is p or a given parameter, a set of
parameters that never occur applied, and whether p occurs. They start from the
values at level 1 and are weakened until the step preserves them.

Usage:
  python3 experiments/small-census/template.py
      certify the twenty operators of notes/passive-shapes.md §6 and
      λx y.y (x x (λz.y) x), replay their first iterates, and check that the
      ten operators of size 12 with a divergent iterate get no certificate;
      PASS or FAIL
  python3 experiments/small-census/template.py --describe FILE
      for each operator listed in FILE: uses of x, sizes of F p .. F⁴ p,
      template result and a rough group
  python3 experiments/small-census/template.py --mutations
      run six deliberate bugs on all closed normal operators up to size 9 and
      the ten divergent ones; PASS if a certificate or replay catches each
  python3 experiments/small-census/template.py --operator 'λx y.y (x x) x'
      print the certificate of one operator
  python3 experiments/small-census/template.py --sizes 1-12 --shard 0/8 --out FILE
      run every closed normal operator of these sizes, with a replay of each
      certificate, and write one line per operator
  python3 experiments/small-census/template.py --crosscheck OUT... --verdicts V...
      compare the lines with census verdicts (census.py --verdicts); add
      --open FILE to write the operators that both leave open
"""
import argparse
import heapq
import importlib.util
import pathlib
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('census', HERE / 'census.py')
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)

sys.setrecursionlimit(1_000_000)

P = ('p',)
G = 0

# Deliberate bugs for --mutations; None in normal runs.
MUTATION = None


class Fail(Exception):
    pass


# ------------------------------------------------------------------ terms
# ('v', i) a bound variable (de Bruijn), ('l', body), ('a', fun, arg),
# ('p',) the free variable p, ('s', sid, args) an occurrence of slot sid.
# Slot values have free variables 0 .. k-1 for their k parameters.

def size(t):
    tag = t[0]
    if tag == 'v' or tag == 'p':
        return 1
    if tag == 'l':
        return 1 + size(t[1])
    if tag == 'a':
        return 1 + size(t[1]) + size(t[2])
    return 1 + sum(size(a) for a in t[2])


def shift(t, d, c=0):
    tag = t[0]
    if tag == 'v':
        return ('v', t[1] + d) if t[1] >= c else t
    if tag == 'l':
        return ('l', shift(t[1], d, c + 1))
    if tag == 'a':
        return ('a', shift(t[1], d, c), shift(t[2], d, c))
    if tag == 's':
        return ('s', t[1], tuple(shift(a, d, c) for a in t[2]))
    return t


def subst(t, j, s):
    tag = t[0]
    if tag == 'v':
        return s if t[1] == j else t
    if tag == 'l':
        return ('l', subst(t[1], j + 1, shift(s, 1, 0)))
    if tag == 'a':
        return ('a', subst(t[1], j, s), subst(t[2], j, s))
    if tag == 's':
        if MUTATION == 'subst':
            return t
        return ('s', t[1], tuple(subst(a, j, s) for a in t[2]))
    return t


def beta(body, arg):
    return shift(subst(body, 0, shift(arg, 1, 0)), -1, 0)


def inst(val, args):
    """Replace the parameters 0 .. k-1 of val by args (simultaneously)."""
    k = len(args)
    if k == 0:
        return val

    def go(t, d):
        tag = t[0]
        if tag == 'v':
            i = t[1]
            if i < d:
                return t
            assert i - d < k, 'free variable beyond the parameters'
            if MUTATION == 'shift':
                return args[i - d]
            return shift(args[i - d], d, 0) if d else args[i - d]
        if tag == 'l':
            return ('l', go(t[1], d + 1))
        if tag == 'a':
            return ('a', go(t[1], d), go(t[2], d))
        if tag == 's':
            return ('s', t[1], tuple(go(a, d) for a in t[2]))
        return t

    return go(val, 0)


def param_counts(t, k):
    """Free occurrences of each parameter 0 .. k-1 in t."""
    counts = [0] * k
    stack = [(t, 0)]
    while stack:
        u, d = stack.pop()
        tag = u[0]
        if tag == 'v':
            if 0 <= u[1] - d < k:
                counts[u[1] - d] += 1
        elif tag == 'l':
            stack.append((u[1], d + 1))
        elif tag == 'a':
            stack.append((u[1], d))
            stack.append((u[2], d))
        elif tag == 's':
            stack.extend((a, d) for a in u[2])
    return counts


def inst_size(val, args):
    """size(inst(val, args)), computed without building the term."""
    counts = param_counts(val, len(args))
    return size(val) + sum(c * (size(a) - 1) for c, a in zip(counts, args) if c)


def inst_vals(t, vals, limit):
    """Replace each occurrence s⟨A⟩ in t by vals[s] with the replaced A for its
    parameters. Raise Fail('size') before building a subterm of more than limit
    nodes."""
    meta = {}

    def go(u):
        tag = u[0]
        if tag == 's':
            args = [go(a) for a in u[2]]
            sid = u[1]
            if sid not in meta:
                meta[sid] = (size(vals[sid]), param_counts(vals[sid], len(args)))
            vs, counts = meta[sid]
            n = vs + sum(c * (m - 1) for c, (_, m) in zip(counts, args) if c)
            if n > limit:
                raise Fail('size')
            return inst(vals[sid], tuple(a for a, _ in args)), n
        if tag == 'l':
            b, n = go(u[1])
            if n + 1 > limit:
                raise Fail('size')
            return ('l', b), n + 1
        if tag == 'a':
            f, n1 = go(u[1])
            x, n2 = go(u[2])
            if n1 + n2 + 1 > limit:
                raise Fail('size')
            return ('a', f, x), n1 + n2 + 1
        return u, 1

    return go(t)[0]


def free_vars(t, d=0, acc=None):
    if acc is None:
        acc = set()
    tag = t[0]
    if tag == 'v':
        if t[1] >= d:
            acc.add(t[1] - d)
    elif tag == 'l':
        free_vars(t[1], d + 1, acc)
    elif tag == 'a':
        free_vars(t[1], d, acc)
        free_vars(t[2], d, acc)
    elif tag == 's':
        for a in t[2]:
            free_vars(a, d, acc)
    return acc


def rename(t, mp, d=0):
    """Rename the free variables of t by mp (index at the root -> new index)."""
    tag = t[0]
    if tag == 'v':
        return ('v', mp[t[1] - d] + d) if t[1] >= d else t
    if tag == 'l':
        return ('l', rename(t[1], mp, d + 1))
    if tag == 'a':
        return ('a', rename(t[1], mp, d), rename(t[2], mp, d))
    if tag == 's':
        return ('s', t[1], tuple(rename(a, mp, d) for a in t[2]))
    return t


def spine(t):
    args = []
    while t[0] == 'a':
        args.append(t[2])
        t = t[1]
    args.reverse()
    return t, args


def rebuild(h, args):
    for a in args:
        h = ('a', h, a)
    return h


def slots_in(t, acc=None):
    if acc is None:
        acc = set()
    tag = t[0]
    if tag == 'l':
        slots_in(t[1], acc)
    elif tag == 'a':
        slots_in(t[1], acc)
        slots_in(t[2], acc)
    elif tag == 's':
        acc.add(t[1])
        for a in t[2]:
            slots_in(a, acc)
    return acc


def is_normal(t):
    """Plain β-normality of a term without slots."""
    tag = t[0]
    if tag == 'l':
        return is_normal(t[1])
    if tag == 'a':
        h, args = spine(t)
        return h[0] != 'l' and all(is_normal(a) for a in args)
    assert tag != 's'
    return True


def has_p_plain(t):
    tag = t[0]
    if tag == 'p':
        return True
    if tag == 'l':
        return has_p_plain(t[1])
    if tag == 'a':
        return has_p_plain(t[1]) or has_p_plain(t[2])
    return False


def show(t, nslot=None):
    """Named form. Free variables of a slot value print as a, b, c, ...;
    p prints as p and slot occurrences as s3⟨…⟩ (G for slot 0)."""
    names = 'yzuvwqrstfgh'
    params = 'abcdejk'

    def go(t, ctx):
        tag = t[0]
        if tag == 'p':
            return 'p'
        if tag == 'v':
            i = t[1]
            return ctx[-1 - i] if i < len(ctx) else params[i - len(ctx)] if i - len(ctx) < len(params) else f'#{i - len(ctx)}'
        if tag == 's':
            nm = 'G' if t[1] == G else f's{t[1]}'
            if not t[2]:
                return nm
            return nm + '⟨' + ', '.join(go(a, ctx) for a in t[2]) + '⟩'
        if tag == 'l':
            vs = []
            while t[0] == 'l':
                n = names[len(ctx) % len(names)] + ('' if len(ctx) < len(names) else str(len(ctx)))
                vs.append(n)
                ctx = ctx + [n]
                t = t[1]
            return 'λ' + ' '.join(vs) + '.' + go(t, ctx)
        f, a = t[1], t[2]
        fs = go(f, ctx)
        if f[0] == 'l':
            fs = '(' + fs + ')'
        s = go(a, ctx)
        if a[0] in ('l', 'a'):
            s = '(' + s + ')'
        return fs + ' ' + s

    return go(t, [])


# ------------------------------------------------------------------ flags
# A flag triple (head, unapplied, has_p) for a slot of arity k says, for its
# value V at every level: head 'P' means V = p B₁ … B_j; head ('param', m)
# means V = a_m B₁ … B_j with a_m parameter m; head None says nothing.
# unapplied is a set of parameters that never occur applied in V. has_p says
# that p occurs in V.

def neutral(t, flags):
    """The instance of the normal term t is not an abstraction."""
    tag = t[0]
    if tag in ('v', 'a', 'p'):
        return True
    if tag == 'l':
        return False
    if MUTATION == 'neutral':
        return True
    h = flags[t[1]][0]
    if h == 'P':
        return True
    if h is not None:
        return neutral(t[2][h[1]], flags)
    return False


def safe_args(sid, args, flags):
    """Placing args for the parameters of the slot creates no redex."""
    if MUTATION == 'unapplied':
        return True
    un = flags[sid][1]
    return all(m in un or neutral(a, flags) for m, a in enumerate(args))


def is_safe(t, flags):
    """t has no redex, and its instance has none, given the flags."""
    tag = t[0]
    if tag in ('v', 'p'):
        return True
    if tag == 'l':
        return is_safe(t[1], flags)
    if tag == 's':
        return all(is_safe(a, flags) for a in t[2]) and safe_args(t[1], t[2], flags)
    h, args = spine(t)
    if h[0] == 'l':
        return False
    if h[0] == 's' and not (is_safe(h, flags) and neutral(h, flags)):
        return False
    return all(is_safe(a, flags) for a in args)


def head_of(t, flags):
    if t[0] == 'l':
        return None
    h, _ = spine(t)
    if h[0] == 'p':
        return 'P'
    if h[0] == 'v':
        return ('param', h[1])
    if h[0] == 's':
        f = flags[h[1]][0]
        if f == 'P':
            return 'P'
        if f is not None:
            return head_of(h[2][f[1]], flags)
    return None


def may_head(t, i, flags):
    """May the instance of t be variable i, or an application with head i?"""
    tag = t[0]
    if tag == 'v':
        return t[1] == i
    if tag in ('l', 'p'):
        return False
    if tag == 'a':
        return may_head(spine(t)[0], i, flags)
    f = flags[t[1]][0]
    if f == 'P':
        return False
    if f is not None:
        return may_head(t[2][f[1]], i, flags)
    return any(i in free_vars(a) for a in t[2])


def applied_in(t, i, flags):
    """May variable i (free at the root of t) occur applied in the instance of t?"""
    tag = t[0]
    if tag in ('v', 'p'):
        return False
    if tag == 'l':
        return applied_in(t[1], i + 1, flags)
    if tag == 'a':
        return (may_head(t[1], i, flags) or applied_in(t[1], i, flags)
                or applied_in(t[2], i, flags))
    un = flags[t[1]][1]
    for m, a in enumerate(t[2]):
        if applied_in(a, i, flags):
            return True
        if m not in un and may_head(a, i, flags):
            return True
    return False


def has_p(t, flags):
    """p occurs in the instance of t (arguments of slots are not counted)."""
    tag = t[0]
    if tag == 'p':
        return True
    if tag == 'v':
        return False
    if tag == 'l':
        return has_p(t[1], flags)
    if tag == 'a':
        return has_p(t[1], flags) or has_p(t[2], flags)
    if MUTATION == 'has_p':
        return True
    return flags[t[1]][2]


def term_flags(t, k, flags):
    return (head_of(t, flags),
            frozenset(m for m in range(k) if not applied_in(t, m, flags)),
            has_p(t, flags))


def meet(a, b):
    return (a[0] if a[0] == b[0] else None, a[1] & b[1], a[2] and b[2])


def weaker_or_equal(a, b):
    """Flags a claim no more than flags b."""
    return (a[0] is None or a[0] == b[0]) and a[1] <= b[1] and (not a[2] or b[2])


# ------------------------------------------------------------ normalizing

class Normalizer:
    """Normal-order normalization of terms whose slots are opaque. A slot
    occurrence that is applied, or whose arguments could create a redex, is
    folded into a new slot by `fold`."""

    def __init__(self, system, fuel, cap):
        self.sys = system
        self.fuel = fuel
        self.cap = cap

    def tick(self, t):
        self.fuel -= 1
        if self.fuel < 0:
            raise Fail('fuel')
        if self.fuel % 16 == 0 and size(t) > self.cap:
            raise Fail('size')

    def norm(self, t):
        tag = t[0]
        if tag == 'l':
            return ('l', self.norm(t[1]))
        if tag in ('v', 'p'):
            return t
        h, args = spine(t)
        while h[0] == 'l' and args:
            if inst_size(h[1], (args[0],)) > self.cap:
                raise Fail('size')
            t = rebuild(beta(h[1], args[0]), args[1:])
            self.tick(t)
            h, args = spine(t)
        if h[0] == 'l':
            return ('l', self.norm(h[1]))
        if h[0] in ('v', 'p'):
            return rebuild(h, [self.norm(a) for a in args])
        flags = self.sys.flags
        occ = self.norm_occ(h)
        i = 0
        while i < len(args):
            if neutral(occ, flags):
                return rebuild(occ, [self.norm(a) for a in args[i:]])
            occ = self.sys.fold(('a', occ, self.norm(args[i])))
            i += 1
        return occ

    def norm_occ(self, occ):
        args = tuple(self.norm(a) for a in occ[2])
        o = ('s', occ[1], args)
        if safe_args(occ[1], args, self.sys.flags):
            return o
        key = self.sys.slots[occ[1]].key
        if key is not None and key[0] == 's':
            # The slot only substitutes into an earlier slot: substitute
            # into that one instead, so that keys do not stack.
            if inst_size(key, args) > self.cap:
                raise Fail('size')
            return self.norm_occ(inst(key, args))
        return self.sys.fold(o)


def nf_plain(t, fuel, cap):
    """Normal form of a term without slots, or None."""
    n = Normalizer(None, fuel, cap)
    try:
        r = n.norm(t)
    except Fail:
        return None
    except RecursionError:
        return None
    return r if size(r) <= cap else None


# ------------------------------------------------------------- the system

class Slot:
    __slots__ = ('sid', 'arity', 'key', 'v1', 'flags1')


class System:
    def __init__(self, F, cfg):
        assert F[0] == 'l'
        self.F = F
        self.cfg = cfg
        self.slots = []
        self.index = {}
        self.flags = {}
        g = Slot()
        g.sid, g.arity, g.key, g.v1 = G, 0, None, P
        g.flags1 = term_flags(P, 0, {})
        self.slots.append(g)
        self.flags[G] = g.flags1
        self.T = self.template(F[1])
        self.expr = None
        self.rounds = 0

    # ---------------------------------------------------------- slots
    def fold(self, Y):
        fv = sorted(free_vars(Y))
        key = rename(Y, {j: m for m, j in enumerate(fv)})
        sid = self.index.get(key)
        if sid is None:
            sid = self.new_slot(key, len(fv))
        return ('s', sid, tuple(('v', j) for j in fv))

    def new_slot(self, key, k):
        cfg = self.cfg
        if len(self.slots) >= cfg.max_slots:
            raise Fail('slots')
        if size(key) > cfg.key_cap:
            raise Fail('key size')
        try:
            t = inst_vals(key, {s.sid: s.v1 for s in self.slots}, cfg.base_cap)
        except Fail:
            raise Fail('base')
        v = nf_plain(t, cfg.base_fuel, cfg.base_cap)
        if v is None:
            raise Fail('base')
        s = Slot()
        s.sid, s.arity, s.key, s.v1 = len(self.slots), k, key, v
        s.flags1 = term_flags(v, k, {})
        self.slots.append(s)
        self.index[key] = s.sid
        self.flags[s.sid] = s.flags1
        return s.sid

    # ------------------------------------------------------- template
    def template(self, B):
        def call(t, d):
            def rx(u, e):
                tag = u[0]
                if tag == 'v':
                    return ('s', G, ()) if u[1] == d + e else u
                if tag == 'l':
                    return ('l', rx(u[1], e + 1))
                if tag == 'a':
                    return ('a', rx(u[1], e), rx(u[2], e))
                return u
            return self.fold(rx(t, 0))

        def go(t, d):
            tag = t[0]
            if tag == 'v':
                return ('s', G, ()) if t[1] == d else t
            if tag == 'l':
                return ('l', go(t[1], d + 1))
            h, args = spine(t)
            if h == ('v', d):
                return call(t, d)
            return rebuild(go(h, d), [go(a, d) for a in args])

        return go(B, 0)

    # ----------------------------------------------------------- step
    def round(self):
        """Compute the level-(n+1) expression of every needed slot under the
        current flags. Returns the expressions."""
        cfg = self.cfg
        needed, heap = set(), []

        def need(sid):
            if sid in needed:
                return
            needed.add(sid)
            heapq.heappush(heap, sid)
            if sid != G:
                for t in slots_in(self.slots[sid].key):
                    need(t)

        for t in slots_in(self.T):
            need(t)
        expr = {}
        while heap:
            sid = heapq.heappop(heap)
            if sid == G:
                e = self.T
            else:
                n = Normalizer(self, cfg.fuel, cfg.cap)
                # θ: the key with the level-(n+1) expression of each slot.
                e = n.norm(inst_vals(self.slots[sid].key, expr, cfg.cap))
                if size(e) > cfg.cap:
                    raise Fail('size')
            expr[sid] = e
            for t in slots_in(e):
                need(t)
        return expr

    def certify(self):
        """Return True when the flags are stable; raise Fail otherwise."""
        for r in range(self.cfg.max_rounds):
            self.rounds = r + 1
            expr = self.round()
            # Compute every new triple under the flags of this round, then
            # weaken them all together.
            new = {sid: meet(self.flags[sid], term_flags(e, self.slots[sid].arity, self.flags))
                   for sid, e in expr.items()}
            changed = any(new[sid] != self.flags[sid] for sid in new) and MUTATION != 'stable'
            if changed:
                self.flags.update(new)
            else:
                self.expr = expr
                if not all(is_safe(e, self.flags) for e in expr.values()):
                    raise Fail('unsafe')
                if not has_p(self.T, self.flags):
                    raise Fail('no p')
                return True
        raise Fail('rounds')

    # --------------------------------------------------------- replay
    def replay(self, levels, fuel, cap):
        """Instantiate the certificate at levels 1 .. levels and compare with
        direct normalization by census.py. Returns (status, last level)."""
        expr = self.expr
        vals = {sid: self.slots[sid].v1 for sid in expr}
        Fn = ('v', 0)
        for n in range(1, levels + 1):
            Fn = ('a', self.F, Fn)
            for sid, v in vals.items():
                s = self.slots[sid]
                if not is_normal(v):
                    return f'FAIL value of slot {sid} at level {n} is not normal', n
                if not weaker_or_equal(self.flags[sid], term_flags(v, s.arity, {})):
                    return f'FAIL flags of slot {sid} at level {n}', n
                if sid != G and n > 1:
                    try:
                        direct = nf_plain(inst_vals(s.key, vals, cap), fuel, cap)
                    except Fail:
                        direct = None
                    if direct is None:
                        return 'INCOMPLETE', n - 1
                    if direct != v:
                        return f'FAIL key of slot {sid} at level {n}', n
            try:
                Tn = inst_vals(self.T, vals, cap)
            except Fail:
                return 'INCOMPLETE', n - 1
            if not is_normal(Tn) or not has_p_plain(Tn):
                return f'FAIL template at level {n}', n
            d = C.normalize(Fn, fuel, cap)
            if d is None:
                return 'INCOMPLETE', n - 1
            if d != to_census(Tn):
                return f'FAIL iterate {n} differs from the template', n
            if n < levels:
                new = {}
                for sid in expr:
                    try:
                        new[sid] = inst_vals(expr[sid], vals, cap)
                    except Fail:
                        return 'INCOMPLETE', n
                vals = new
        return 'PASS', levels

    def report(self):
        lines = [f'T = {show(self.T)}']
        for sid in sorted(self.expr):
            s = self.slots[sid]
            h, un, hp = self.flags[sid]
            fl = []
            if h == 'P':
                fl.append('head p')
            elif h is not None:
                fl.append(f'head {"abcdejk"[h[1]]}')
            if un:
                fl.append('never applied: ' + ' '.join('abcdejk'[m] for m in sorted(un)))
            if hp:
                fl.append('contains p')
            name = 'G' if sid == G else f's{sid}'
            key = 'value of Fⁿ⁻¹ p' if sid == G else show(s.key)
            lines.append(f'{name} (arity {s.arity}) key {key}; level 1: {show(s.v1)}; '
                         f'next: {show(self.expr[sid])}; flags: {", ".join(fl) or "none"}')
        return '\n'.join(lines)


def to_census(t, d=0):
    """Concrete term with p -> census term with p the variable just outside."""
    tag = t[0]
    if tag == 'p':
        return ('v', d)
    if tag == 'v':
        return t
    if tag == 'l':
        return ('l', to_census(t[1], d + 1))
    return ('a', to_census(t[1], d), to_census(t[2], d))


def run(F, cfg):
    """Certificate status of the closed normal operator F: ('CERT', system) or
    ('NONE', reason)."""
    if F[0] != 'l':
        return 'NONE', 'not an abstraction', None
    try:
        sysm = System(F, cfg)
        sysm.certify()
    except Fail as e:
        return 'NONE', str(e), None
    except RecursionError:
        return 'NONE', 'recursion', None
    return 'CERT', '', sysm


# --------------------------------------------------------------- parsing

def parse(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').replace('.', ' . ').replace('λ', ' λ ').split()
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def term(env):
        if peek() == 'λ':
            take()
            names = []
            while peek() != '.':
                names.append(take())
            take()
            body = term(env + names)
            for _ in names:
                body = ('l', body)
            return body
        t = atom(env)
        while peek() not in (None, ')'):
            t = ('a', t, atom(env))
        return t

    def atom(env):
        tok = take()
        if tok == '(':
            t = term(env)
            assert take() == ')'
            return t
        assert tok in env, f'free variable {tok} in {s}'
        return ('v', env[::-1].index(tok))

    t = term([])
    assert pos == len(toks), s
    return t


# ------------------------------------------------------------------ main

TWENTY = [
    'λx y.y (x (λz.y)) (x y)',
    'λx y.y (x (x (λz.y y)))',
    'λx y.y (x (x (λz.y) y))',
    'λx y.y (x (y (x (λz.y))))',
    'λx y.y (x (x (λz.y))) y',
    'λx y.y (x (x (x (λz.y))))',
    'λx y.y (x (x (λz.y) x))',
    'λx y.y (x (x (λz.y)) x)',
    'λx y.y y (x (x (λz.y)))',
    'λx y.y (x (x (λz.y))) x',
    'λx y.y x (x (λz.y y))',
    'λx y.y x (x (x (λz.y)))',
    'λx y.y (x x (λz.y)) x',
    'λx y.y (x x) (λz.y) x',
    'λx y.y (x x) x (λz.y)',
    'λx y.y (λz.y) (x x) x',
    'λx y.y (λz.y) x (x x)',
    'λx y.y x (x x (λz.y))',
    'λx y.y x (x x) (λz.y)',
    'λx y.y x (λz.y) (x x)',
]

# Operators of size 12 whose second or fourth iterate has no normal form
# (notes/passive-shapes.md §6), and λx y.y (x x (λz.y y)), whose F p (F p)
# reduces to a term containing itself under an abstraction: a certificate for
# any of them would be wrong.
DIVERGENT = [
    'λx y.y y (x x) (λz.y)',
    'λx y.y y (x x (λz.y))',
    'λx y.y y (λz.y) (x x)',
    'λx y.y (λz.y y) (x x)',
    'λx y.y (λz.y) (y (x x))',
    'λx y.y (λz.y) y (x x)',
    'λx y.y (x x) (λz.y y)',
    'λx y.y (x x) (y (λz.y))',
    'λx y.y (x x) (x (λz.y))',
    'λx y.y (x x (λz.y y))',
]

# The other operator of size 12 with only the dichotomy. Its iterates
# normalize, and the certificate settles it independently of the Θ argument.
EXTRA = ['λx y.y (x x (λz.y) x)']


MUTATIONS = {
    'neutral': 'every slot occurrence counts as neutral',
    'unapplied': 'every argument of a slot counts as safe',
    'stable': 'the flags of level 1 are kept without checking the step',
    'subst': 'β-reduction does not substitute into the arguments of slots',
    'shift': 'arguments of slots are not shifted under binders',
    'has_p': 'every slot counts as containing p',
}


def mutation_tests(cfg):
    """Run each deliberate bug on the divergent operators and on every
    closed normal operator up to size 9, and report what catches it."""
    global MUTATION
    ops = [F for n in range(1, 10) for F in C.normals(n, 0)]
    missed = []
    for name, what in MUTATIONS.items():
        MUTATION = name
        div = sum(run(parse(s), cfg)[0] == 'CERT' for s in DIVERGENT)
        fails, certs, example = 0, 0, ''
        for F in ops:
            st, _, sysm = run(F, cfg)
            if st != 'CERT':
                continue
            certs += 1
            try:
                rep, _ = sysm.replay(cfg.levels, cfg.replay_fuel, cfg.replay_cap)
            except (AssertionError, RecursionError) as e:
                rep = f'FAIL {type(e).__name__}'
            if rep.startswith('FAIL'):
                fails += 1
                example = example or f'{C.show(F)}: {rep}'
        caught = div > 0 or fails > 0
        print(f'{"caught" if caught else "MISSED"} {name} ({what}): {div} divergent operators '
              f'certified, {fails} of {certs} replays fail; {example}')
        if not caught:
            missed.append(name)
    MUTATION = None
    print('PASS' if not missed else 'FAIL')
    return 1 if missed else 0


def x_uses(F):
    """Uses of the input x in the body of F = λx.B: maximal calls, bare
    occurrences, and calls with an abstraction among their arguments."""
    uses = {'calls': 0, 'bare': 0, 'abstraction': 0}

    def go(t, d):
        tag = t[0]
        if tag == 'v':
            uses['bare'] += t[1] == d
        elif tag == 'l':
            go(t[1], d + 1)
        elif tag == 'a':
            h, args = spine(t)
            if h == ('v', d):
                uses['calls'] += 1
                uses['abstraction'] += any(a[0] == 'l' for a in args)
            else:
                go(h, d)
            for a in args:
                go(a, d)

    go(F[1], 0)
    return uses


def describe(cfg):
    """One line per operator of a file: uses of x, the sizes of the normal
    forms of F p .. F⁴ p within the replay bounds (- when not found), the
    template result and a group."""
    for line in open(cfg.describe):
        term = line.strip()
        if not term:
            continue
        F = parse(term)
        u = x_uses(F)
        sizes, Fn = [], ('v', 0)
        for n in range(1, 5):
            Fn = ('a', F, Fn)
            d = C.normalize(Fn, cfg.replay_fuel, cfg.replay_cap)
            sizes.append(str(C.size(d)) if d is not None else '-')
            if d is None:
                break
        st, why, _ = run(F, cfg)
        if '-' in sizes:
            group = f'no normal F^{len(sizes)} p within the bounds'
        elif u['abstraction']:
            group = 'abstraction argument'
        else:
            group = 'other'
        print(f'{term}\tcalls {u["calls"]}, bare {u["bare"]}, with abstraction {u["abstraction"]}'
              f'\titerates {" ".join(sizes)}\ttemplate {st} {why}\t{group}')
    return 0


def config(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--operator', default=None)
    ap.add_argument('--mutations', action='store_true', help='check that deliberate bugs are caught')
    ap.add_argument('--describe', default=None, help='FILE: describe each operator listed in FILE')
    ap.add_argument('--sizes', default=None, help='a-b: run every closed normal operator of these sizes')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--out', default=None)
    ap.add_argument('--crosscheck', nargs='*', default=None)
    ap.add_argument('--verdicts', nargs='*', default=None)
    ap.add_argument('--open', default=None,
                    help='with --crosscheck: write the operators that the census leaves unsettled '
                         'and the template does not certify, and require a template line for '
                         'every census verdict')
    ap.add_argument('--max-slots', type=int, default=40)
    ap.add_argument('--max-rounds', type=int, default=30)
    ap.add_argument('--fuel', type=int, default=3000)
    ap.add_argument('--cap', type=int, default=3000)
    ap.add_argument('--key-cap', type=int, default=400)
    ap.add_argument('--base-fuel', type=int, default=3000)
    ap.add_argument('--base-cap', type=int, default=3000)
    ap.add_argument('--levels', type=int, default=4, help='levels replayed for each certificate')
    ap.add_argument('--replay-fuel', type=int, default=4000)
    ap.add_argument('--replay-cap', type=int, default=8000)
    return ap.parse_args(argv)


def check_known(cfg):
    failures = []
    t0 = time.time()
    for s in TWENTY + EXTRA:
        st, why, sysm = run(parse(s), cfg)
        if st != 'CERT':
            failures.append(f'{s}: no certificate ({why})')
            print('FAIL', s, why)
            continue
        rep, lev = sysm.replay(cfg.levels, cfg.replay_fuel, cfg.replay_cap)
        print(f'CERT {s}: {len(sysm.expr)} slots, {sysm.rounds} rounds, replay {rep} through level {lev}')
        if rep.startswith('FAIL') or lev < 3:
            failures.append(f'{s}: replay {rep} {lev}')
    for s in DIVERGENT:
        st, why, _ = run(parse(s), cfg)
        print(f'{"FAIL" if st == "CERT" else "none"} {s}: {why or "certificate"}')
        if st == 'CERT':
            failures.append(f'{s}: certificate for an operator with a divergent iterate')
    print(f'{time.time() - t0:.1f}s')
    print('PASS' if not failures else 'FAIL')
    return 1 if failures else 0


def run_sizes(cfg):
    a, b = map(int, cfg.sizes.split('-'))
    shard, shards = map(int, cfg.shard.split('/'))
    out = open(cfg.out, 'w', buffering=1) if cfg.out else sys.stdout
    counts = {}
    t0 = time.time()
    for n in range(a, b + 1):
        for idx, F in enumerate(C.normals(n, 0)):
            if idx % shards != shard:
                continue
            t1 = time.time()
            st, why, sysm = run(F, cfg)
            rep, lev = ('-', 0)
            if st == 'CERT':
                rep, lev = sysm.replay(cfg.levels, cfg.replay_fuel, cfg.replay_cap)
                rep = rep.split(' ')[0] if not rep.startswith('FAIL') else rep
                why = f'{len(sysm.expr)} slots'
            key = (n, st, rep.split(' ')[0])
            counts[key] = counts.get(key, 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{rep}\t{lev}\t{C.show(F)}\n')
            if time.time() - t1 > 10:
                print(f'slow: {time.time() - t1:.0f}s for {C.show(F)}', file=sys.stderr, flush=True)
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')


def crosscheck(cfg):
    verdict = {}
    for path in cfg.verdicts:
        for line in open(path):
            n, status, cert, term = line.rstrip('\n').split('\t')
            verdict[term] = (int(n), status)
    rows, bad, still_open, seen = {}, [], [], set()
    for path in cfg.crosscheck:
        for line in open(path):
            n, st, why, rep, lev, term = line.rstrip('\n').split('\t')
            v = verdict.get(term)
            if v is None:
                bad.append(f'no census verdict for {term}')
                continue
            seen.add(term)
            if v[1] == 'CONFLICT':
                bad.append(f'census conflict for {term}')
            if st == 'CERT' and v[1] in ('ONE', 'CONFLICT'):
                bad.append(f'certificate for {v[1]} operator {term}')
            if rep.startswith('FAIL'):
                bad.append(f'replay {rep} for {term}')
            if v[1] == 'UNSETTLED' and st != 'CERT':
                still_open.append(term)
            k = (int(n), v[1], st, rep.split(' ')[0])
            rows[k] = rows.get(k, 0) + 1
    for k in sorted(rows):
        print(*k, rows[k])
    if cfg.open is not None:
        # Operators that neither the census nor the template settles, and
        # census verdicts without a template line.
        missing = sorted(t for t in verdict if t not in seen)
        if missing:
            bad.append(f'{len(missing)} census verdicts without a template line, e.g. {missing[0]}')
        with open(cfg.open, 'w') as fh:
            for t in sorted(still_open):
                fh.write(t + '\n')
        print(f'{len(still_open)} operators open after both, written to {cfg.open}')
    for b in bad[:50]:
        print('FAIL', b)
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


def main():
    cfg = config()
    if cfg.operator:
        st, why, sysm = run(parse(cfg.operator), cfg)
        if st != 'CERT':
            print('no certificate:', why)
            return 1
        print(sysm.report())
        print('replay:', *sysm.replay(cfg.levels, cfg.replay_fuel, cfg.replay_cap))
        return 0
    if cfg.sizes:
        run_sizes(cfg)
        return 0
    if cfg.crosscheck is not None:
        return crosscheck(cfg)
    if cfg.mutations:
        return mutation_tests(cfg)
    if cfg.describe:
        return describe(cfg)
    return check_known(cfg)


if __name__ == '__main__':
    sys.exit(main())
