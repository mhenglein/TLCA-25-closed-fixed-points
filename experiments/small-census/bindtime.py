#!/usr/bin/env python3
"""BT, a witness flow with binding times (issue #164).

Each closed operator F is first tried by witness.py (the routes of selfvac.py,
then WIT). If none applies, BT is tried on F itself, then on the T-SELF targets
of F and their T-VAC targets, in the order and depth of selfvac.py. Every
transfer keeps the number of fixed classes. A success certifies countably
infinitely many closed beta-fixed classes. A miss is unknown.

BT refines the labels of WIT by status. For a closed G = λa.T, a label is
  (q, s)   a node q of G and a set s of static binders of q: those whose
           instance has fired for this node;
  p*       the outer applications of G (G (... (G z)));
  z        the free variable.
A position is (label, slot) for slot operator, operand or body, or the top.
The native child of ((q, s), slot) is (c, s) for the static child c, unless c
is a variable bound at a binder in s; the native operator of p* is (root, {}).
The grafted labels gr are the least sets with p* in gr(top) and p*, z in
gr(p*, operand), closed under the rules below. cont(pos) is the native child
together with gr(pos). An abstraction label f is live if it lies in
cont(a, operator) for some application label a; args(f) is the union of
cont(a, operand) over those a.

  B1 substitution. Let c = (q, s) in cont(pos) be a variable bound at l and
     f = (l, s & bind l).
       (a) If c is grafted at pos: args(f) is in gr(pos).
       (b) If pos = ((q', s'), k) with l in bind q' - s' and
           s' & bind l = s & bind l: args(f) is in gr((q', s' + l), k).
  B2 contraction. Let a in cont(pos) be an application and f = (l, t) in
     cont(a, operator). The contractum goes into gr(pos):
       - cont(a, operand), if a variable bound at l lies in cont(f, body);
       - (c, t + l) for the native body (c, t) of f, if c is not that variable;
       - every grafted b of f's body, and also b + l when l is in bind b,
         not in the status of b, and b is not a variable bound at l.
  B3 a binder fires above a grafted node. If c = (q, s) is grafted at pos and
     f = (l, t) is live with l in bind q - s, s & bind l = t and c not a
     variable bound at l, then (q, s + l) is in gr(pos).
  B4 a binder fires above the owner. If pos = ((q', s'), k) and f = (l, t) is
     live with l in bind q' - s' and s' & bind l = t, then gr((q', s' + l), k)
     contains gr(pos) and every c + l that B3 allows for f.

BT gives up, which counts as a miss, once more than MAX_LABELS refined labels
are reached; deep chains of binders, as in some T-VAC targets, would otherwise
make the statuses grow exponentially.

Witnesses are computed over refined binder labels: a variable (q, s) bound at
l has the binder label (l, s & bind l), and an abstraction (l, t) removes the
label (l, t). G passes BT if every label in cont(top) and every label in the
operand slot of an application label keeps a witness, as in witness.py. The
proof is in notes/binding-time-witness.md.

Usage:
  python3 bindtime.py                       known cases and one-class controls
  python3 bindtime.py --operator 'λx y.…'   one operator
  python3 bindtime.py --operator 'λx y.…' --explain
                                            and, for each target tried, the
                                            failing positions and the labels
                                            that may be closed
  python3 bindtime.py --operator 'λx y.…' --assume-need
                                            diagnostic only, never a certificate:
                                            BT on each target when every
                                            instance of (1, {0}), the iterate
                                            after its head step, is taken to
                                            keep z
  python3 bindtime.py --replay [--operator 'λx y.…'] [--only MUTATION]
                                            Lemmas 2 and 3 on actual reductions:
                                            the reducts of G^n z for n = 1, 2, 3
                                            found breadth first within a bound,
                                            with origins and binder pointers,
                                            on every target of the known cases,
                                            the controls and LISTED (or of one
                                            operator); with a mutation, whether
                                            the replay catches it
  python3 bindtime.py --search --sizes 1-13 --verdicts V... [--only MUTATION]
                                            first one-class operator certified
                                            by each mutation
  python3 bindtime.py --compare OUT... [--only MUTATION] [--shard i/n]
                                            the operators of a run whose verdict
                                            changes under a mutation (by default
                                            no-fire and merge-native, the two
                                            flow mutations without a control)
  python3 bindtime.py --mutations           every deliberate bug is caught by a
                                            control, except the four that
                                            certify no operator with one class
                                            through size 13
  python3 bindtime.py --sizes 1-13 --out FILE [--shard i/n]
  python3 bindtime.py --crosscheck OUT... --verdicts V... [--open FILE --still-open OUT]
"""

import importlib.util
import pathlib
import sys
from collections import defaultdict

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


W = _load('witness', HERE / 'witness.py')
V, S, C = W.V, W.S, W.C

MUTATION = None
MAX_LABELS = 400            # BT gives up (a miss) once more labels are reached
OUTER, Z = 'p*', 'z'
OP, ARG, BODY = 0, 1, 2
E0 = frozenset()


# ------------------------------------------------------------------ the test

def bt(G, explain=False, assume_need=False, inspect=False):
    """None if closed G = λa.T passes BT, else the reason it fails.

    With explain, a list of lines instead (see explanation). With assume_need,
    the label (1, {0}) gets no killing set: a diagnostic of what the need of z
    would add, not a certificate."""
    if G[0] != 'l':
        return ['not an abstraction'] if explain else 'not an abstraction'
    nodes = V.label(G)
    bind = [E0] * len(nodes)                      # static binders of each node
    stack = [(0, E0)]
    while stack:
        q, b = stack.pop()
        bind[q] = b
        k, d = nodes[q]
        if k == 'l':
            stack.append((d, b | {q}))
        elif k == 'a':
            stack.extend([(d[0], b), (d[1], b)])

    def kind(r):
        return 'a' if r == OUTER else ('z' if r == Z else nodes[r[0]][0])

    def bound_at(r, l):                           # r is a variable bound at l
        return r not in (OUTER, Z) and nodes[r[0]] == ('v', l)

    def binder(r):                                # refined binder label of a variable
        l = nodes[r[0]][1]
        return (l, r[1] & bind[l])

    def slots(r):
        k = kind(r)
        return (OP, ARG) if k == 'a' else ((BODY,) if k == 'l' else ())

    def native(pos):
        if pos == 'top':
            return set()
        owner, k = pos
        if owner == OUTER:
            return {(0, E0)} if k == OP else set()
        q, s = owner
        kd, d = nodes[q]
        c = d if kd == 'l' else d[k]
        if nodes[c][0] == 'v' and nodes[c][1] in s:
            return set()
        return {(c, s)}

    def fires(r, f):                              # r can be inside the body of an
        l, t = f                                  # instance of f that fires
        return (r not in (OUTER, Z) and l in bind[r[0]] and l not in r[1]
                and r[1] & bind[l] == t and not bound_at(r, l))

    gr = defaultdict(set)
    gr['top'].add(OUTER)
    gr[(OUTER, ARG)].add(OUTER)
    if MUTATION != 'no-iterate':
        gr[(OUTER, ARG)].add(Z)
    else:
        gr[(OUTER, ARG)] = {Z}

    def cont(pos):
        return native(pos) | gr[pos]

    changed = True
    while changed:
        changed = False
        reach, todo = set(), list(cont('top'))
        while todo:
            r = todo.pop()
            if r in reach:
                continue
            reach.add(r)
            for k in slots(r):
                todo.extend(cont((r, k)) - reach)
        if len(reach) > MAX_LABELS:
            if inspect:
                return None
            why = f'more than {MAX_LABELS} refined labels'
            return [why] if explain else why
        apps = [r for r in reach if kind(r) == 'a']
        args = defaultdict(set)
        for a in apps:
            for f in cont((a, OP)):
                if kind(f) == 'l':
                    args[f] |= cont((a, ARG))
        live = list(args)
        pending = defaultdict(set)
        positions = ['top'] + [(r, k) for r in reach for k in slots(r)]
        for pos in positions:
            owner = None if pos == 'top' or pos[0] == OUTER else pos[0]
            nat, gra = native(pos), set(gr[pos])
            for c in nat | gra:
                k = kind(c)
                if k == 'v' and MUTATION != 'no-substitution':          # B1
                    f = binder(c)
                    R = args.get(f, set())
                    if not R:
                        continue
                    if c in gra:
                        pending[pos] |= R
                    if (owner is not None and f[0] in bind[owner[0]] - owner[1]
                            and owner[1] & bind[f[0]] == f[1]
                            and (c in gra or MUTATION != 'no-native-substitution')):
                        pending[((owner[0], owner[1] | {f[0]}), pos[1])] |= R
                elif k == 'a' and MUTATION != 'no-contraction':         # B2
                    R = cont((c, ARG))
                    for f in cont((c, OP)):
                        if kind(f) != 'l':
                            continue
                        l, t = f
                        out = set()
                        for b in native((f, BODY)):
                            out |= R if bound_at(b, l) else {(b[0], b[1] | {l})}
                        for b in gr[(f, BODY)]:
                            if MUTATION != 'no-foreign-body':
                                out.add(b)
                            if bound_at(b, l) and binder(b) == f:
                                out |= R
                            if fires(b, f):
                                out.add((b[0], b[1] | {l}))
                        pending[pos] |= out
            if MUTATION != 'no-fire':                                   # B3
                for c in gra:
                    for f in live:
                        if fires(c, f):
                            pending[pos].add((c[0], c[1] | {f[0]}))
            if owner is not None and MUTATION != 'no-owner-fire':       # B4
                for f in live:
                    l, t = f
                    if l in bind[owner[0]] - owner[1] and owner[1] & bind[l] == t:
                        out = set(gra)
                        out |= {(c[0], c[1] | {l}) for c in gra if fires(c, f)}
                        pending[((owner[0], owner[1] | {l}), pos[1])] |= out
        for pos, items in pending.items():
            new = items - gr[pos]
            if MUTATION == 'merge-native':
                new -= native(pos)
            if new:
                gr[pos] |= new
                changed = True

    kill = defaultdict(set)                       # minimal killing sets
    for r in reach:
        if kind(r) == 'v':
            kill[r] = {frozenset([binder(r)])}

    def add_minimal(fam, new):
        grew = False
        for K in new:
            if any(J <= K for J in fam):
                continue
            for J in [J for J in fam if K <= J]:
                fam.discard(J)
            fam.add(K)
            grew = True
        return grew

    changed = True
    while changed:
        changed = False
        for r in reach:
            if assume_need and r == (1, frozenset({0})):
                continue
            k = kind(r)
            if k == 'a':
                left = set().union(*[kill[x] for x in cont((r, OP))])
                right = set().union(*[kill[x] for x in cont((r, ARG))])
                new = {K1 | K2 for K1 in left for K2 in right}
            elif k == 'l':
                inner = set().union(*[kill[x] for x in cont((r, BODY))])
                new = inner if MUTATION == 'no-binding' else {K - {r} for K in inner}
            else:
                continue
            if add_minimal(kill[r], new):
                changed = True

    def keeps(r):
        return E0 not in kill[r]

    apps = [r for r in reach if kind(r) == 'a']
    if inspect:
        return dict(nodes=nodes, bind=bind, reach=reach, cont=cont, gr=gr,
                    native=native, keeps=keeps)
    if explain:
        return explanation(nodes, reach, apps, cont, keeps, kind)
    if MUTATION != 'no-top' and not all(keeps(r) for r in cont('top')):
        return 'a term at the top may be closed'
    if MUTATION != 'no-operand':
        for a in apps:
            if not all(keeps(r) for r in cont((a, ARG))):
                return 'an operand may be closed'
    return None


def name(r):
    if r in (OUTER, Z):
        return r
    return f'{r[0]}{{{",".join(map(str, sorted(r[1])))}}}'


def explanation(nodes, reach, apps, cont, keeps, kind):
    """Readable state of BT on one target: the labels of G, the number of
    refined labels reached, the positions that may hold a closed term, the
    reached labels that may be closed, and the body of every reached
    abstraction label."""
    def node(q):
        k, d = nodes[q]
        if k == 'l':
            return f'{q}=λ.{d}'
        if k == 'a':
            return f'{q}={d[0]}@{d[1]}'
        return f'{q}=var of {d}'

    def labels(xs):
        return ' '.join(name(r) for r in sorted(xs, key=str))

    lines = ['labels: ' + ', '.join(node(q) for q in range(len(nodes))),
             f'refined labels reached: {len(reach)}']
    bad = [r for r in cont('top') if not keeps(r)]
    if bad:
        lines.append('top may be closed at: ' + labels(bad))
    for a in sorted(apps, key=str):
        bad = [r for r in cont((a, ARG)) if not keeps(r)]
        if bad:
            lines.append(f'operand of {name(a)} may be closed at: ' + labels(bad))
    lines.append('may be closed: ' + labels(r for r in reach if not keeps(r)))
    for r in sorted(reach, key=str):
        if kind(r) == 'l':
            lines.append(f'body of {name(r)}: ' + labels(cont((r, BODY))))
    return lines


def certify(F, cfg):
    """(status, route, detail) for closed F."""
    st, why, detail = W.certify(F, cfg)
    if st != '-':
        return st, why, detail
    last = ''
    for path, G in W.targets(F, cfg):
        reason = bt(G)
        if reason is None:
            return 'BT', path, None
        last = path + ': ' + reason
    return '-', why + '; BT ' + last, None


# ------------------------------------------------------------------ checks

KNOWN = [
    # issue #164: open operators of size 13 that BT settles
    ('λx y z.y x (x (x (λu.y)))', 'BT'),
    ('λx y.y x (x (λz.x (λu.y)))', 'BT'),
    ('λx y z.y (x (x (z (λu.z))))', 'BT'),
    # size-12 test cases (settled by hand in notes/passive-shapes.md §6)
    ('λx y.y x (x (x (λz.y)))', 'BT'),
    ('λx y.y (λz.y) x (x x)', 'BT'),
    # earlier routes come first
    ('λx y.x', 'INJ'),
    ('λx y z.y (x (x (z (λu.y))))', 'WIT'),
]

# Operators with exactly one class. Each must get no certificate, and the power
# of F that loses its input must be found (selfcall.one_class). The first nine
# are the controls of witness.py; the others are the smallest operators with
# one class that a mutated BT certifies (found by --search, see --mutations).
CONTROLS = W.CONTROLS + [
    'λx y.y (x (λz.x) (λz.y))',     # first for no-foreign-body
    'λx y z u.y (x (λv.u) x)',      # first for no-owner-fire
]

# The operators of notes/binding-time-witness.md, section 6: the 12 open
# operators of size 13 that WIT leaves, and the 14 size-12 test cases that the
# routes of selfvac.py and WIT leave. BT settles 3 of the first and certifies 4
# of the second. --replay checks all of them with the known cases and controls.
LISTED = [
    'λx y z.y (x (x (z (λu.z))))',
    'λx y z.y (λu.y) (x (x z))',
    'λx y z.y x (x (x (λu.y)))',
    'λx y z.y y (x (x (λu.y)))',
    'λx y z.y y (x (x (λu.z)))',
    'λx y z.y z (x (x (λu.y)))',
    'λx y.y (x (λz u.y)) (x x)',
    'λx y.y (x (λz.x)) (x (λz.y))',
    'λx y.y (x x) (λz.x (λu.y))',
    'λx y.y (λz.x x) (x (λz.y))',
    'λx y.y x (x (λz.x (λu.y)))',
    'λx y.y y (x (λz.x (λu.y)))',
    'λx y.y (x (x (x (λz.y))))',
    'λx y.y (x (x (λz.y y)))',
    'λx y.y (x (x (λz.y) x))',
    'λx y.y (x (x (λz.y) y))',
    'λx y.y (x (x (λz.y)) x)',
    'λx y.y (x (x (λz.y))) x',
    'λx y.y (x (x (λz.y))) y',
    'λx y.y (x (y (x (λz.y))))',
    'λx y.y (x (λz.y)) (x y)',
    'λx y.y (x x) (x (λz.y))',
    'λx y.y (λz.y) (x x) x',
    'λx y.y (λz.y) x (x x)',
    'λx y.y x (x (x (λz.y)))',
    'λx y.y y (x (x (λz.y)))',
]

# --search finds, for each mutation, the first operator with one class, in
# order of size, that the mutated test certifies. The two above are new. For
# the other five it is a control of witness.py: λx y.y (x (λz.y)) for
# no-substitution, no-native-substitution and no-iterate, and λx y.y for
# no-contraction and no-binding. Four mutations certify no operator with one
# class through size 13. Without B3, or when a grafted label equal to the
# native label is dropped, the proof of Lemma 2 breaks all the same. The top
# check follows from the operand check at p*. The operand check is what
# excludes the literal calls.
MUTATIONS = ['no-substitution', 'no-native-substitution', 'no-contraction',
             'no-foreign-body', 'no-owner-fire', 'no-iterate', 'no-binding']
NO_CONTROL = ['no-fire', 'merge-native', 'no-top', 'no-operand']


def known_cases(cfg, quiet=False):
    """The known cases with a wrong route, and the controls that fail."""
    wrong, failed = [], []
    for term, want in KNOWN:
        st, why, _ = certify(S.parse(term), cfg)
        if not quiet:
            print(f'{"PASS" if st == want else "FAIL"}  {want:5} {st:5} {term}  [{why}]')
        if st != want:
            wrong.append(term)
    for term in CONTROLS:
        F = S.parse(term)
        st, why, _ = certify(F, cfg)
        k = S.one_class(F)
        ok = st == '-' and k is not None
        if not quiet:
            print(f'{"PASS" if ok else "FAIL"}  control {st:5} power {k} {term}')
        if not ok:
            failed.append(term)
    return wrong, failed


def mutation_tests(cfg):
    global MUTATION
    missed = []
    for m in MUTATIONS + NO_CONTROL:
        MUTATION = m
        try:
            wrong, failed = known_cases(cfg, quiet=True)
        finally:
            MUTATION = None
        if failed:
            print(f'caught  {m}  by control {failed[0]}')
        elif m in NO_CONTROL:
            print(f'no control  {m}  (known cases with another route: {len(wrong)})')
        else:
            print(f'MISSED  {m}')
            missed.append(m)
    print('PASS' if not missed else 'FAIL')
    return 1 if missed else 0


def search_controls(cfg, verdicts, sizes, only=None):
    """For each mutation, the first operator with one class that it certifies."""
    global MUTATION
    a, b = map(int, sizes.split('-'))
    ones = []
    for path in verdicts:
        for line in open(path):
            n, status, _, term = line.rstrip('\n').split('\t')
            if status == 'ONE' and a <= int(n) <= b:
                ones.append((int(n), term))
    ones.sort()
    for m in ([only] if only else MUTATIONS + NO_CONTROL):
        MUTATION = m
        try:
            hit = None
            for n, term in ones:
                F = S.parse(term)
                if any(bt(G) is None for _, G in W.targets(F, cfg)):
                    hit = (n, term)
                    break
        finally:
            MUTATION = None
        print(m, hit, flush=True)
    return 0


def compare_run(cfg, outs, only=None):
    """For each operator whose line in a run file OUT has route '-' or 'BT',
    compare BT with the mutated BT on the same targets."""
    global MUTATION
    shard, shards = map(int, cfg.shard.split('/'))
    rows = []
    for path in outs:
        for line in open(path):
            n, route, _, term = line.rstrip('\n').split('\t')
            if route in ('-', 'BT'):
                rows.append((route == 'BT', term))
    rows = rows[shard::shards]
    for m in ([only] if only else ['no-fire', 'merge-native']):
        changed = []
        for passes, term in rows:
            targets = [G for _, G in W.targets(S.parse(term), cfg)]
            MUTATION = m
            try:
                if any(bt(G) is None for G in targets) != passes:
                    changed.append(term)
            finally:
                MUTATION = None
        print(f'{m}: {len(rows)} operators, {len(changed)} with another verdict', flush=True)
        for term in changed[:20]:
            print('   ' + term)
    return 0


# ------------------------------------------------------------------ replay

def replay(G, n_max=3, limit=1500, size=250):
    """Check Lemmas 2 and 3, and the conclusions when BT passes, on the reducts
    of G^n z (n = 1..n_max) found by breadth-first search, at most `limit` terms
    per n and none over `size` nodes. Terms carry origins and binder pointers as
    in notes/binding-time-witness.md, section 1. Returns (terms, errors)."""
    st = bt(G, inspect=True)
    if st is None:
        return None, []
    passes = bt(G) is None
    nodes, bind, cont, gr = st['nodes'], st['bind'], st['cont'], st['gr']
    native, keeps = st['native'], st['keeps']
    fresh = [0]

    def new_id():
        fresh[0] += 1
        return fresh[0]

    def inst(q, env):
        k, d = nodes[q]
        ptrs = tuple((m, env[m]) for m in sorted(bind[q]))
        if k == 'l':
            i = new_id()
            return ('lam', i, q, ptrs, inst(d, {**env, q: i}))
        if k == 'a':
            return ('app', q, ptrs, inst(d[0], env), inst(d[1], env))
        return ('var', q, ptrs)

    def label(t):
        if t[0] == 'z':
            return Z
        if t[0] == 'app' and t[1] == OUTER:
            return OUTER
        ptrs = t[3] if t[0] == 'lam' else t[2]
        q = t[2] if t[0] == 'lam' else t[1]
        return (q, frozenset(m for m, i in ptrs if i is None))

    def copy(t):
        ids = {}

        def collect(u):
            if u[0] == 'lam':
                ids[u[1]] = new_id()
                collect(u[4])
            elif u[0] == 'app':
                collect(u[3])
                collect(u[4])
        collect(t)

        def re(ptrs):
            return tuple((m, ids.get(i, i)) for m, i in ptrs)

        def go(u):
            if u[0] == 'lam':
                return ('lam', ids[u[1]], u[2], re(u[3]), go(u[4]))
            if u[0] == 'app':
                return ('app', u[1], re(u[2]), go(u[3]), go(u[4]))
            if u[0] == 'var':
                return ('var', u[1], re(u[2]))
            return u
        return go(t)

    def contract(w, r):
        _, wid, l, _, body = w

        def fire(ptrs):
            return tuple((m, None if (m == l and i == wid) else i) for m, i in ptrs)

        def go(u):
            if u[0] == 'var':
                if nodes[u[1]][1] == l and dict(u[2])[l] == wid:
                    return copy(r)
                return ('var', u[1], fire(u[2]))
            if u[0] == 'lam':
                return ('lam', u[1], u[2], fire(u[3]), go(u[4]))
            if u[0] == 'app':
                return ('app', u[1], fire(u[2]), go(u[3]), go(u[4]))
            return u
        return go(body)

    def reducts(t):
        if t[0] == 'app':
            if t[3][0] == 'lam':
                yield contract(t[3], t[4])
            for f in reducts(t[3]):
                yield ('app', t[1], t[2], f, t[4])
            for a in reducts(t[4]):
                yield ('app', t[1], t[2], t[3], a)
        elif t[0] == 'lam':
            for b in reducts(t[4]):
                yield ('lam', t[1], t[2], t[3], b)

    def canon(t):
        names = {}

        def go(u):
            if u[0] == 'lam':
                names[u[1]] = len(names)
                return ('l', u[2], tuple((m, names.get(i, i)) for m, i in u[3]), go(u[4]))
            if u[0] == 'app':
                return ('a', u[1], tuple((m, names.get(i, i)) for m, i in u[2]), go(u[3]), go(u[4]))
            if u[0] == 'var':
                return ('v', u[1], tuple((m, names.get(i, i)) for m, i in u[2]))
            return u
        return go(t)

    def tsize(t):
        if t[0] == 'lam':
            return 1 + tsize(t[4])
        if t[0] == 'app':
            return 1 + tsize(t[3]) + tsize(t[4])
        return 1

    def is_native(u, k, c):
        if u[0] == 'app' and u[1] == OUTER:
            return k == OP
        q = u[2] if u[0] == 'lam' else u[1]
        c0 = nodes[q][1] if u[0] == 'lam' else nodes[q][1][k]
        cq = None if c[0] == 'z' or (c[0] == 'app' and c[1] == OUTER) else (c[2] if c[0] == 'lam' else c[1])
        if cq != c0:
            return False
        pu = dict(u[3] if u[0] == 'lam' else u[2])
        pc = dict(c[3] if c[0] == 'lam' else c[2])
        if any(pc[m] != pu[m] for m in bind[q]):
            return False
        return u[0] != 'lam' or pc[q] == u[1]

    def free(t):                                  # binder ids and 'z' free in t
        if t[0] == 'z':
            return {'z'}
        if t[0] == 'var':
            return {dict(t[2])[nodes[t[1]][1]]}
        if t[0] == 'lam':
            return free(t[4]) - {t[1]}
        return free(t[3]) | free(t[4])

    errors = []

    def check(t):
        if label(t) not in gr['top']:
            errors.append(f'root {name(label(t))} not in gr(top)')
        todo = [t]
        while todo:
            u = todo.pop()
            ru = label(u)
            if keeps(ru) and not free(u):
                errors.append(f'{name(ru)} kept but closed')
            kids = [(OP, u[3]), (ARG, u[4])] if u[0] == 'app' else (
                [(BODY, u[4])] if u[0] == 'lam' else [])
            for k, c in kids:
                rc, pos = label(c), (ru, k)
                if is_native(u, k, c):
                    if {rc} != native(pos):
                        errors.append(f'native {name(rc)} under {name(ru)}/{k}')
                elif rc not in gr[pos]:
                    errors.append(f'{name(rc)} not grafted under {name(ru)}/{k}')
                if passes and k == ARG and not free(c):
                    errors.append(f'closed operand under {name(ru)}')
                todo.append(c)
        if passes and 'z' not in free(t):
            errors.append('a reduct lost z')

    total = 0
    for n in range(1, n_max + 1):
        t = ('z',)
        for _ in range(n):
            t = ('app', OUTER, (), inst(0, {}), t)
        seen, queue = {canon(t)}, [t]
        while queue and len(seen) <= limit:
            u = queue.pop(0)
            check(u)
            total += 1
            if errors:
                return total, errors[:5]
            for v in reducts(u):
                key = canon(v)
                if key not in seen and tsize(v) <= size:
                    seen.add(key)
                    queue.append(v)
    return total, errors


def replay_all(cfg, terms):
    bad = 0
    for term in terms:
        F = S.parse(term)
        for path, G in W.targets(F, cfg):
            total, errors = replay(G)
            if total is None:
                print(f'SKIP  over {MAX_LABELS} labels  {path}: {C.show(G)}')
                continue
            print(f'{"PASS" if not errors else "FAIL"}  {total:5} reducts  {path}: {C.show(G)}')
            for e in errors:
                print('      ' + e)
            bad += bool(errors)
    if MUTATION:
        print(f'{MUTATION}: {"caught" if bad else "not caught"} by the replay')
        return 0
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


def run_sizes(cfg):
    import time
    a, b = map(int, cfg.sizes.split('-'))
    shard, shards = map(int, cfg.shard.split('/'))
    out = open(cfg.out, 'w', buffering=1) if cfg.out else sys.stdout
    counts = {}
    t0 = time.time()
    for n in range(a, b + 1):
        for idx, F in enumerate(C.normals(n, 0)):
            if idx % shards != shard:
                continue
            st, why, _ = certify(F, cfg)
            counts[(n, st)] = counts.get((n, st), 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{C.show(F)}\n')
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')
    return 0


def main():
    argv = sys.argv[1:]
    assume_need = '--assume-need' in argv
    argv = [a for a in argv if a != '--assume-need']
    only, outs = None, None
    if '--compare' in argv:
        i = j = argv.index('--compare')
        while j + 1 < len(argv) and not argv[j + 1].startswith('--'):
            j += 1
        outs = argv[i + 1:j + 1]
        argv = argv[:i] + argv[j + 1:]
    if '--only' in argv:
        i = argv.index('--only')
        only = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    cfg = V.config([a for a in argv if a not in ('--search', '--explain', '--replay')])
    sys.setrecursionlimit(100_000)
    if '--search' in argv:
        return search_controls(cfg, cfg.verdicts, cfg.sizes, only)
    if outs is not None:
        return compare_run(cfg, outs, only)
    if '--replay' in argv:
        terms = [cfg.operator] if cfg.operator else list(dict.fromkeys(
            [t for t, _ in KNOWN] + CONTROLS + LISTED))
        global MUTATION
        MUTATION = only
        return replay_all(cfg, terms)
    if cfg.crosscheck is not None:
        return V.crosscheck(cfg)
    if cfg.sizes:
        return run_sizes(cfg)
    if cfg.mutations:
        return mutation_tests(cfg)
    if cfg.operator:
        F = S.parse(cfg.operator)
        st, why, _ = certify(F, cfg)
        print(st, why)
        if '--explain' in argv:
            for path, G in W.targets(F, cfg):
                print(f'{path}: {C.show(G)}')
                for line in bt(G, explain=True):
                    print('   ' + line)
        if assume_need:
            for path, G in W.targets(F, cfg):
                print(f'{path}, need assumed (diagnostic, not a certificate):',
                      bt(G, assume_need=True) or 'passes')
        return 0
    wrong, failed = known_cases(cfg)
    bad = wrong + failed
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
