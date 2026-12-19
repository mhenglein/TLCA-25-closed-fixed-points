#!/usr/bin/env python3
"""T-VAC after T-SELF, and an injection test by flow analysis (issue #161).

Each closed operator F is tried in the order below. A route that succeeds
certifies countably infinitely many closed beta-fixed classes. A miss is unknown.

  C002, ZERO  the two routes of selfcall.py on a T-SELF target (#158).
  INJ         F, or a target below, passes the flow test FLOW. Then section 3 of
              notes/unreadable-cycles.md, with H = I, injects the closed
              beta-quotient into the fixed set.
  CYCLE       the body of a target reduces to a term T that uses the input, does
              not start with a binder and satisfies T* ->> T (section 1 there; the
              search of experiments/unreadable-cycles/returns.py).
  C002, ZERO  again, on a T-VAC target.

Targets. First the T-SELF targets G = λa.T of F (selfcall.targets). Then, while
weak head steps take the body of the current target to λz.W with z not free in
W, its T-VAC target λw.W[a := λz.w] (census section 3), at most --vac-depth
times. Every transfer keeps the number of fixed classes.

FLOW. Label the nodes of a closed G = λa.T and run a 0-CFA on G (G (... (G z)))
for all n at once: the binder a also receives the flow of T, and the free z
receives nothing. G passes if
  (1) G has no closed proper subterm, and
  (2) no abstraction with a vacuous binder reaches an operator position.
Then no reduct of any G^n z contracts an erasing redex, so every reduct keeps z.
The only closed subterms of these reducts are reducts of G in operator
position, so a literal mixed call never occurs once Q is larger than the
normal form of G, if G has one. These are the two hypotheses of section 3.
The note notes/abstraction-valued-selfcalls.md gives the argument.

Usage:
  python3 selfvac.py                       known cases and one-class controls
  python3 selfvac.py --operator 'λx y.…'   one operator
  python3 selfvac.py --mutations           every deliberate bug is caught
  python3 selfvac.py --sizes 1-13 --out FILE [--shard i/n]
  python3 selfvac.py --crosscheck OUT... --verdicts V... [--open FILE --still-open OUT]
"""

import argparse
import importlib.util
import pathlib
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S = _load('selfcall', HERE / 'selfcall.py')
C = S.C
RT = _load('returns', HERE.parent / 'unreadable-cycles' / 'returns.py')

MUTATION = None


# ------------------------------------------------------------------ flow test

def label(G):
    """Nodes of G in preorder: ('v', binder node or None), ('l', body node) or
    ('a', (operator node, operand node))."""
    nodes = []

    def go(t, env):
        i = len(nodes)
        nodes.append(None)
        if t[0] == 'v':
            nodes[i] = ('v', env[t[1]] if t[1] < len(env) else None)
        elif t[0] == 'l':
            nodes[i] = ('l', go(t[1], [i] + env))
        else:
            f = go(t[1], env)
            nodes[i] = ('a', (f, go(t[2], env)))
        return i

    go(G, [])
    return nodes


def free_binders(nodes):
    fv = [None] * len(nodes)
    for i in reversed(range(len(nodes))):        # children come after parents
        k, d = nodes[i]
        if k == 'v':
            fv[i] = frozenset([d])
        elif k == 'l':
            fv[i] = fv[d] - {i}
        else:
            fv[i] = fv[d[0]] | fv[d[1]]
    return fv


def flow(G):
    """None if closed G = λa.T passes FLOW, else the reason it fails."""
    if G[0] != 'l':
        return 'not an abstraction'
    nodes = label(G)
    fv = free_binders(nodes)
    lams = [i for i, n in enumerate(nodes) if n[0] == 'l']
    vacuous = {i for i in lams if i not in fv[nodes[i][1]]}
    if MUTATION != 'no-closed':
        closed = [i for i in range(1, len(nodes)) if not fv[i]]
        if closed:
            return 'closed proper subterm'
    phi = [set() for _ in nodes]
    var = {i: set() for i in lams}
    var[None] = set()                             # the free z: nothing flows in
    body = nodes[0][1]
    changed = True
    while changed:
        changed = False
        for i, (k, d) in enumerate(nodes):
            if k == 'l':
                new = {i}
            elif k == 'v':
                new = var[d]
            else:
                f, u = d
                new = set()
                for l in list(phi[f]):
                    if MUTATION != 'no-arg-flow' and not phi[u] <= var[l]:
                        var[l] |= phi[u]
                        changed = True
                    if MUTATION != 'no-result-flow':
                        new |= phi[nodes[l][1]]
            if not new <= phi[i]:
                phi[i] |= new
                changed = True
        if MUTATION != 'no-feedback' and not phi[body] <= var[0]:
            var[0] |= phi[body]                   # a receives G^k z for k >= 1
            changed = True
    if MUTATION != 'no-vacuity':
        for i, (k, d) in enumerate(nodes):
            if k == 'a' and phi[d[0]] & vacuous:
                return 'a vacuous binder reaches an operator'
    if 0 in vacuous:
        return 'constant'                         # unreachable: then T is closed
    return None


# ------------------------------------------------------------------ targets

def vac_target(G, cfg):
    """λw.W[a := λz.w] if weak head steps take the body of G to λz.W with z not
    free in W; else None."""
    w = S.whnf(G[1], cfg)
    if w is None or w[0] != 'l':
        return None
    if C.free_in(w[1], 0) and MUTATION != 'vac-used':
        return None
    body = w[1]
    if MUTATION == 'vac-used':
        body = C.subst(body, 0, ('v', 1))         # bug: z identified with a
    W = C.shift(body, -1)
    return ('l', C.subst(W, 0, ('l', ('v', 1))))


def certify(F, cfg):
    """(status, route, detail) for closed F."""
    st, why, detail = S.certify(F, cfg)
    if st != '-':
        return st, 'T-SELF: ' + why, detail
    if flow(F) is None:
        return 'INJ', 'F itself', None
    gs = S.targets(F)
    if not gs:
        return '-', 'no T-SELF; F: ' + flow(F), None
    last = ''
    for G in gs:
        path = 'T-SELF'
        for k in range(cfg.vac_depth + 1):
            if k:
                st, why, detail = S.certify_target(G, cfg)
                if st != '-':
                    return st, path + ': ' + why, detail
            cyc = RT.find(G[1])
            if cyc is not None:
                return 'CYCLE', path + ': start %d period %d' % cyc, None
            reason = flow(G)
            if reason is None:
                return 'INJ', path, None
            last = path + ': ' + reason
            G2 = vac_target(G, cfg)
            if G2 is None:
                break
            G, path = G2, path + ', T-VAC'
    return '-', last, None


# ------------------------------------------------------------------ checks

KNOWN = [
    # #161: T-VAC, then a route of #158 or the recurrence criterion
    ('λx y z.y (λu.y) y (x x)', 'ZERO'),
    ('λx y z.y y (λu.y) (x x)', 'ZERO'),
    ('λx y z.y (λu.y y) (x x)', 'CYCLE'),
    ('λx y z.y y (x x (λu.y))', 'CYCLE'),
    # #161: the five with z used pass FLOW on F itself
    ('λx y z.y y (x x (λu.z))', 'INJ'),
    ('λx y z.y y (x x) (λu.z)', 'INJ'),
    ('λx y z.y y (λu.z) (x x)', 'INJ'),
    ('λx y z.z (x x) (λu.y y)', 'INJ'),
    ('λx y z.z (λu.y y) (x x)', 'INJ'),
    # earlier results reached first by the earlier routes
    ('λx y.y (x x (λz u.y y))', 'C002'),
    ('λx y.y (x (λz.x)) (λz.y) y', 'ZERO'),
    ('λx y.y (y (λz u.y) (x x))', 'CYCLE'),           # #162, row 3
    ('λx y.x', 'INJ'),                                # K, also C002
]

# Operators with exactly one class. Each must get no certificate, and the power
# of F that loses its input must be found (selfcall.one_class). The first two are
# the erasing controls of census-13. The last two are the smallest operators with
# one class that a mutated flow test certifies (see --mutations).
CONTROLS = [
    'λx y.y (λz u.z z) (x x)',
    'λx y.y y (x (λz u.z z))',
    'λx y.y (x (λz u.u))',
    'λx y z.y (x (λu v.v))',
    'λx y.y (x (λz.y))',
    'λx y z.y (x z (λu.y))',
]


def config(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--operator', default=None)
    ap.add_argument('--mutations', action='store_true')
    ap.add_argument('--sizes', default=None)
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--out', default=None)
    ap.add_argument('--crosscheck', nargs='*', default=None)
    ap.add_argument('--verdicts', nargs='*', default=None)
    ap.add_argument('--open', default=None)
    ap.add_argument('--still-open', default=None)
    ap.add_argument('--vac-depth', type=int, default=3, help='T-VAC steps after T-SELF')
    cfg = ap.parse_args(argv)
    base = S.config([])                           # selfcall.py defaults
    for k, v in vars(base).items():
        if not hasattr(cfg, k):
            setattr(cfg, k, v)
    return cfg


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
            print(f'{"PASS" if ok else "FAIL"}  control {st:5} power {k} {term}  [{why}]')
        if not ok:
            failed.append(term)
    return wrong, failed


# A mutation is caught when it certifies a control with one class. 'no-closed'
# has no such control: no operator with one class through size 13 passes the
# flow test without condition (1). The proof needs (1) all the same.
MUTATIONS = ['no-vacuity', 'no-feedback', 'no-arg-flow', 'no-result-flow', 'vac-used']
NO_CONTROL = ['no-closed']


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
            st, why, _ = certify(F, cfg)
            counts[(n, st)] = counts.get((n, st), 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{C.show(F)}\n')
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')
    return 0


def crosscheck(cfg):
    verdict = {}
    for path in cfg.verdicts:
        for line in open(path):
            n, status, cert, term = line.rstrip('\n').split('\t')
            verdict[term] = (int(n), status)
    rows, bad, seen, status_of = {}, [], set(), {}
    for path in cfg.crosscheck:
        for line in open(path):
            n, st, why, term = line.rstrip('\n').split('\t')
            v = verdict.get(term)
            if v is None:
                bad.append(f'no census verdict for {term}')
                continue
            seen.add(term)
            status_of[term] = (st, why)
            if v[1] == 'CONFLICT':
                bad.append(f'census conflict for {term}')
            if st != '-' and v[1] in ('ONE', 'CONFLICT'):
                bad.append(f'certificate {st} for {v[1]} operator {term}')
            via = 'T-VAC' if 'T-VAC' in why else ('T-SELF' if why.startswith('T-SELF') else 'F')
            k = (int(n), v[1], st, via if st != '-' else '')
            rows[k] = rows.get(k, 0) + 1
    missing = [t for t in verdict if t not in seen]
    if missing:
        bad.append(f'{len(missing)} census verdicts without a line, e.g. {missing[0]}')
    for k in sorted(rows):
        print(*k, rows[k])
    if cfg.open is not None:
        listed = [t.strip() for t in open(cfg.open) if t.strip()]
        got, rest = {}, []
        for t in listed:
            st, why = status_of.get(t, ('missing', ''))
            if st == 'missing':
                bad.append(f'no line for listed operator {t}')
            elif st != '-':
                got[st] = got.get(st, 0) + 1
            else:
                rest.append((t, why))
        print(f'{len(listed)} listed operators: ' +
              ', '.join(f'{v} {k}' for k, v in sorted(got.items())) + f', {len(rest)} without a certificate')
        if cfg.still_open:
            with open(cfg.still_open, 'w') as fh:
                for t, why in rest:
                    fh.write(f'{t}\t{why}\n')
    for b in bad[:50]:
        print('FAIL', b)
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


def main():
    cfg = config()
    sys.setrecursionlimit(100_000)
    if cfg.crosscheck is not None:
        return crosscheck(cfg)
    if cfg.sizes:
        return run_sizes(cfg)
    if cfg.mutations:
        return mutation_tests(cfg)
    if cfg.operator:
        st, why, _ = certify(S.parse(cfg.operator), cfg)
        print(st, why)
        return 0
    wrong, failed = known_cases(cfg)
    bad = wrong + failed
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
