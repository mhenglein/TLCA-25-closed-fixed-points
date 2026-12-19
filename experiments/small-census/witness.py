#!/usr/bin/env python3
"""WIT, an injection test by witness flow that allows erasure (issue #163).

Each closed operator F is first tried by every route of selfvac.py (C002, ZERO,
INJ, CYCLE). If none applies, WIT is tried on F itself, then on the T-SELF
targets of F and their T-VAC targets, in the order and depth of selfvac.py.
Every transfer keeps the number of fixed classes. A success certifies countably
infinitely many closed beta-fixed classes. A miss is unknown.

WIT. Label the nodes of a closed G = λa.T. Give all outer applications of
G (G (... (G z))) one more label, and the free z another. Then:

  Phi   the 0-CFA of selfvac.py, for all n at once (rules 1-4 there).
  Psi   for every position (operator or operand of an application label, body of
        an abstraction label, or the top) the labels that can stand there: the
        static child, closed under
          - a variable bound at l in Psi(pos): add Psi(operand of P) for every
            application label P with l in Phi(operator of P);
          - an application label P in Psi(pos): add Psi(body of l) for every
            l in Phi(operator of P).
  A_E   for a set E of binder labels, the greatest sets of labels such that
          - z is in A_E;
          - a variable bound at l is in A_E if and only if l is not in E;
          - an application is in A_E only if all of Psi(its operator) or all
            of Psi(its operand) lie in A_E;
          - an abstraction l is in A_E only if Psi(its body) lies in A_(E + l).

G passes WIT if Psi(top) and every Psi(operand of P) lie in A_{}. The first
check follows from the second at the outer applications, since Psi(top) lies
in Psi(operand of OUTER); it is kept because it names the need of z.
- Every instance of a label in A_E has a free variable that is z or is bound
  at a label outside E.
- So every reduct of every G^n z keeps z free.
- No reduct has a closed operand, so none contains a literal mixed call,
  whose J is a closed operand.
These are the two hypotheses of section 3 of notes/unreadable-cycles.md, with
H = I. The proof is in notes/witness-flow.md.

The code computes A_E through its complement: kill[q] holds the minimal sets K
such that q is outside A_E exactly when E contains some K.

Usage:
  python3 witness.py                       known cases and one-class controls
  python3 witness.py --operator 'λx y.…'   one operator
  python3 witness.py --operator 'λx y.…' --explain
                                           and, for each target tried, the
                                           failing positions and killing sets
  python3 witness.py --search --sizes 1-13 --verdicts V...
                                           first one-class operator certified
                                           by each mutation
  python3 witness.py --mutations           every deliberate bug is caught
  python3 witness.py --sizes 1-13 --out FILE [--shard i/n]
  python3 witness.py --crosscheck OUT... --verdicts V... [--open FILE --still-open OUT]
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


V = _load('selfvac', HERE / 'selfvac.py')
S, C = V.S, V.C

MUTATION = None


# ------------------------------------------------------------------ the test

def flow_sets(nodes):
    """Phi of every node, as in selfvac.flow (rules 1-4)."""
    lams = [i for i, n in enumerate(nodes) if n[0] == 'l']
    phi = [set() for _ in nodes]
    var = {i: set() for i in lams}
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
    return phi


def wit(G, explain=False):
    """None if closed G = λa.T passes WIT, else the reason it fails.

    With explain, a list of lines instead: the labels (preorder positions in G),
    the positions whose labels may be closed, Psi of each abstraction body, and
    the killing sets."""
    if G[0] != 'l':
        return ['not an abstraction'] if explain else 'not an abstraction'
    nodes = V.label(G)
    n = len(nodes)
    OUTER, Z = n, n + 1                           # the outer applications; z
    phi = flow_sets(nodes)

    def kind(q):
        return 'z' if q == Z else ('a' if q == OUTER else nodes[q][0])

    def operators(P):                             # Phi(operator of P)
        return {0} if P == OUTER else phi[nodes[P][1][0]]

    OP, ARG, BODY = 0, 1, 2
    apps = [i for i, (k, _) in enumerate(nodes) if k == 'a'] + [OUTER]
    psi = defaultdict(set)
    for i, (k, d) in enumerate(nodes):
        if k == 'a':
            psi[(i, OP)].add(d[0])
            psi[(i, ARG)].add(d[1])
        elif k == 'l':
            psi[(i, BODY)].add(d)
    psi[(OUTER, OP)].add(0)
    psi[(OUTER, ARG)].update({OUTER, Z})
    psi['top'].add(OUTER)
    changed = True
    while changed:
        changed = False
        for pos in list(psi):
            cur = psi[pos]
            add = set()
            for q in list(cur):
                k = kind(q)
                if k == 'v' and MUTATION != 'no-substitution':
                    for P in apps:                # the variable is replaced
                        if nodes[q][1] in operators(P):
                            add |= psi[(P, ARG)]
                elif k == 'a' and MUTATION != 'no-contraction':
                    for l in operators(q):        # the redex is contracted
                        add |= psi[(l, BODY)]
            if not add <= cur:
                cur |= add
                changed = True

    labels = range(n + 2)
    kill = {q: set() for q in labels}
    for q in labels:
        if kind(q) == 'v':
            kill[q] = {frozenset([nodes[q][1]])}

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
        for q in labels:
            k = kind(q)
            if k == 'a':
                left = set().union(*[kill[x] for x in psi[(q, OP)]])
                right = set().union(*[kill[x] for x in psi[(q, ARG)]])
                new = {K1 | K2 for K1 in left for K2 in right}
            elif k == 'l':
                inner = set().union(*[kill[x] for x in psi[(q, BODY)]])
                new = inner if MUTATION == 'no-binding' else {K - {q} for K in inner}
            else:
                continue
            if add_minimal(kill[q], new):
                changed = True

    def keeps(q):                                 # q is in A_{}
        return frozenset() not in kill[q]

    if explain:
        return explanation(nodes, OUTER, Z, apps, psi, kill, keeps)
    if MUTATION != 'no-top' and not all(keeps(q) for q in psi['top']):
        return 'a term at the top may be closed'
    if MUTATION != 'no-operand':
        for P in apps:
            if not all(keeps(q) for q in psi[(P, ARG)]):
                return 'an operand may be closed'
    return None


def explanation(nodes, OUTER, Z, apps, psi, kill, keeps):
    """Readable state of WIT on one target (see wit)."""
    def name(q):
        return 'p*' if q == OUTER else ('z' if q == Z else str(q))

    def node(q):
        k, d = nodes[q]
        if k == 'l':
            return f'{q}=λ.{d}'
        if k == 'a':
            return f'{q}={d[0]}@{d[1]}'
        return f'{q}=var of {d}'

    def labels(xs):
        return ' '.join(name(q) for q in sorted(xs))

    lines = ['labels: ' + ', '.join(node(q) for q in range(len(nodes)))]
    bad = [q for q in psi['top'] if not keeps(q)]
    if bad:
        lines.append('top may be closed at: ' + labels(bad))
    for P in apps:
        bad = [q for q in psi[(P, 1)] if not keeps(q)]
        if bad:
            lines.append(f'operand of {name(P)} may be closed at: ' + labels(bad))
    for q, (k, _) in enumerate(nodes):
        if k == 'l':
            lines.append(f'body of {q}: ' + labels(psi[(q, 2)]))
    sets = []
    for q in sorted(kill):
        if kill[q]:
            fams = sorted(sorted(K) for K in kill[q])
            sets.append(name(q) + ' by ' + ' '.join(
                '{' + ','.join(map(str, K)) + '}' for K in fams))
    lines.append('killing sets: ' + '; '.join(sets))
    return lines


def targets(F, cfg):
    """(path, G): F itself, then each T-SELF target and its T-VAC targets."""
    out = [('F itself', F)]
    for G in S.targets(F):
        path = 'T-SELF'
        out.append((path, G))
        for _ in range(cfg.vac_depth):
            G = V.vac_target(G, cfg)
            if G is None:
                break
            path += ', T-VAC'
            out.append((path, G))
    return out


def certify(F, cfg):
    """(status, route, detail) for closed F."""
    st, why, detail = V.certify(F, cfg)
    if st != '-':
        return st, why, detail
    last = ''
    for path, G in targets(F, cfg):
        reason = wit(G)
        if reason is None:
            return 'WIT', path, None
        last = path + ': ' + reason
    return '-', why + '; WIT ' + last, None


# ------------------------------------------------------------------ checks

KNOWN = [
    # issue #163: operators of size 13 that WIT settles
    ('λx y.y (x (λz u.y z)) y', 'WIT'),
    ('λx y.y (x (λz.y (λu.z y)))', 'WIT'),
    ('λx y.y (λz.y) (x (λz.y x))', 'WIT'),
    ('λx y z.y (x (x (z (λu.y))))', 'WIT'),
    ('λx y z.y x (x (x (λu.z)))', 'WIT'),
    ('λx y z.y (z (λu.y)) (x x)', 'WIT'),
    ('λx y z.y y (x x) (λu.y)', 'WIT'),                 # one of the five of #161
    # earlier routes come first
    ('λx y.x', 'INJ'),
    ('λx y z.y y (x x (λu.z))', 'INJ'),
    ('λx y.y (x x (λz u.y y))', 'C002'),
    ('λx y z.y (λu.y) y (x x)', 'ZERO'),
    ('λx y z.y (λu.y y) (x x)', 'CYCLE'),
]

# Operators with exactly one class. Each must get no certificate, and the power
# of F that loses its input must be found (selfcall.one_class). The first six
# are the controls of selfvac.py. The others are the smallest operators with one
# class that a mutated WIT certifies (found by --search, see --mutations).
CONTROLS = V.CONTROLS + [
    'λx y.y',                       # no-contraction, no-binding
    'λx y.y y (x (λz.y))',          # no-result-flow
    'λx y z u.y u (x (λv w.v))',    # no-substitution
]

# A mutation is caught when it certifies a control with one class. The two
# checks have no such control. The top check follows from the operand check at
# OUTER, so dropping it changes nothing. Without the operand check no operator
# with one class through size 13 passes (--search); the proof needs it all the
# same, because it excludes the literal calls.
MUTATIONS = ['no-substitution', 'no-contraction', 'no-binding',
             'no-feedback', 'no-arg-flow', 'no-result-flow']
NO_CONTROL = ['no-top', 'no-operand']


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


def search_controls(cfg, verdicts, sizes):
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
    for m in MUTATIONS + NO_CONTROL:
        MUTATION = m
        try:
            hit = None
            for n, term in ones:
                F = S.parse(term)
                if any(wit(G) is None for _, G in targets(F, cfg)):
                    hit = (n, term)
                    break
        finally:
            MUTATION = None
        print(m, hit)
    return 0


def main():
    cfg = V.config([a for a in sys.argv[1:] if a not in ('--search', '--explain')])
    sys.setrecursionlimit(100_000)
    if '--search' in sys.argv:
        return search_controls(cfg, cfg.verdicts, cfg.sizes)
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
        if '--explain' in sys.argv:
            for path, G in targets(F, cfg):
                print(f'{path}: {C.show(G)}')
                for line in wit(G, explain=True):
                    print('   ' + line)
        return 0
    wrong, failed = known_cases(cfg)
    bad = wrong + failed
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


if __name__ == '__main__':
    sys.exit(main())
