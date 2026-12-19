#!/usr/bin/env python3
"""TAG-N, the tag lemma under need (issue #170).

For closed F let D = λd p.F (d d p) and X_e = D D (Ω (λz.e)), with e closed and
normal. Each X_e is a fixed point of F. notes/tag-need.md proves:

  Lemma N   every reduct of D D p has p free  <=>  need: every reduct of F^n w
            has w free, for every n >= 1.
  Lemma T   if every reduct of D D p has p free and X_e =β X_e' with e != e',
            then some reduct of D D p has the closed subterm Ω (λz.e).
  Lemma F   the flow analysis below is sound for arbitrary β-reduction; if it
            finds no place where Ω may stand as an operator, then no reduct of
            D D p has Ω as an operator: condition (ii+).

Theorem TAG-N: need and (ii+) give countably infinitely many closed β-fixed
classes. If need fails, F has exactly one class. So a finite count above one
needs need, and Ω as an operator in some reduct of D D p.

Route TAG-N: a NEED certificate for F itself (need.py, unchanged) and the flow
check for (ii+) on D D p. BT is not used.

The flow analysis labels the nodes of D D p. flow[n] is a set of labels: the
nodes whose descendants may stand in the place of n in a reduct. It is the
least solution of
  n in flow[n];
  for an application a = (o r) and an abstraction k = λx.b in flow[o]:
     flow[b] is contained in flow[a], and flow[r] in flow[u] for every
     occurrence u of x.
Ω may arise only from an abstraction whose body may become an application of
two occurrences of its own variable (the set SA), applied to another such
abstraction (the set OMEGA of application labels), and (ii+) fails only if
some application may have an OMEGA node as its operator.

Usage:
  python3 tagneed.py                    known cases, Ω controls, one-class controls
  python3 tagneed.py --mutations        each deliberate bug is caught by a control,
                                        or recorded as having none
  python3 tagneed.py --operator 'λx.…' [--explain]
  python3 tagneed.py --lists            unsettled-12, unsettled-13 and the two tag
                                        operators of #168
  python3 tagneed.py --evidence --sizes 1-11 [--sample K]
                                        bounded searches of the reducts of D D p
                                        and of F^n w, on every operator in range
                                        (or K random ones per size)
  python3 tagneed.py --sizes 1-13 --shard i/n --out FILE
  python3 tagneed.py --crosscheck FILE... [--verdicts V...]
                                        V: census verdicts, as for need.py
  python3 tagneed.py --refusals FILE... [--verdicts V...]
                                        the operators that the flow check refuses
                                        in a run: census status, NEED, need.loses
"""

import argparse
import hashlib
import importlib.util
import pathlib
import random
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


N = _load('need', HERE / 'need.py')
C, S = N.C, N.S

# Deliberate bugs. Each is caught by a control of known_cases:
#   no-arg      the flow of an argument does not reach the occurrences of the
#               variable: λx.(λu.u u x) (λy.y y);
#   no-body     the flow of a body does not reach the application:
#               λx.(λf.f) (λy.y y) (λy.y y) x;
#   sa-body     rule (d) looks at the body itself instead of its flow set:
#               λx.(λa.(λc.c) (a a)) (λa.(λc.c) (a a)) x;
#   sa-head     a body with the head x is taken never to become x x:
#               λx.(λy.y y) (λy.y y) x;
#   arg-syntax  rule (c) asks for an argument that is x itself:
#               λx.(λa.a ((λc.c) a)) (λa.a ((λc.c) a)) x;
#   no-need     the NEED certificate is skipped: the one-class controls.
# no-flow, the flow check skipped, has no control. It certifies an operator with
# one class only if NEED shows need for it, and then, by Lemma T, the reducts of
# its D D p contain Ω (λz.e) for every closed normal e.
MUTATION = None
FLOW_MUTATIONS = ['no-arg', 'no-body', 'sa-body', 'sa-head', 'arg-syntax']
ROUTE_MUTATIONS = ['no-need']
NO_CONTROL = ['no-flow']

DELTA = ('l', ('a', ('v', 0), ('v', 0)))
OMEGA = ('a', DELTA, DELTA)
P = ('v', 0)                       # the tag variable p, free at the top of D D p

BFS_LIMIT, BFS_CAP = 400, 220      # evidence: reducts of D D p searched, term size
CONTROL_LIMIT = 5000               # reducts searched for an Ω control


# ------------------------------------------------------------------ terms

def ddp(F):
    """D D p with D = λd p.F (d d p); F closed."""
    D = ('l', ('l', ('a', F, ('a', ('a', ('v', 1), ('v', 1)), ('v', 0)))))
    return ('a', ('a', D, D), P)


def subterms(t):
    stack = [t]
    while stack:
        s = stack.pop()
        yield s
        if s[0] == 'l':
            stack.append(s[1])
        elif s[0] == 'a':
            stack.append(s[1])
            stack.append(s[2])


def omega_operator(t):
    """True if some application of t has the operator Ω (Ω is closed, so the
    de Bruijn form is the same at every depth)."""
    return any(s[0] == 'a' and s[1] == OMEGA for s in subterms(t))


def to_check(t):
    """need.py form ('v' i | 'l' b | 'a' f a) to the form of check.py."""
    if t[0] == 'v':
        return t[1]
    if t[0] == 'l':
        return (to_check(t[1]),)
    return (to_check(t[1]), to_check(t[2]))


# ------------------------------------------------------------------ the flow analysis

def label(t):
    """Nodes of t in preorder: kinds, children, and for each abstraction the
    occurrences of its variable. Occurrences are numbered after their binder."""
    kind, kids, occ = [], [], {}

    def go(t, env):
        i = len(kind)
        kind.append(t[0])
        kids.append(())
        if t[0] == 'v':
            j = t[1]
            if j < len(env):
                occ[env[-1 - j]].append(i)
        elif t[0] == 'l':
            occ[i] = []
            kids[i] = (go(t[1], env + [i]),)
        else:
            f = go(t[1], env)
            a = go(t[2], env)
            kids[i] = (f, a)
        return i

    go(t, [])
    return kind, kids, occ


def flows(t):
    """The least solution of the constraints of the docstring."""
    kind, kids, occ = label(t)
    flow = [{i} for i in range(len(kind))]
    apps = [i for i in range(len(kind)) if kind[i] == 'a']
    changed = True
    while changed:
        changed = False
        for a in apps:
            o, r = kids[a]
            for k in [k for k in flow[o] if kind[k] == 'l']:
                b = kids[k][0]
                if MUTATION != 'no-body' and not flow[b] <= flow[a]:
                    flow[a] |= flow[b]
                    changed = True
                if MUTATION != 'no-arg':
                    for u in occ[k]:
                        if not flow[r] <= flow[u]:
                            flow[u] |= flow[r]
                            changed = True
    return kind, kids, occ, flow


def head_spine(kind, kids, n):
    """(head node, number of arguments) of the application spine at node n."""
    j = 0
    while kind[n] == 'a':
        n = kids[n][0]
        j += 1
    return n, j


def within(kids, n, nodes):
    """True if some node of `nodes` lies in the subterm at node n."""
    stack = [n]
    while stack:
        m = stack.pop()
        if m in nodes:
            return True
        stack.extend(kids[m])
    return False


def self_applicable(kind, kids, occ, flow, k):
    """May the body of a copy of the abstraction k become x x, with x its own
    variable? The first three rules are exact syntax (Lemma F of the note):
      - x does not occur in the body: occurrences of x in reducts descend from
        occurrences in the body, since substitution cannot bring x in;
      - the body is an abstraction: it stays one;
      - the body has the head x with j arguments: while the copy of λx stands,
        x is never substituted, so the body keeps the head x and j arguments,
        and it stays the same node. x x needs j = 1 and an argument that may
        become x. By the same rules an argument cannot become x if it is an
        abstraction, if x does not occur in it, or if it has the head x with at
        least one argument. By invariant (I) of the note, it can become x only
        if its flow set contains an occurrence of x.
    Otherwise the flow sets decide."""
    mine = set(occ[k])
    body = kids[k][0]
    if MUTATION != 'sa-body':
        if not within(kids, body, mine):
            return False
        if kind[body] == 'l':
            return False
        head, j = head_spine(kind, kids, body)
        if head in mine:
            if MUTATION == 'sa-head':
                return False
            if j != 1:
                return False
            arg = kids[body][1]
            if MUTATION == 'arg-syntax':
                return arg in mine
            if kind[arg] == 'l' or not within(kids, arg, mine):
                return False
            ahead, aj = head_spine(kind, kids, arg)
            if ahead in mine and aj >= 1:
                return False
            return bool(flow[arg] & mine)
    places = {body} if MUTATION == 'sa-body' else flow[body]
    for a2 in places:
        if kind[a2] == 'a':
            o, r = kids[a2]
            if flow[o] & mine and flow[r] & mine:
                return True
    return False


def flow_check(t):
    """(hits, omega, sa): the applications that may have an Ω node as their
    operator, the application labels that may be Ω, and the abstractions whose
    body may become an application of two occurrences of their variable."""
    kind, kids, occ, flow = flows(t)
    sa = {k for k in range(len(kind)) if kind[k] == 'l' and self_applicable(kind, kids, occ, flow, k)}
    omega = {a for a in range(len(kind)) if kind[a] == 'a'
             and flow[kids[a][0]] & sa and flow[kids[a][1]] & sa}
    hits = [b for b in range(len(kind)) if kind[b] == 'a' and flow[kids[b][0]] & omega]
    return hits, omega, sa


# ------------------------------------------------------------------ the route

def tag_n(F):
    """('TAG-N', certificate) or ('-', reason) for closed F."""
    hits, _, _ = flow_check(ddp(F))
    if hits and MUTATION != 'no-flow':
        return '-', 'flow: Ω may stand as an operator'
    if MUTATION == 'no-need':
        return 'TAG-N', None
    cert = N.certificate(F)
    if cert is None:
        return '-', 'need not shown'
    return 'TAG-N', cert


# ------------------------------------------------------------------ bounded evidence

def bfs(start, limit=BFS_LIMIT, cap=BFS_CAP):
    """The reducts of start found breadth first, at most `limit`, each of size
    at most `cap`."""
    seen, frontier = {start}, [start]
    while frontier and len(seen) < limit:
        nxt = []
        for t in frontier:
            for r in N.one_step_reducts(t):
                if r in seen or C.size(r) > cap:
                    continue
                seen.add(r)
                nxt.append(r)
                if len(seen) >= limit:
                    break
            if len(seen) >= limit:
                break
        frontier = nxt
    return seen


def evidence(F):
    """Bounded searches: (reducts of D D p seen, one without p?, one with Ω as
    an operator?, a reduct of some F^n w without w (need.loses))."""
    seen = bfs(ddp(F))
    no_p = next((r for r in seen if not C.free_in(r, 0)), None)
    op = next((r for r in seen if omega_operator(r)), None)
    return len(seen), no_p, op, N.loses(F)


# ------------------------------------------------------------------ known cases

KNOWN = [
    # need by NEED, (ii+) by the flow analysis
    ('λx.x', 'TAG-N'),
    ('λx y.x', 'TAG-N'),
    ('λx.x x', 'TAG-N'),
    ('λx y.y (x y)', 'TAG-N'),
    # the six operators of route NEED (notes/need-of-z.md)
    ('λx y z.y y (x (x (λu.y)))', 'TAG-N'),
    ('λx y z.y z (x (x (λu.y)))', 'TAG-N'),
    ('λx y.y y (x (λz.x (λu.y)))', 'TAG-N'),
    ('λx y.y (x (λz.x)) (x (λz.y))', 'TAG-N'),
    ('λx y.y (x x) (λz.x (λu.y))', 'TAG-N'),
    ('λx y.y (λz.x x) (x (λz.y))', 'TAG-N'),
    # BT fails on these even under need; settled by hand in iterate-normalization (#166)
    ('λx y z.y (λu.y) (x (x z))', 'TAG-N'),
    ('λx y z.y y (x (x (λu.z)))', 'TAG-N'),
    # the two tag operators of redexes-13 §5 (#168), not normal: the flow check
    # passes, but G g has no head normal form, so NEED cannot show need; the
    # grammars of redexes-13 §5 prove condition (i), which is need (Lemma N)
    ('(λx.x x) (λx y z.x x y)', '-'),
    ('(λx.x x) (λx y.x x (λz.y))', '-'),
    # Ω as an argument only: (ii+) holds although (ii) fails
    ('λx.x ((λy.y y) (λy.y y))', 'TAG-N'),
    # NEED cannot show need here (need-of-z §5 proves it by hand)
    ('λx y.y (x (λz u.y)) (x x)', '-'),
]

# Ω stands as an operator in a reduct of D D p: the flow check must refuse
# these, and the bounded search must find the reduct. Each catches a mutation.
OMEGA_CONTROLS = [
    'λx.(λy.y y) (λy.y y) x',                 # directly
    'λx.(λu.u u x) (λy.y y)',                 # by substitution: no-arg
    'λx.(λf.f) (λy.y y) (λy.y y) x',          # through a result: no-body
    'λx.(λa.(λc.c) (a a)) (λa.(λc.c) (a a)) x',   # bodies become a a: sa-body
    'λx.(λa.a ((λc.c) a)) (λa.a ((λc.c) a)) x',   # arguments become a: arg-syntax
]


def known_cases(quiet=False):
    bad = []
    for term, want in KNOWN:
        F = S.parse(term)
        st, why = tag_n(F)
        ok = st == want
        if not quiet:
            print(f'{"ok " if ok else "BAD"} {st:6} {term}' + ('' if st == 'TAG-N' else f'   [{why}]'))
        if not ok:
            bad.append(term)
    for term in OMEGA_CONTROLS:
        F = S.parse(term)
        hits, _, _ = flow_check(ddp(F))
        found = next((r for r in bfs(ddp(F), CONTROL_LIMIT) if omega_operator(r)), None)
        ok = bool(hits) and found is not None
        if not quiet:
            print(f'{"ok " if ok else "BAD"} flow refuses {term}: {len(hits)} places; '
                  f'reduct with Ω as an operator {"found" if found else "NOT found"}')
        if not ok:
            bad.append(term)
    for term in N.CONTROLS:
        F = S.parse(term)
        st, why = tag_n(F)
        ok = st == '-'
        if not quiet:
            print(f'{"ok " if ok else "BAD"} one class: {st:6} {term}   [{why}]')
        if not ok:
            bad.append(term)
    return bad


def mutation_tests():
    """Each mutation must make known_cases fail on a control: an Ω control the
    flow check passes, or a one-class control that gets TAG-N."""
    global MUTATION
    bad = []
    for m in FLOW_MUTATIONS + ROUTE_MUTATIONS:
        MUTATION = m
        caught = None
        for term in OMEGA_CONTROLS:
            if not flow_check(ddp(S.parse(term)))[0]:
                caught = f'flow passes {term}'
                break
        if caught is None:
            for term in N.CONTROLS:
                if tag_n(S.parse(term))[0] == 'TAG-N':
                    caught = f'one-class control certified: {term}'
                    break
        MUTATION = None
        print(f'{m:8} {"caught: " + caught if caught else "NOT CAUGHT"}')
        if caught is None:
            bad.append(m)
    for m in NO_CONTROL:
        print(f'{m:8} no control: for an operator with one class and need, D D p '
              f'produces Ω (λz.e) for every closed normal e (Lemma T)')
    return bad


# ------------------------------------------------------------------ runs

def describe(F):
    st, why = tag_n(F)
    return st, ('need and (ii+)' if st == 'TAG-N' else why)


def run_sizes(cfg):
    a, b = map(int, cfg.sizes.split('-'))
    shard, shards = map(int, cfg.shard.split('/'))
    R13 = _load('redexes13', HERE / 'redexes13.py')
    R13.build_table()
    out = open(cfg.out, 'w', buffering=1) if cfg.out else sys.stdout
    t0 = time.time()
    counts = {}
    for n in range(a, b + 1):
        for idx, F in enumerate(C.normals(n, 0)):
            if idx % shards != shard:
                continue
            st, why = describe(F)
            v, tag = R13.table_verdict(to_check(F))
            counts[(n, st)] = counts.get((n, st), 0) + 1
            out.write(f'{n}\t{st}\t{why}\t{v or "-"}\t{tag}\t{C.show(F)}\n')
    if cfg.out:
        out.close()
    for k in sorted(counts):
        print(*k, counts[k])
    print(f'{time.time() - t0:.1f}s')
    return 0


def crosscheck(paths, verdicts=()):
    """Counts by size, route and table verdict; FAIL on TAG-N with verdict ONE.
    With census verdict files (size, status, certificate, term), also counts by
    census status, and FAIL on TAG-N with census status ONE or on an operator
    missing from the files. Also the operators of unsettled-12 and unsettled-13."""
    census = {}
    for path in verdicts:
        for line in open(path):
            n, status, _, term = line.rstrip('\n').split('\t')
            census[term] = status
    rows = []
    for path in paths:
        for line in open(path):
            n, st, why, v, tag, term = line.rstrip('\n').split('\t')
            rows.append((int(n), st, why, v, tag, term))
    rows.sort(key=lambda r: (r[0], r[5]))
    digest = hashlib.sha256('\n'.join('\t'.join(map(str, r)) for r in rows).encode()).hexdigest()
    table = {}
    for n, st, why, v, tag, term in rows:
        key = (n, st, v if st == 'TAG-N' else why if st == '-' else '')
        table[key] = table.get(key, 0) + 1
    for key in sorted(table):
        print(*key, table[key], sep='\t')
    conflicts = [r for r in rows if r[1] == 'TAG-N' and r[3] == 'ONE']
    if verdicts:
        missing = [r for r in rows if r[5] not in census]
        by_status = {}
        for r in rows:
            key = (r[1], census.get(r[5], 'MISSING'))
            by_status[key] = by_status.get(key, 0) + 1
        for key in sorted(by_status):
            print('census', *key, by_status[key], sep='\t')
        conflicts += [r for r in rows if r[1] == 'TAG-N' and census.get(r[5]) == 'ONE']
        conflicts += missing
        print(f'census verdicts for {len(rows) - len(missing)} of {len(rows)} operators')
    by_term = {r[5]: r for r in rows}
    for name in ('unsettled-12.txt', 'unsettled-13.txt'):
        listed = [t.strip() for t in open(HERE / name) if t.strip()]
        got = [t for t in listed if t in by_term and by_term[t][1] == 'TAG-N']
        missing = [t for t in listed if t not in by_term]
        print(f'{name}: {len(got)} of {len(listed)} certified by TAG-N'
              + (f'; {len(missing)} not in the run' if missing else ''))
    print(f'{len(rows)} lines; TAG-N {sum(r[1] == "TAG-N" for r in rows)}; digest {digest}')
    for r in conflicts[:20]:
        print('CONFLICT', *r, sep='\t')
    print('PASS' if not conflicts else f'FAIL {len(conflicts)} conflicts')
    return 1 if conflicts else 0


def lists():
    names = {'unsettled-12.txt': None, 'unsettled-13.txt': None}
    for name in names:
        listed = [t.strip() for t in open(HERE / name) if t.strip()]
        tally = {}
        for term in listed:
            st, why = describe(S.parse(term))
            tally[(st, why)] = tally.get((st, why), 0) + 1
        print(name, len(listed), dict(sorted(tally.items())))
    for term in ['(λx.x x) (λx y z.x x y)', '(λx.x x) (λx y.x x (λz.y))']:
        print(*describe(S.parse(term)), term)
    return 0


def run_evidence(cfg):
    a, b = map(int, cfg.sizes.split('-'))
    rng = random.Random(170)
    stats = {'flow passes': 0, 'need certified': 0, 'searched': 0,
             'no p, need certified': 0, 'Ω operator, flow passes': 0,
             'loses w, need certified': 0, 'reducts seen': 0}
    bad = []
    t0 = time.time()
    for n in range(a, b + 1):
        ops = list(C.normals(n, 0))
        if cfg.sample and len(ops) > cfg.sample:
            ops = rng.sample(ops, cfg.sample)
        for F in ops:
            passes = not flow_check(ddp(F))[0]
            cert = N.certificate(F)
            stats['flow passes'] += passes
            stats['need certified'] += cert is not None
            if not passes and cert is None:
                continue
            seen, no_p, op, lost = evidence(F)
            stats['searched'] += 1
            stats['reducts seen'] += seen
            if cert is not None and no_p is not None:
                stats['no p, need certified'] += 1
                bad.append(('no p', C.show(F)))
            if passes and op is not None:
                stats['Ω operator, flow passes'] += 1
                bad.append(('Ω operator', C.show(F)))
            if cert is not None and lost is not None:
                stats['loses w, need certified'] += 1
                bad.append(('loses w', C.show(F)))
    for k, v in stats.items():
        print(f'{k}: {v}')
    for kind, term in bad[:20]:
        print('CONFLICT', kind, term)
    print(f'{time.time() - t0:.1f}s')
    print('PASS' if not bad else f'FAIL {len(bad)}')
    return 1 if bad else 0


def explain(term):
    F = S.parse(term)
    M = ddp(F)
    kind, kids, occ, flow = flows(M)
    hits, omega, sa = flow_check(M)
    print(f'F = {C.show(F)}; D D p has {len(kind)} nodes')
    print(f'SA (bodies that may become x x): {sorted(sa)}; OMEGA: {sorted(omega)}; '
          f'operator places: {hits}')
    st, why = tag_n(F)
    print(st, why if st == '-' else 'need and (ii+)')
    cert = N.certificate(F)
    for line in N.explain(F, cert) if cert else ['need not shown by NEED']:
        print('   ' + line)
    seen, no_p, op, lost = evidence(F)
    print(f'bounded search: {seen} reducts of D D p; without p: {C.show(no_p) if no_p else "none"}; '
          f'Ω as an operator: {"found" if op else "none"}; F^n w without w: {lost[0] if lost else "none"}')
    return 0


def refusals(paths, verdicts=()):
    """The operators that the flow check refuses in a run: census status, whether
    NEED shows need for F, and whether need.loses finds a reduct of some F^n w
    without w. FAIL if both hold for one operator."""
    census = {}
    for path in verdicts:
        for line in open(path):
            n, status, _, term = line.rstrip('\n').split('\t')
            census[term] = status
    rows = []
    for path in paths:
        for line in open(path):
            n, st, why, v, tag, term = line.rstrip('\n').split('\t')
            if why.startswith('flow'):
                rows.append((int(n), term))
    rows.sort()
    t0 = time.time()
    tally, bad = {}, []
    for n, term in rows:
        F = S.parse(term)
        need = N.certificate(F) is not None
        lost = N.loses(F) is not None
        key = (census.get(term, '-'), 'need' if need else '-', 'loses' if lost else '-')
        tally[key] = tally.get(key, 0) + 1
        if need and lost:
            bad.append(term)
        print(n, *key, term, sep='\t')
    for key in sorted(tally):
        print('total', *key, tally[key], sep='\t')
    print(f'{len(rows)} refused; {time.time() - t0:.1f}s')
    print('PASS' if not bad else f'FAIL {len(bad)} with need and a reduct without w')
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--operator')
    ap.add_argument('--explain', action='store_true')
    ap.add_argument('--mutations', action='store_true')
    ap.add_argument('--lists', action='store_true')
    ap.add_argument('--evidence', action='store_true')
    ap.add_argument('--sample', type=int, default=0)
    ap.add_argument('--sizes')
    ap.add_argument('--shard', default='0/1')
    ap.add_argument('--out')
    ap.add_argument('--crosscheck', nargs='+')
    ap.add_argument('--verdicts', nargs='+', default=())
    ap.add_argument('--refusals', nargs='+')
    cfg = ap.parse_args()
    sys.setrecursionlimit(100_000)
    if cfg.crosscheck:
        return crosscheck(cfg.crosscheck, cfg.verdicts)
    if cfg.refusals:
        return refusals(cfg.refusals, cfg.verdicts)
    if cfg.evidence:
        return run_evidence(cfg)
    if cfg.sizes:
        return run_sizes(cfg)
    if cfg.lists:
        return lists()
    if cfg.mutations:
        bad = mutation_tests()
        print('PASS' if not bad else 'FAIL')
        return 1 if bad else 0
    if cfg.operator:
        if cfg.explain:
            return explain(cfg.operator)
        print(*describe(S.parse(cfg.operator)))
        return 0
    bad = known_cases()
    print('PASS' if not bad else 'FAIL')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
