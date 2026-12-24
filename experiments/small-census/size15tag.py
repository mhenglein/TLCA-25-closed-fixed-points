#!/usr/bin/env python3
"""SIZE15TAG, TAG-N and the operator audit on the closed normal terms of size 15 (#189).

The census of #171 (frozen draft 3465b8f, experiments/census14-dec19) gives
each of the 563,907 closed normal terms of size 14 a first-pass verdict in two
ways: TAG-N, by tagneed.py with the path-merging NEED search of paths14.py
(tag14.py), and the simple tests of the operator audit,
experiments/operator-audit/check.py, followed by erasure through power four
by develop.py (normal14.py). normal14.py joins the two by syntax, and
flow14.py lists the terms that the flow check refuses. This script runs the
same tests at size 15. census14/paths14.py and census14/develop.py are
byte-identical copies of the files of 3465b8f, and the modules that they use
are unchanged since then. The driver follows tag14.py, normal14.py and
flow14.py, with one more digit, e, for the de Bruijn indices up to 14. The
control below reproduces their tables at size 14 byte for byte.

Verdicts. TAG-N certifies infinitely many classes (INF). The audit gives one
class (ONE) to a constant operator and to one whose powers erase, INF by its
head, safe and argument tests, and otherwise UNKNOWN. If one test gives a term
ONE and the other INF, that is a conflict, and the run stops.

Checks of the default run, each PASS or FAIL; exit 1 if one fails:
  sources   the SHA-256 of the two copies and of the ten modules that TAG-N
            and the audit load are those of results/census14-dec19/
            sources.sha256 at 3465b8f
  control   the first pass at size 14 gives the census's 32 TAG-N shards,
            32 audit shards, normal.tsv and flow.tsv byte for byte
            (results/size15-tag/census14-first-pass.sha256), hence its counts:
            TAG-N 399,224; ONE 148,029, INF 414,194, UNKNOWN 1,684; 197 flow
            refusals, 125 of them with a NEED proof
  mutants   the control catches erasure turned off, the flow check skipped
            and a changed digit alphabet; the conflict check catches 'safe'
            read as one class, here and on the derived operators; the source
            check catches a changed byte
  sample    H1 and H2: 20,000 normal terms of size 15, uniform without
            replacement, seed 189: no conflict, the CPU time per term
            extrapolates to at most 50 core-hours, and the Wilson 95%
            interval of the fraction UNKNOWN lies below 1%
  derived   H3 and H4: the 2,126 derived operators of #188, as size15words.py
            lists them, with the listing SHA-256 of
            results/size15-words/summary.json: no conflict, the audit gives
            ONE to none of the 1,446 that Lemma O settles, and the verdicts on
            the 35 whose word process the runs find unbounded
  digest    summary.json, sample-unknown.tsv and derived-open.tsv match the
            run, except the timings

--write rewrites summary.json, sample-unknown.tsv and derived-open.tsv in
results/size15-tag. --full DIR runs the first pass on all 2,369,982 normal
terms of size 15 instead: 32 shards and the joined tables go to DIR, outside
Git; the sample and the derived operators are checked against them, and
full.json and full-flow.tsv are compared with results/size15-tag, or written
there with --write. --jobs sets the number of worker processes (4). The script
restarts itself with PYTHONHASHSEED=0, as the census ran.
"""
import argparse
import hashlib
import importlib.util
import json
import math
import multiprocessing as mp
import os
import pathlib
import random
import statistics
import sys
import time
from collections import Counter

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / 'results' / 'size15-tag'
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / 'census14'))
sys.setrecursionlimit(100_000)

import tagneed as tag  # noqa: E402
import xcheck as X  # noqa: E402
import paths14  # noqa: E402
import develop  # noqa: E402

L = X.audit
SIZE, PARTS = 15, 32
DIGITS = '0123456789abcde'
SEED, SAMPLE = 189, 20_000
BUDGET_HOURS, UNKNOWN_BOUND = 50, 0.01
TAG_NOTES = {('TAG-N', 'need and (ii+)'), ('-', 'need not shown'),
             ('-', 'flow: Ω may stand as an operator')}
TIMING = 'timing (machine-dependent, not compared)'

# The lines of results/census14-dec19/sources.sha256 at 3465b8f, by path here.
SOURCES = {
    'experiments/small-census/census14/paths14.py':
        'ba1c6d4316d5da38c291373e3caaf5494f35fa2887d4c67e59b4d86caa525362',
    'experiments/small-census/census14/develop.py':
        '100b5a38c5875fd6acf10e4e76fe1e50696cc51a7f562be325d0d3741140e4da',
    'experiments/small-census/tagneed.py': '4ed0afc70b35a2257b29ad88ab083b58745173c338e0904f51b3aa6b40f53917',
    'experiments/small-census/need.py': '6126e1cfba4a97a0c4240ba37f15cff4b5bbe3e43f20c2bd62507a0630db85a5',
    'experiments/small-census/bindtime.py': 'd334c811857fbd3afdf98e8891d8ea61890d8a2346ef91958f588f46026a127e',
    'experiments/small-census/witness.py': 'cabf7828496518b88d6a2c05132dbf473533339ca8a066d90082236b72bbbd59',
    'experiments/small-census/selfvac.py': '3f2b7945a9224108efd5352145161e5e11472db4f2c30f314577a1d1aa33a847',
    'experiments/small-census/selfcall.py': 'bf8447a76b8956624e313e857c1705cf383054a700e85493f5c881efa228e00c',
    'experiments/small-census/census.py': '7ce1c50e0c71a33b954c5585dc713b9a1f58b4446aad5bab5a2da48b5856d199',
    'experiments/small-census/template.py': '92cdcc1097ff75f90d056ed456503b82fd77420420f55f61511485db5f5eddc0',
    'experiments/small-census/xcheck.py': '5eaaf4927599775137af835351d2dfbf71e17e833202c10747497233c4e7fcbf',
    'experiments/operator-audit/check.py': '04feb3eaf09ed68435042c8acc036988efc340d9fec227546ab052fc7b051d4d',
}

RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


# ------------------------------------------------------------- the tests

def key(u, n):
    """normal14.key: a prefix code with L for a binder, A for an application
    and one digit for a de Bruijn index."""
    if isinstance(u, int):
        check(0 <= u < n, f'bad index {u}')
        return DIGITS[u]
    if len(u) == 1:
        return 'L' + key(u[0], n)
    return 'A' + key(u[0], n) + key(u[1], n)


def decode(s):
    chars = iter(s)

    def sub(depth):
        c = next(chars)
        if c == 'L':
            return (sub(depth + 1),)
        if c == 'A':
            return sub(depth), sub(depth)
        i = DIGITS.index(c)
        check(i < depth, f'free variable {s}')
        return i

    u = sub(0)
    check(next(chars, None) is None, 'trailing tree')
    return u


def spine(u, depth=0):
    """The audit's form (binders, head level, arguments) of a normal term in
    the index form of check.py, the inverse of check.as_indices."""
    n = 0
    while isinstance(u, tuple) and len(u) == 1:
        u, n = u[0], n + 1
    args = []
    while isinstance(u, tuple):
        u, a = u
        args.append(a)
    return n, depth + n - 1 - u, tuple(spine(a, depth + n) for a in reversed(args))


def simple(t):
    """normal14.simple: the simple tests of the audit, then erasure."""
    name = L.simple(t)
    if name != '?':
        return ('ONE' if name == 'constant' else 'INF'), name
    witness = develop.erase(L.as_indices(t))
    return ('ONE', witness) if witness else ('UNKNOWN', '-')


def agree(code, verdicts):
    """normal14.agree: the joint verdict; a conflict stops the run."""
    vs = set(verdicts)
    check(vs <= {'ONE', 'INF', 'UNKNOWN'}, f'invalid status {code} {vs}')
    vs.discard('UNKNOWN')
    check(len(vs) < 2, f'conflict {code}')
    return next(iter(vs), 'UNKNOWN')


def need_proof(op):
    """flow14.py: the path-merging NEED search, its proof replayed."""
    proof = paths14.search(tag.N, op)
    if proof:
        check(paths14.replay(tag.N, op, proof), 'NEED proof replay failed')
    return bool(proof)


# ------------------------------------------------------------- first pass

_GEN = {}


def generators(n):
    if n not in _GEN:
        _GEN.clear()
        _GEN[n] = tag.C.normals(n, 0), L.normal(n, 0)
    return _GEN[n]


def shard(job):
    """One shard: TAG-N in census order and the audit in the order of its own
    spine generator, each on the indices congruent to p modulo 32, with the
    CPU seconds of each test."""
    n, p = job
    ops, specs = generators(n)
    tags, audits, ct, ca = [], [], 0.0, 0.0
    for k in range(p, len(ops), PARTS):
        c0 = time.process_time()
        st, why = paths14.describe(tag, ops[k])
        ct += time.process_time() - c0
        tags.append((k, st, why, tag.C.show(ops[k]), key(tag.to_check(ops[k]), n)))
    for i in range(p, len(specs), PARTS):
        t = specs[i]
        u = L.as_indices(t)
        code = key(u, n)
        check(len(code) == n and decode(code) == u, code)
        c0 = time.process_time()
        v, reason = simple(t)
        ca += time.process_time() - c0
        audits.append((i, code, v, reason))
    return p, tags, audits, ct, ca


def first_pass(n, jobs):
    """The 32 shards of size n in order, and the CPU seconds of each test."""
    tags, audits, cpu = [None] * PARTS, [None] * PARTS, Counter()
    work = [(n, p) for p in range(PARTS)]
    if jobs > 1:
        with mp.get_context('spawn').Pool(jobs) as pool:
            done = list(pool.imap_unordered(shard, work))
    else:
        done = map(shard, work)
    for p, t, a, ct, ca in done:
        tags[p], audits[p] = t, a
        cpu['TAG-N'] += ct
        cpu['audit'] += ca
    return tags, audits, cpu


def flow_proofs(n, tags):
    """flow14.py: a NEED search on each term that the flow check refuses."""
    proofs = {}
    for part in tags:
        for _, _, why, name, code in part:
            if why.startswith('flow:'):
                op = tag.S.parse(name)
                check(code not in proofs and key(tag.to_check(op), n) == code
                      and tag.flow_check(tag.ddp(op))[0], code)
                proofs[code] = need_proof(op)
    return proofs


def mutate(tags, audits, proofs, mutation):
    if mutation == 'erase-off':
        audits = [[(i, c, 'UNKNOWN', '-') if r.startswith('erase') else (i, c, v, r) for i, c, v, r in part]
                  for part in audits]
    elif mutation == 'safe-one':
        audits = [[(i, c, 'ONE' if r == 'safe' else v, r) for i, c, v, r in part] for part in audits]
    elif mutation == 'no-flow':
        tags = [[(k, 'TAG-N', 'need and (ii+)', s, c) if w.startswith('flow:') and proofs[c] else (k, st, w, s, c)
                 for k, st, w, s, c in part] for part in tags]
    elif mutation == 'digits':
        tr = str.maketrans('01', '10')
        tags = [[(k, st, w, s, c.translate(tr)) for k, st, w, s, c in part] for part in tags]
        audits = [[(i, c.translate(tr), v, r) for i, c, v, r in part] for part in audits]
        proofs = {c.translate(tr): v for c, v in proofs.items()}
    return tags, audits, proofs


def tables(tags, audits, proofs):
    """The census's tables as bytes: tag-NN.tsv (tag14.py), audit-NN.tsv and
    normal.tsv (normal14.py) and flow.tsv (flow14.py); with the counts."""
    files = {}
    for p in range(PARTS):
        files[f'tag-{p:02d}.tsv'] = ''.join(f'{k}\t{st}\t{w}\t{s}\n' for k, st, w, s, _ in tags[p]).encode()
        files[f'audit-{p:02d}.tsv'] = ''.join(f'{i}\t{c}\t{v}\t{r}\n' for i, c, v, r in audits[p]).encode()
    compare = {}
    for part in audits:
        for _, c, v, r in part:
            check(c not in compare, f'repeated audit term {c}')
            compare[c] = v, r
    pairs, joint, lines, flow = Counter(), Counter(), [], {}
    for part in tags:
        for _, st, w, s, c in part:
            va, r = compare.pop(c)
            check((st, w) in TAG_NOTES, w)
            v = agree(c, [va, 'INF' if st == 'TAG-N' else 'UNKNOWN'])
            pairs[st, va] += 1
            joint[v] += 1
            lines.append(f'{c}\t{v}\t{r}\t{st}\n')
            if w.startswith('flow:'):
                flow[c] = 'yes' if proofs[c] else 'UNKNOWN', v, r, s
    check(not compare, 'missing terms')
    files['normal.tsv'] = ''.join(lines).encode()
    rows = ['prefix\tneed\taudit\ttest\toperator\n']
    for c in sorted(flow):
        need, v, r, s = flow[c]
        check(not (need == 'yes' and v == 'ONE'), c)
        rows.append(f'{c}\t{need}\t{v}\t{r}\t{s}\n')
    files['flow.tsv'] = ''.join(rows).encode()
    return files, pairs, joint, flow


def reference():
    ref = {}
    for ln in (OUT / 'census14-first-pass.sha256').read_text(encoding='utf-8').splitlines():
        if ln and not ln.startswith('#'):
            digest, name = ln.split('  ')
            ref[name] = digest
    return ref


def matches(files, ref):
    return sorted(name for name in ref if sha(files.get(name, b'')) == ref[name])


def keyed(counter):
    return {'/'.join(k) if isinstance(k, tuple) else k: v for k, v in sorted(counter.items())}


def flow_counts(flow):
    return keyed(Counter((need, v) for need, v, _, _ in flow.values()))


# ------------------------------------------------------------- checks

def check_sources():
    bad = [p for p, d in SOURCES.items() if sha((ROOT / p).read_bytes()) != d]
    report('sources', not bad, f'the SHA-256 of the {len(SOURCES)} files are those of 3465b8f'
           + (f'; differ: {bad}' if bad else ''))


def check_control(jobs):
    t0 = time.time()
    tags, audits, cpu = first_pass(14, jobs)
    proofs = flow_proofs(14, tags)
    files, pairs, joint, flow = tables(tags, audits, proofs)
    ref = reference()
    same = matches(files, ref)
    tagn = sum(v for (st, _), v in pairs.items() if st == 'TAG-N')
    want = {('TAG-N', 'ONE'): 0, ('TAG-N', 'INF'): 389_386, ('TAG-N', 'UNKNOWN'): 9_838,
            ('-', 'ONE'): 148_029, ('-', 'INF'): 14_970, ('-', 'UNKNOWN'): 1_684}
    ok = (len(same) == len(ref) == 66 and all(pairs[k] == v for k, v in want.items()) and tagn == 399_224
          and joint == Counter(ONE=148_029, INF=414_194, UNKNOWN=1_684)
          and len(flow) == 197 and sum(proofs.values()) == 125)
    report('control', ok, f'size 14: {len(same)} of the {len(ref)} census tables match byte for byte; TAG-N '
           f'{tagn:,}; ONE {joint["ONE"]:,}, INF {joint["INF"]:,}, UNKNOWN {joint["UNKNOWN"]:,}; {len(flow)} flow '
           f'refusals, {sum(proofs.values())} with a NEED proof ({time.time() - t0:.0f}s)')
    summary = {'normal_terms': sum(joint.values()), 'tables_matched': len(same), 'tag_n': tagn,
               'pairs': keyed(pairs), 'joint': keyed(joint), 'flow_refusals': len(flow),
               'flow': flow_counts(flow)}
    return (tags, audits, proofs, ref), summary, cpu


def check_mutants(control, derived):
    tags, audits, proofs, ref = control
    caught = {}
    for m in ['erase-off', 'no-flow', 'digits']:
        files = tables(*mutate(tags, audits, proofs, m))[0]
        caught[m] = len(matches(files, ref)) < len(ref)
    try:
        tables(*mutate(tags, audits, proofs, 'safe-one'))
        caught['safe-one'] = False
    except ValueError as e:
        caught['safe-one'] = str(e).startswith('conflict')
    caught['safe-one, derived'] = bool(conflicts(derived, safe_one=True))
    data = (ROOT / 'experiments/small-census/census14/paths14.py').read_bytes()
    caught['byte'] = sha(bytes([data[0] ^ 1]) + data[1:]) != SOURCES['experiments/small-census/census14/paths14.py']
    report('mutants', all(caught.values()), f'caught {sum(caught.values())} of {len(caught)}: '
           + ', '.join(f'{m} {"caught" if c else "MISSED"}' for m, c in caught.items()))


def wilson(x, n, z=1.96):
    p = x / n
    mid = (p + z * z / (2 * n)) / (1 + z * z / n)
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / (1 + z * z / n)
    return mid - half, mid + half


def sample_run():
    ops = tag.C.normals(SIZE, 0)
    idx = sorted(random.Random(SEED).sample(range(len(ops)), SAMPLE))
    rows, ct, ca = [], [], []
    for k in idx:
        op = ops[k]
        u = tag.to_check(op)
        t = spine(u)
        check(L.as_indices(t) == u, f'spine {k}')
        c0 = time.process_time()
        st, why = paths14.describe(tag, op)
        c1 = time.process_time()
        va, r = simple(t)
        c2 = time.process_time()
        code = key(u, SIZE)
        check(decode(code) == u, code)
        v = agree(code, [va, 'INF' if st == 'TAG-N' else 'UNKNOWN'])
        need = need_proof(op) if why.startswith('flow:') else None
        rows.append((k, code, st, why, va, r, v, need, tag.C.show(op)))
        ct.append(c1 - c0)
        ca.append(c2 - c1)
    return len(ops), idx, rows, ct, ca


def check_sample(total, idx, rows, ct, ca):
    pairs = Counter((st, va) for _, _, st, _, va, _, _, _, _ in rows)
    joint = Counter(v for *_, v, _, _ in rows)
    flow = [r for r in rows if r[3].startswith('flow:')]
    unk = joint['UNKNOWN']
    lo, hi = wilson(unk, len(rows))
    per = [a + b for a, b in zip(ct, ca)]
    hours = statistics.fmean(per) * total / 3600
    q = statistics.quantiles(per, n=100)
    ok = len(rows) == SAMPLE and hours <= BUDGET_HOURS and hi < UNKNOWN_BOUND
    report('sample', ok, f'H1, H2: {len(rows):,} of {total:,}, no conflict; ONE {joint["ONE"]:,}, INF '
           f'{joint["INF"]:,}, UNKNOWN {unk} = {unk / len(rows):.2%} (Wilson 95% {lo:.2%} to {hi:.2%}); '
           f'{len(flow)} flow refusals, {sum(bool(r[7]) for r in flow)} with a NEED proof; CPU '
           f'{statistics.fmean(per) * 1e3:.2f} ms per term, so {hours:.2f} core-hours for all')
    summary = {'seed': SEED, 'terms': len(rows), 'of': total,
               'indices_sha256': sha(''.join(f'{k}\n' for k in idx).encode()),
               'pairs': keyed(pairs), 'joint': keyed(joint), 'unknown': unk,
               'wilson95': [round(lo, 6), round(hi, 6)], 'flow_refusals': len(flow),
               'flow': keyed(Counter(('yes' if r[7] else 'UNKNOWN', r[6]) for r in flow))}
    timing = {'cpu_ms_per_term': {'TAG-N': round(statistics.fmean(ct) * 1e3, 3),
                                  'audit': round(statistics.fmean(ca) * 1e3, 3),
                                  'both': round(statistics.fmean(per) * 1e3, 3),
                                  'median': round(statistics.median(per) * 1e3, 3),
                                  'p99': round(q[98] * 1e3, 3), 'max': round(max(per) * 1e3, 1)},
              'extrapolated_core_hours': round(hours, 3)}
    table = [f'{c}\t{st}\t{why}\t{"-" if need is None else "yes" if need else "UNKNOWN"}\t{s}'
             for _, c, st, why, _, _, v, need, s in rows if v == 'UNKNOWN']
    return summary, timing, table


def derived_run():
    S15 = _load('size15words', HERE / 'size15words.py')
    totals, rows = S15.derived_rows()
    listing = S15.summary(totals, rows)['listing_sha256']
    out = []
    for r in rows:
        u = tag.to_check(r.F)
        t = spine(u)
        check(L.as_indices(t) == u, r.op)
        st, why = paths14.describe(tag, r.F)
        va, reason = simple(t)
        word = 'Lemma O' if r.need and r.closed else 'unbounded' if r.unb else '-'
        out.append({'op': r.op, 'code': key(u, SIZE), 'word': word, 'need': r.need, 'paths': need_proof(r.F),
                    'st': st, 'why': why, 'audit': va, 'reason': reason})
    return listing, out


def conflicts(derived, safe_one=False):
    bad = []
    for d in derived:
        va = 'ONE' if safe_one and d['reason'] == 'safe' else d['audit']
        vs = {va, 'INF' if d['st'] == 'TAG-N' else 'UNKNOWN', 'INF' if d['word'] == 'Lemma O' else 'UNKNOWN'}
        if {'ONE', 'INF'} <= vs:
            bad.append(d['op'])
    return bad


def joint_of(d):
    return 'UNKNOWN' if d['audit'] == 'UNKNOWN' and d['st'] != 'TAG-N' else 'ONE' if d['audit'] == 'ONE' else 'INF'


def check_derived(listing, derived):
    want = json.loads((ROOT / 'results/size15-words/summary.json').read_text(encoding='utf-8'))['listing_sha256']
    bad = conflicts(derived)
    lo = [d for d in derived if d['word'] == 'Lemma O']
    unb = [d for d in derived if d['word'] == 'unbounded']
    left = [d for d in unb if joint_of(d) == 'UNKNOWN']
    ok = (listing == want and len(derived) == 2126 and len(lo) == 1446 and len(unb) == 35 and not bad
          and not any(d['audit'] == 'ONE' for d in lo))
    report('derived', ok, f'H3, H4: listing SHA-256 {listing[:12]}… as in #188; {len(bad)} conflicts in '
           f'{len(derived):,}; of the {len(lo):,} that Lemma O settles, TAG-N certifies '
           f'{sum(d["st"] == "TAG-N" for d in lo):,}, the audit gives INF to '
           f'{sum(d["audit"] == "INF" for d in lo):,} and ONE to {sum(d["audit"] == "ONE" for d in lo)}; '
           f'of the {len(unb)} unbounded, TAG-N or the audit settles {len(unb) - len(left)} and leaves {len(left)}')
    summary = {
        'operators': len(derived), 'listing_sha256': listing, 'conflicts': len(bad),
        'by_word_route': {w: {'operators': len(g),
                              'tag_n': sum(d['st'] == 'TAG-N' for d in g),
                              'audit': keyed(Counter(d['audit'] for d in g)),
                              'joint': keyed(Counter(joint_of(d) for d in g)),
                              'flow_refusals': sum(d['why'].startswith('flow:') for d in g)}
                          for w in ['Lemma O', 'unbounded', '-']
                          for g in [[d for d in derived if d['word'] == w]]},
        'need': keyed(Counter((f'need.py {"yes" if d["need"] else "no"}', f'paths14 {"yes" if d["paths"] else "no"}')
                              for d in derived)),
        'unbounded_left': len(left),
    }
    table = [f'{d["op"]}\t{d["word"]}\t{"yes" if d["need"] else "no"}\t{"yes" if d["paths"] else "no"}\t'
             f'{d["why"]}\t{d["audit"]} {d["reason"]}' for d in derived if joint_of(d) == 'UNKNOWN']
    return summary, table


SAMPLE_HEAD = ('# The normal terms of the size-15 sample (seed 189) that TAG-N and the audit both leave (#189).\n'
               '# Columns: prefix, TAG-N, TAG-N reason, NEED for a flow refusal (paths14), operator.\n')
DERIVED_HEAD = ('# The derived operators of #188 that TAG-N and the audit both leave (#189).\n'
                '# Columns: operator, word route (Lemma O, unbounded or -), NEED by need.py, NEED by paths14, '
                'TAG-N reason, audit.\n')


def check_digest(summary, sample_table, derived_table):
    want = json.loads((OUT / 'summary.json').read_text(encoding='utf-8'))
    want.pop(TIMING, None)
    have = {k: v for k, v in summary.items() if k != TIMING}
    diff = sorted(k for k in set(want) | set(have) if want.get(k) != have.get(k))
    files_ok = ((OUT / 'sample-unknown.tsv').read_text(encoding='utf-8') == SAMPLE_HEAD + ''.join(
        ln + '\n' for ln in sample_table) and (OUT / 'derived-open.tsv').read_text(encoding='utf-8')
        == DERIVED_HEAD + ''.join(ln + '\n' for ln in derived_table))
    report('digest', not diff and files_ok, 'summary.json, sample-unknown.tsv and derived-open.tsv match the run'
           + (f'; differ: {diff}' if diff else '') + ('' if files_ok else '; a table differs'))


# ------------------------------------------------------------- full pass

def full(out, jobs, write):
    t0 = time.time()
    out.mkdir(parents=True, exist_ok=True)
    tags, audits, cpu = first_pass(SIZE, jobs)
    proofs = flow_proofs(SIZE, tags)
    files, pairs, joint, flow = tables(tags, audits, proofs)
    for name, data in files.items():
        (out / name).write_bytes(data)
        (out / name).with_suffix('.sha256').write_text(sha(data) + '\n')
    shards = ''.join(f'{sha(files[n])}  {n}\n' for n in sorted(files) if n.startswith(('tag-', 'audit-')))
    rows = {}
    for ln in files['normal.tsv'].decode().splitlines():
        c, v, r, st = ln.split('\t')
        rows[c] = v, r, st
    total, idx, srows, _, _ = sample_run()
    same = all(rows[c] == (v, r, st) for _, c, st, _, _, r, v, _, _ in srows)
    _, derived = derived_run()
    dsame = all(rows[d['code']] == (joint_of(d), d['reason'], d['st']) for d in derived)
    lemma_o = {d['code'] for d in derived if d['word'] == 'Lemma O'}
    left = [(c, need, s) for c, (need, v, r, s) in sorted(flow.items()) if v == 'UNKNOWN']
    cand = [f'{c}\t{need}\t{"Lemma O" if c in lemma_o else "-"}\t{s}' for c, need, s in left]
    receipt = {'issue': 189, 'size': SIZE, 'normal_terms': sum(joint.values()),
               'tag_n': sum(v for (st, _), v in pairs.items() if st == 'TAG-N'),
               'pairs': keyed(pairs), 'joint': keyed(joint), 'flow_refusals': len(flow), 'flow': flow_counts(flow),
               'normal_tsv_sha256': sha(files['normal.tsv']), 'flow_tsv_sha256': sha(files['flow.tsv']),
               'shards_sha256': sha(shards.encode()),
               'unknown_sha256': sha(''.join(f'{c}\n' for c, (v, _, _) in sorted(rows.items())
                                             if v == 'UNKNOWN').encode()),
               'audit_reasons': keyed(Counter(r for part in audits for _, _, _, r in part)),
               'flow_left_by_audit': len(left), 'flow_left_with_need': sum(need == 'yes' for _, need, _ in left),
               'flow_left_lemma_o': sum(c in lemma_o for c, _, _ in left),
               'unknown_lemma_o': sum(rows[c][0] == 'UNKNOWN' for c in lemma_o),
               'sample_agrees': same, 'derived_agrees': dsame,
               TIMING: {'cpu_hours': {k: round(v / 3600, 3) for k, v in cpu.items()},
                        'wall_seconds': round(time.time() - t0), 'jobs': jobs}}
    head = ('# The normal terms of size 15 that the flow check refuses and the audit leaves (#189).\n'
            '# Columns: prefix, NEED proof by paths14 (yes or UNKNOWN), word route of #188, operator.\n')
    text = head + ''.join(ln + '\n' for ln in cand)
    print(json.dumps(receipt, indent=2, ensure_ascii=False))
    if write:
        (OUT / 'full.json').write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
        (OUT / 'full-flow.tsv').write_text(text, encoding='utf-8')
        print(f'wrote {OUT / "full.json"} and {OUT / "full-flow.tsv"}')
        return
    want = json.loads((OUT / 'full.json').read_text(encoding='utf-8'))
    diff = sorted(k for k in set(want) | set(receipt) if k != TIMING and want.get(k) != receipt.get(k))
    ok = not diff and same and dsame and (OUT / 'full-flow.tsv').read_text(encoding='utf-8') == text
    report('full', ok, f'size 15: ONE {joint["ONE"]:,}, INF {joint["INF"]:,}, UNKNOWN {joint["UNKNOWN"]:,} of '
           f'{sum(joint.values()):,}; {len(flow):,} flow refusals; the sample and the derived operators agree; '
           f'full.json and full-flow.tsv match' + (f'; differ: {diff}' if diff else ''))
    sys.exit(0 if all(RESULTS) else 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--full', type=pathlib.Path, metavar='DIR')
    ap.add_argument('--jobs', type=int, default=4)
    cfg = ap.parse_args()
    if cfg.full:
        return full(cfg.full, cfg.jobs, cfg.write)
    t0 = time.time()
    check_sources()
    control, control_summary, cpu14 = check_control(cfg.jobs)
    total, idx, srows, ct, ca = sample_run()
    sample_summary, sample_timing, sample_table = check_sample(total, idx, srows, ct, ca)
    listing, derived = derived_run()
    derived_summary, derived_table = check_derived(listing, derived)
    check_mutants(control, derived)
    summary = {'issue': 189, 'size': SIZE, 'control14': control_summary, 'sample': sample_summary,
               'derived': derived_summary,
               TIMING: {'sample': sample_timing,
                        'control14_cpu_seconds': {k: round(v, 1) for k, v in cpu14.items()}}}
    if cfg.write:
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / 'summary.json').write_text(json.dumps(summary, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
        (OUT / 'sample-unknown.tsv').write_text(SAMPLE_HEAD + ''.join(ln + '\n' for ln in sample_table),
                                                encoding='utf-8')
        (OUT / 'derived-open.tsv').write_text(DERIVED_HEAD + ''.join(ln + '\n' for ln in derived_table),
                                              encoding='utf-8')
        print(f'wrote {OUT / "summary.json"}, sample-unknown.tsv and derived-open.tsv')
    else:
        check_digest(summary, sample_table, derived_table)
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS, {time.time() - t0:.1f}s')
    sys.exit(0 if all(RESULTS) else 1)


if __name__ == '__main__':
    if os.environ.get('PYTHONHASHSEED') != '0':
        os.environ['PYTHONHASHSEED'] = '0'      # as the census ran; the workers inherit it
        os.execv(sys.executable, [sys.executable, *sys.orig_argv[1:]])
    main()
