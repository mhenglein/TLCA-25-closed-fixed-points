"""SIZE15EXTRA, the complementary tests of the size-14 census on the normal terms of size 15 that the first pass leaves (#190).

The census of #171 (frozen draft 3465b8f) settled the 1,684 normal terms of
size 14 that its first pass left UNKNOWN with extra14.py. On each term it runs

  census    the census of census-13, with proposed routes and the closed
            normal fixed candidates through size eight
  template  the template certificate, with its bounded replay
  need      selfcall, selfvac, WIT, BT and NEED, with the path search of
            paths14.py, in their priority order
  erasure   a common reduct of F^k p and F^k I, through power eight

A term gets INF from the census, a template certificate or a need route, and
ONE from the census or erasure. Opposite answers stop the run.

size15tag.py ran the first pass at size 15 (#189) and leaves 10,485 normal
terms UNKNOWN. By Lemma F and Theorem TAG-N, only the 1,297 of them that the
flow check refuses can be counterexamples; results/size15-tag/full-flow.tsv
lists them. With --full this script runs the tests of extra14.py, unchanged
except for one more digit in the prefix code, on all 10,485. On the terms they
leave it adds two diagnostics, which give no verdict: BT under need on F
(bindtime.bt with assume_need) on the flow refusals, and the search of
need.loses for a reduct of G^n w without w on all of them.

Checks, each PASS or FAIL:

  sources   the SHA-256 of the copies and modules that size15tag.py checks
  control   size 14: the first pass of size15tag.py gives the census's
            normal.tsv byte for byte, and the tests on its 1,684 UNKNOWN terms
            give the census's extra-NN.tsv shards byte for byte: shards 0 to 3
            by default, all 32 with --full
  recheck   the tests on 64 of the 1,297 flow refusals and on 32 of the 200
            terms of the committed sample of the other 9,188, chosen with
            seed 190, give their rows in results/size15-extra/flow.tsv and
            sample.tsv
  mutants   changed tests, a changed digit and a changed byte are caught: the
            control's digests differ, or the run stops at a conflict
  digest    summary.json matches the run, except the timings

--full DIR runs the control on all 32 shards and the tests on all 10,485 terms
instead, then the diagnostics. DIR must hold normal.tsv and flow.tsv from
size15tag.py --full DIR; their SHA-256 are checked against
results/size15-tag/full.json. The rows of all 10,485 terms go to
DIR/extra15.tsv, outside Git, and full.json records their SHA-256. full.json,
flow.tsv, sample.tsv, left-flow.tsv and left-other.tsv in results/size15-extra
are compared with the run, or written there with --write. --jobs sets the number of worker processes (4). The
script restarts itself with PYTHONHASHSEED=0, as the census ran.
"""
import argparse
import importlib.util
import json
import multiprocessing as mp
import os
import pathlib
import random
import statistics
import sys
import time
from argparse import Namespace
from collections import Counter

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = ROOT / 'results' / 'size15-extra'
TAGOUT = ROOT / 'results' / 'size15-tag'


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


S15 = _load('size15tag', HERE / 'size15tag.py')    # sets sys.path and the recursion limit
import template  # noqa: E402

tag, paths14, develop = S15.tag, S15.paths14, S15.develop
check, sha, decode, agree, keyed, wilson = S15.check, S15.sha, S15.decode, S15.agree, S15.keyed, S15.wilson
C, D = tag.C, tag.N
CFG = Namespace(proposed=True, cap=400, fuel=400, hfuel=400, iters=6, depth=3,
                shape_fuel=2000, shape_cap=600, shape_steps=12, shape_states=60)
SELF = D.V.config([])
TPL = template.config([])
FPS = [x for n in range(1, 9) for x in C.normals(n, 0)]
PARTS, SEED, SAMPLE = 32, 190, 200
RECHECK_FLOW, RECHECK_SAMPLE = 64, 32
CONTROL_SHARDS = (0, 1, 2, 3)
TIMING = S15.TIMING
RESULTS = []


def report(name, ok, detail):
    RESULTS.append(ok)
    print(f'{"PASS" if ok else "FAIL"}  {name:8s} {detail}', flush=True)


# ------------------------------------------------------------- the tests of extra14.py

def census(t):
    """normal14.census: the census's form of a decoded term."""
    if isinstance(t, int):
        return ('v', t)
    if len(t) == 1:
        return ('l', census(t[0]))
    return ('a', census(t[0]), census(t[1]))


def need_routes(op):
    """extra14.need_routes."""
    st, why, _ = D.B.certify(op, SELF)
    if st != '-':
        check(st in ('C002', 'ZERO', 'INJ', 'CYCLE', 'WIT', 'BT'), st)
        return st, why
    for path, g in D.W.targets(op, SELF):
        if D.B.bt(g, assume_need=True) is not None:
            continue
        proof = paths14.search(D, g)
        if proof is not None:
            check(paths14.replay(D, g, proof), path)
            return 'NEED', path
    return '-', why


def raw_tests(code):
    """extra14.normal_tests without the joint verdict:
    (census, reason, template, replay, need route, erasure)."""
    f = decode(code)
    op = census(f)
    a, proofs, _, _ = C.certify(op, FPS, CFG)
    check(a in ('ONE', 'INF', 'DICHOTOMY', 'UNSETTLED'), f'{code} {a} {proofs}')
    reason = next((p.split(':')[0] for v, p in proofs if v == a), '-')
    temp, _, system = template.run(op, TPL)
    replay = '-'
    if temp == 'CERT':
        res, level = system.replay(TPL.levels, TPL.replay_fuel, TPL.replay_cap)
        check(not res.startswith('FAIL'), f'template {code}: {res}')
        replay = f'{res.split()[0]}-{level}'
    other, _ = need_routes(op)
    erase = develop.erase(f, 8) or '-'
    return a, reason, temp, replay, other, erase


def verdict(code, raw):
    """extra14's joint verdict; opposite answers raise ValueError."""
    a, _, temp, _, other, erase = raw
    return agree(code, [a if a in ('ONE', 'INF') else 'UNKNOWN',
                        'INF' if temp == 'CERT' or other != '-' else 'UNKNOWN',
                        'ONE' if erase != '-' else 'UNKNOWN'])


def row(code, raw):
    """One line of extra-NN.tsv, as extra14.run prints it."""
    return '\t'.join((code, verdict(code, raw), *raw)) + '\n'


def work(job):
    """One unit in order, in one process, as extra14.run does a shard:
    the raw results and the CPU seconds of each term."""
    name, codes = job
    out = []
    for code in codes:
        c0 = time.process_time()
        raw = raw_tests(code)
        out.append((code, raw, time.process_time() - c0))
    return name, out


def run(jobs_list, jobs):
    """{name: [(code, raw, cpu)]}, the units run by a pool of worker processes."""
    if jobs > 1:
        with mp.get_context('spawn').Pool(jobs) as pool:
            done = dict(pool.imap_unordered(work, jobs_list, chunksize=1))
    else:
        done = dict(map(work, jobs_list))
    return done


# ------------------------------------------------------------- inputs and tables

def unknown_codes(normal):
    """extra14.remaining: the sorted prefixes that normal.tsv leaves UNKNOWN."""
    return sorted(ln.split('\t')[0] for ln in normal.decode().splitlines() if ln.split('\t')[1] == 'UNKNOWN')


def flow_group():
    """The 1,297 flow refusals that the first pass leaves, from #189:
    {prefix: (NEED proof, word route, operator)}."""
    group = {}
    for ln in (TAGOUT / 'full-flow.tsv').read_text(encoding='utf-8').splitlines():
        if ln and not ln.startswith('#'):
            c, need, word, s = ln.split('\t')
            group[c] = need, word, s
    return group


def reference(name):
    ref = {}
    for ln in (OUT / name).read_text(encoding='utf-8').splitlines():
        if ln and not ln.startswith('#'):
            digest, file = ln.split('  ')
            ref[file] = digest
    return ref


def show(code):
    return C.show(census(decode(code)))


def committed(name):
    """{prefix: the first eight columns} of a committed table."""
    rows = {}
    for ln in (OUT / name).read_text(encoding='utf-8').splitlines():
        if ln and not ln.startswith('#'):
            cols = ln.split('\t')
            rows[cols[0]] = '\t'.join(cols[:8]) + '\n'
    return rows


def cost(cpus):
    xs = sorted(cpus)
    if not xs:
        return {}
    return {'terms': len(xs), 'core_hours': round(sum(xs) / 3600, 3), 'mean_s': round(statistics.mean(xs), 3),
            'median_s': round(statistics.median(xs), 3), 'p99_s': round(xs[min(len(xs) - 1, int(0.99 * len(xs)))], 2),
            'max_s': round(xs[-1], 2)}


def routes(results):
    """How each test answered, over [(code, raw, cpu)]."""
    return {'census': keyed(Counter(raw[0] for _, raw, _ in results)),
            'template': keyed(Counter(raw[2] for _, raw, _ in results)),
            'need': keyed(Counter(raw[4] for _, raw, _ in results)),
            'erasure': keyed(Counter('-' if raw[5] == '-' else 'join' for _, raw, _ in results))}


def verdicts(results):
    """Joint verdicts, with CONFLICT for opposite answers."""
    out = {}
    for code, raw, _ in results:
        try:
            out[code] = verdict(code, raw)
        except ValueError:
            out[code] = 'CONFLICT'
    return out


# ------------------------------------------------------------- checks

def check_sources():
    bad = [p for p, d in S15.SOURCES.items() if sha((ROOT / p).read_bytes()) != d]
    report('sources', not bad, f'the SHA-256 of the {len(S15.SOURCES)} files are those of 3465b8f'
           + (f'; differ: {bad}' if bad else ''))


def control_inputs(jobs):
    """The census's normal.tsv of size 14, from the first pass of size15tag.py."""
    tags, audits, _ = S15.first_pass(14, jobs)
    proofs = S15.flow_proofs(14, tags)
    files, _, _, _ = S15.tables(tags, audits, proofs)
    return files['normal.tsv']


def control_jobs(normal, shards):
    todo = unknown_codes(normal)
    return todo, [(('control', p), todo[p::PARTS]) for p in shards]


def shard_tables(done, mutation=None):
    """extra-NN.tsv of each control shard; None for a shard that stops at a conflict."""
    tables = {}
    for (group, p), results in done.items():
        if group != 'control':
            continue
        try:
            tables[p] = ''.join(row(*mutate(code, raw, mutation)) for code, raw, _ in results).encode()
        except ValueError:
            tables[p] = None
    return tables


def mutate(code, raw, mutation):
    a, reason, temp, replay, other, erase = raw
    if mutation == 'template-off':
        temp, replay = 'NONE', '-'
    elif mutation == 'need-off':
        other = '-'
    elif mutation == 'census-off':
        a, reason = 'UNSETTLED', '-'
    elif mutation == 'census-one':
        a = 'ONE'
    elif mutation == 'digits':
        code = code.translate(str.maketrans('01', '10'))
    return code, (a, reason, temp, replay, other, erase)


def check_control(normal, todo, done, shards):
    ref14 = S15.reference()
    ref = reference('census14-extra.sha256')
    tables = shard_tables(done)
    same = sorted(p for p, data in tables.items() if data is not None and sha(data) == ref[f'extra-{p:02d}.tsv'])
    results = [x for (g, _), rs in done.items() if g == 'control' for x in rs]
    vs = Counter(verdicts(results).values())
    normal_ok = sha(normal) == ref14['normal.tsv']
    ok = normal_ok and len(todo) == 1684 and len(ref) == 32 and same == sorted(shards)
    if len(shards) == PARTS:
        ok = ok and vs == Counter(INF=1594, ONE=36, UNKNOWN=54)
    report('control', ok, f'size 14: normal.tsv {"matches" if normal_ok else "differs"}; {len(todo):,} UNKNOWN; '
           f'{len(same)} of {len(shards)} extra shards match byte for byte; on their {len(results):,} terms '
           f'INF {vs["INF"]:,}, ONE {vs["ONE"]:,}, UNKNOWN {vs["UNKNOWN"]:,}, conflicts {vs["CONFLICT"]}')
    return {'normal_tsv_matches': normal_ok, 'unknown': len(todo), 'shards': len(shards),
            'shards_matched': len(same), 'terms': len(results), 'verdicts': keyed(vs)}


def check_mutants(done, shards):
    ref = reference('census14-extra.sha256')
    caught = []
    for mutation in ('template-off', 'need-off', 'census-off', 'digits', 'census-one'):
        tables = shard_tables(done, mutation)
        stops = any(data is None for data in tables.values())
        differs = any(data is not None and sha(data) != ref[f'extra-{p:02d}.tsv'] for p, data in tables.items())
        caught.append((mutation, stops or differs, 'conflict' if stops else 'digest'))
    p = min(shards)
    data = bytearray(shard_tables(done)[p])
    data[len(data) // 2] ^= 1
    caught.append(('byte', sha(bytes(data)) != ref[f'extra-{p:02d}.tsv'], 'digest'))
    ok = all(c for _, c, _ in caught)
    report('mutants', ok, f'caught {sum(c for _, c, _ in caught)} of {len(caught)}: '
           + ', '.join(f'{m} by {how}' if c else f'{m} MISSED' for m, c, how in caught))
    return {m: how if c else 'missed' for m, c, how in caught}


def sample_codes(normal, flow):
    others = sorted(set(unknown_codes(normal)) - set(flow))
    return others, sorted(random.Random(SEED).sample(others, SAMPLE))


def recheck_jobs(jobs):
    flow = sorted(committed('flow.tsv'))
    sample = sorted(committed('sample.tsv'))
    rng = random.Random(SEED)
    picks = sorted(rng.sample(flow, RECHECK_FLOW)) + sorted(rng.sample(sample, RECHECK_SAMPLE))
    return [(('recheck', i), picks[i::jobs]) for i in range(jobs)]


def check_recheck(done):
    want = committed('flow.tsv') | committed('sample.tsv')
    results = [x for (g, _), rs in done.items() if g == 'recheck' for x in rs]
    same = sum(row(code, raw) == want.get(code) for code, raw, _ in results)
    flow = flow_group()
    ok = (same == len(results) == RECHECK_FLOW + RECHECK_SAMPLE and len(committed('flow.tsv')) == len(flow) == 1297
          and set(committed('flow.tsv')) == set(flow) and len(committed('sample.tsv')) == SAMPLE)
    report('recheck', ok, f'{same} of {len(results)} rows match flow.tsv and sample.tsv '
           f'({RECHECK_FLOW} flow refusals, {RECHECK_SAMPLE} sample terms)')
    return {'rows': len(results), 'match': same}


# ------------------------------------------------------------- the full run

FLOW_HEAD = ('# The 1,297 normal terms of size 15 that the flow check refuses and the first pass leaves (#189),\n'
             '# with the tests of extra14.py (#190). Columns: prefix, verdict, census, reason, template, replay,\n'
             '# need route, erasure (the row of extra-NN.tsv), NEED proof by paths14, word route of #188, operator.\n')
SAMPLE_HEAD = ('# A uniform sample (seed 190) of 200 of the other 9,188 normal terms of size 15 that the first pass\n'
               '# leaves (#189), all of which pass the flow check, with the tests of extra14.py (#190). Columns:\n'
               '# prefix, verdict, census, reason, template, replay, need route, erasure, operator.\n')
LEFT_HEAD = ('# The flow refusals of size 15 that the tests of extra14.py leave and the word route does not settle\n'
             '# (#190): by Lemma F and Theorem TAG-N, the only normal terms of size 15 that can be counterexamples,\n'
             '# conditionally on unreviewed results. Columns: prefix, NEED proof by paths14, census, template,\n'
             '# BT under need on F (bindtime.bt with assume_need), reduct of G^n w without w (need.loses), operator.\n'
             '# The last two are diagnostics, not verdicts.\n')
OTHER_HEAD = ('# The other normal terms of size 15 that the tests of extra14.py leave (#190). All pass the flow check,\n'
              '# so each has one class or infinitely many (Lemma F and Theorem TAG-N). Columns: prefix, census,\n'
              '# template, reduct of G^n w without w (need.loses, a diagnostic, not a verdict), operator.\n')


def line(code, raw, v):
    return '\t'.join((code, v, *raw)) + '\n'


def diag_work(job):
    """BT under need on F, where asked, and the search of need.loses for a
    reduct of G^n w without w, with the CPU seconds of each term."""
    bt, codes = job
    out = []
    for code in codes:
        op = census(decode(code))
        c0 = time.process_time()
        b = ('passes' if D.B.bt(op, assume_need=True) is None else 'fails') if bt else '-'
        lost = D.loses(op)
        out.append((code, b, '-' if lost is None else f'n={lost[0]}', time.process_time() - c0))
    return out


def diagnose(flow_left, other_left, jobs):
    units = [(True, flow_left[i::jobs]) for i in range(jobs)] + [(False, other_left[i::jobs]) for i in range(jobs)]
    if jobs > 1:
        with mp.get_context('spawn').Pool(jobs) as pool:
            done = pool.map(diag_work, units, chunksize=1)
    else:
        done = list(map(diag_work, units))
    return {code: (b, lost, cpu) for part in done for code, b, lost, cpu in part}


def tables_dir(path):
    full = json.loads((TAGOUT / 'full.json').read_text(encoding='utf-8'))
    normal, flowtsv = (path / 'normal.tsv').read_bytes(), (path / 'flow.tsv').read_bytes()
    check(sha(normal) == full['normal_tsv_sha256'], 'normal.tsv is not that of results/size15-tag/full.json')
    check(sha(flowtsv) == full['flow_tsv_sha256'], 'flow.tsv is not that of results/size15-tag/full.json')
    left = sorted(ln.split('\t')[0] for ln in flowtsv.decode().splitlines()[1:] if ln.split('\t')[2] == 'UNKNOWN')
    return normal, left, full


def full(path, jobs, write):
    t0 = time.time()
    check_sources()
    normal15, flow_left, full15 = tables_dir(path)
    flow = flow_group()
    check(sorted(flow) == flow_left, 'full-flow.tsv and flow.tsv list different terms')
    others, sample = sample_codes(normal15, flow)
    check(len(others) == 9188, len(others))
    normal14 = control_inputs(jobs)
    todo, units = control_jobs(normal14, range(PARTS))
    codes = sorted(flow)
    units += [((group, p), part[p::PARTS]) for group, part in (('flow', codes), ('others', others))
              for p in range(PARTS)]
    units.sort(key=lambda u: -len(u[1]))
    done = run(units, jobs)
    control = check_control(normal14, todo, done, range(PARTS))
    mutants = check_mutants(done, range(PARTS))
    res = {g: sorted((x for (h, _), rs in done.items() if h == g for x in rs), key=lambda x: x[0])
           for g in ('flow', 'others')}
    vf, vo = verdicts(res['flow']), verdicts(res['others'])
    raw = {code: r for code, r, _ in res['flow'] + res['others']}
    left = [c for c in codes if vf[c] == 'UNKNOWN' and flow[c][1] == '-']
    left_other = [c for c in others if vo[c] == 'UNKNOWN']
    diag = diagnose(left, left_other, jobs)
    bad = [c for c, v in {**vf, **vo}.items() if v == 'CONFLICT']
    # H3. By Lemma N an erasure join or a reduct of G^n w without w excludes need, so either conflicts
    # with a NEED proof of flow14.py; Lemma O gives infinitely many classes, so ONE conflicts with it.
    bad += [c for c in codes if (flow[c][0] == 'yes' and raw[c][5] != '-') or (flow[c][1] != '-' and vf[c] == 'ONE')]
    bad += [c for c in left if flow[c][0] == 'yes' and diag[c][1] != '-']
    table = ''.join(line(c, raw[c], vf[c] if c in vf else vo[c]) for c in sorted(raw)).encode()
    (path / 'extra15.tsv').write_bytes(table)
    receipt = {
        'issue': 190, 'size': 15, 'unknown_terms': full15['joint']['UNKNOWN'],
        'flow_refusals_left_by_first_pass': len(codes),
        'flow': {'verdicts': keyed(Counter(vf.values())),
                 'by_need_proof': keyed(Counter((flow[c][0], vf[c]) for c in codes)),
                 'routes': routes(res['flow']), 'left': len(left),
                 'left_with_need_proof': sum(flow[c][0] == 'yes' for c in left),
                 'lemma_o': {c: vf[c] for c in codes if flow[c][1] != '-'},
                 'left_diagnostics': keyed(Counter((flow[c][0], *diag[c][:2]) for c in left))},
        'others': {'terms': len(others), 'verdicts': keyed(Counter(vo.values())), 'routes': routes(res['others']),
                   'left': len(left_other), 'left_diagnostics': keyed(Counter(diag[c][1] for c in left_other))},
        'left_total': len(left) + len(left_other),
        'sample': {'size': SAMPLE, 'seed': SEED, 'verdicts': keyed(Counter(vo[c] for c in sample))},
        'extra15_tsv_sha256': sha(table), 'conflicts': bad, 'control14': control, 'mutants': mutants,
        TIMING: {'flow': cost([x[2] for x in res['flow']]), 'others': cost([x[2] for x in res['others']]),
                 'control14': cost([x[2] for (g, _), rs in done.items() if g == 'control' for x in rs]),
                 'diagnostics': cost([d[2] for d in diag.values()]),
                 'wall_seconds': round(time.time() - t0), 'jobs': jobs}}
    flow_text = FLOW_HEAD + ''.join(line(c, raw[c], vf[c]).rstrip('\n') + f'\t{flow[c][0]}\t{flow[c][1]}\t{flow[c][2]}\n'
                                    for c in codes)
    sample_text = SAMPLE_HEAD + ''.join(line(c, raw[c], vo[c]).rstrip('\n') + f'\t{show(c)}\n' for c in sample)
    left_text = LEFT_HEAD + ''.join(f'{c}\t{flow[c][0]}\t{raw[c][0]}\t{raw[c][2]}\t{diag[c][0]}\t{diag[c][1]}\t'
                                    f'{flow[c][2]}\n' for c in left)
    other_text = OTHER_HEAD + ''.join(f'{c}\t{raw[c][0]}\t{raw[c][2]}\t{diag[c][1]}\t{show(c)}\n' for c in left_other)
    texts = {'flow.tsv': flow_text, 'sample.tsv': sample_text, 'left-flow.tsv': left_text,
             'left-other.tsv': other_text}
    print(json.dumps(receipt, indent=2, ensure_ascii=False))
    if write:
        if not all(RESULTS) or bad:
            print('nothing written: a check failed or the tests conflict')
            sys.exit(1)
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / 'full.json').write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
        for name, text in texts.items():
            (OUT / name).write_text(text, encoding='utf-8')
        print(f'wrote full.json, {", ".join(texts)} in {OUT}, and extra15.tsv in {path}')
        return
    want = json.loads((OUT / 'full.json').read_text(encoding='utf-8'))
    diff = sorted(k for k in set(want) | set(receipt) if k != TIMING and want.get(k) != receipt.get(k))
    diff += [n for n, text in texts.items() if (OUT / n).read_text(encoding='utf-8') != text]
    ok = not diff and not bad
    report('full', ok, f'size 15: of the {len(codes):,} flow refusals INF {groups_total(vf, "INF"):,}, '
           f'ONE {groups_total(vf, "ONE"):,}, UNKNOWN {groups_total(vf, "UNKNOWN"):,}, and {len(left):,} left after '
           f'the word route; of the other {len(others):,}, UNKNOWN {len(left_other):,}; conflicts {len(bad)}; '
           f'receipts match' + (f'; differ: {diff}' if diff else ''))
    sys.exit(0 if all(RESULTS) else 1)


def groups_total(vs, v):
    return sum(x == v for x in vs.values())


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
    normal14 = control_inputs(cfg.jobs)
    todo, units = control_jobs(normal14, CONTROL_SHARDS)
    units += recheck_jobs(cfg.jobs)
    done = run(units, cfg.jobs)
    control = check_control(normal14, todo, done, CONTROL_SHARDS)
    recheck = check_recheck(done)
    mutants = check_mutants(done, CONTROL_SHARDS)
    summary = {'issue': 190, 'size': 15, 'control14': control, 'recheck': recheck, 'mutants': mutants,
               TIMING: {'wall_seconds': round(time.time() - t0), 'jobs': cfg.jobs}}
    if cfg.write:
        if not all(RESULTS):
            print('nothing written: a check failed')
            sys.exit(1)
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / 'summary.json').write_text(json.dumps(summary, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
        print(f'wrote {OUT / "summary.json"}')
    else:
        want = json.loads((OUT / 'summary.json').read_text(encoding='utf-8'))
        diff = sorted(k for k in set(want) | set(summary) if k != TIMING and want.get(k) != summary.get(k))
        report('digest', not diff, 'summary.json matches the run' + (f'; differs: {diff}' if diff else ''))
    print(f'{sum(RESULTS)} of {len(RESULTS)} checks PASS, {time.time() - t0:.1f}s')
    sys.exit(0 if all(RESULTS) else 1)


if __name__ == '__main__':
    if os.environ.get('PYTHONHASHSEED') != '0':
        os.environ['PYTHONHASHSEED'] = '0'      # as the census ran; the workers inherit it
        os.execv(sys.executable, [sys.executable, *sys.orig_argv[1:]])
    main()
