"""Try all three complementary routes on every remaining normal operator."""
from argparse import ArgumentParser, Namespace
from collections import Counter
from pathlib import Path
import time

from normal14 import (PARTS, agree, census, check, decode, develop, finish, seal, tag)
import paths14
import template

C, D = tag.C, tag.N
CFG = Namespace(proposed=True, cap=400, fuel=400, hfuel=400, iters=6, depth=3,
                shape_fuel=2000, shape_cap=600, shape_steps=12, shape_states=60)
SELF = D.V.config([])
TPL = template.config([])
FPS = [x for n in range(1, 9) for x in C.normals(n, 0)]


def need_routes(op):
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


def normal_tests(code):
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
    v = agree(code, [a if a in ('ONE', 'INF') else 'UNKNOWN',
                     'INF' if temp == 'CERT' or other != '-' else 'UNKNOWN',
                     'ONE' if erase != '-' else 'UNKNOWN'])
    return v, a, reason, temp, replay, other, erase


def remaining(out):
    p = out / 'normal.tsv'
    check(seal(p), 'normal')
    with p.open() as f:
        return sorted(line.split('\t')[0] for line in f if line.split('\t')[1] == 'UNKNOWN')


def run(out):
    todo = remaining(out)
    start = time.monotonic()
    print('remaining', len(todo), flush=True)
    for part in range(PARTS):
        target = out / f'extra-{part:02d}.tsv'
        if seal(target):
            continue
        tally = Counter()
        with target.with_suffix('.partial').open('w') as f:
            for code in todo[part::PARTS]:
                result = normal_tests(code)
                tally[result[0]] += 1
                print(code, *result, sep='\t', file=f, flush=True)
        finish(target)
        print(part, sorted(tally.items()), round(time.monotonic() - start, 2), flush=True)


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    run(ap.parse_args().out)
