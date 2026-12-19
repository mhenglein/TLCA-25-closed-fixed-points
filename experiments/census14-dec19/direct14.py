"""Direct tests for operators with no recorded small normal form."""
import argparse
from collections import Counter
from pathlib import Path
import time

from normal14 import (PARTS, agree, census, check, decode, develop, finish, seal, tag)
from raw14 import records
from extra14 import need_routes
import paths14
import redexes13 as R


def normal_form(t, fuel=400, cap=1000):
    seen = set()
    for _ in range(fuel):
        if t in seen:
            return None
        seen.add(t)
        v = R.nf_step(t)
        if v is None:
            return t
        if develop.size(v) > cap:
            return None
        t = v
    return None


def basic_nf(f):
    if not R.is_lam(f) or not R.E.normal(f):
        return None
    basic = R.E.basic(f)
    if basic in ('head', 'safe'):
        return 'nf-' + basic
    if R.T.protected(f[0]):
        return 'nf-path'
    return None


def direct(f):
    one = develop.erase(f)
    inf = []
    if R.E.relevant(f):
        inf.append('lambdaI')
    path = list(develop.path(f))
    for x in path:
        if develop.size(x) <= 82:
            kind = basic_nf(x)
            if kind:
                inf.append(kind)
                break
    if R.OMEGA in path:
        inf.append('omega')
    # head_run stops on a cycle, a limit or a head normal form.
    seq, hnf = R.head_run(f, steps=80, cap=1000)
    if hnf is not None:
        d = 0
        while R.is_lam(hnf):
            d += 1
            hnf = hnf[0]
        if d and R.spine(hnf)[0] == d-1:
            inf.append('head')
    if R.wh_run(f, steps=80, cap=1000)[0] == 'cycle':
        inf.append('cycle')
    if not inf:
        # The first eight head reducts, plus a normal form when available.
        nf = normal_form(f)
        if nf is not None:
            kind = basic_nf(nf)
            if kind:
                inf.append('lo-' + kind)
        if any(R.is_lam(t) and R.route(t[0], 0) is not None for t in seq[:8]):
            inf.append('route')
    op = census(f)
    if paths14.describe(tag, op)[0] == 'TAG-N':
        inf.append('TAG-N')
    if not inf and not one:
        for t in dict.fromkeys(path + seq[:4]):
            if develop.size(t) <= 32 and R.is_lam(t):
                st, _ = need_routes(census(t))
                if st != '-':
                    inf.append(st)
                    break
    v = agree(R.show(f), ['ONE' if one else 'UNKNOWN', 'INF' if inf else 'UNKNOWN'])
    return v, one or (inf[0] if inf else '-'), ','.join(inf) or '-'


def residual(out):
    return [code for _, code, j, _ in records(out) if j == -1]


def run(out):
    start = time.monotonic()
    todo = residual(out)
    print('direct', len(todo), flush=True)
    for part in range(PARTS):
        p = out / f'direct-{part:02d}.tsv'
        if seal(p):
            continue
        tally = Counter()
        with p.with_suffix('.partial').open('w') as f:
            for code in todo[part::PARTS]:
                v, why, also = direct(decode(code))
                tally[why] += 1
                print(code, v, why, also, sep='\t', file=f, flush=True)
        finish(p)
        print(part, sorted(tally.items()), round(time.monotonic() - start, 2), flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    run(ap.parse_args().out)
