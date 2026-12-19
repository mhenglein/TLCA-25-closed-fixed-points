"""Reclassify reached normal forms. Do not infer a verdict from size alone."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from normal14 import (L, N, agree, census, check, finish, key, seal, simple, tag)
from extra14 import normal_tests
from raw14 import records
import paths14


def run(out):
    targets = Counter(t for _, _, j, t in records(out) if j > 0)
    print(len(targets), 'different targets', sum(targets.values()), 'transfers', flush=True)
    p = out / 'targets.tsv'
    tallies = Counter()
    with p.with_suffix('.partial').open('w') as f:
        for n in range(2, N+1):
            for t in L.normal(n, 0):
                u = L.as_indices(t)
                code = key(u)
                if code not in targets:
                    continue
                multiplicity = targets.pop(code)
                status, name = simple(t)
                other, _ = paths14.describe(tag, census(u))
                v = agree(code, [status, 'INF' if other == 'TAG-N' else 'UNKNOWN'])
                if v == 'UNKNOWN':
                    extra = normal_tests(code)
                    v, reason = extra[0], '/'.join(extra[1:])
                else:
                    reason = name if name != '-' else other
                tallies[v, reason] += multiplicity
                print(code, multiplicity, v, reason, sep='\t', file=f)
            print(n, len(targets), flush=True)
    check(not targets, 'missing transfer target')
    finish(p)
    print('by source', sorted(tallies.items()))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    run(ap.parse_args().out)
