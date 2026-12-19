"""Report the size-14 TAG-N refusals due to flow for independent follow-up."""
import argparse
from collections import Counter
from pathlib import Path
from normal14 import PARTS, check, key, rows, seal, tag
import paths14


def run(out, report):
    refused = {}
    for part in range(PARTS):
        for _, (_, reason, name) in rows(out, 'tag', part):
            if not reason.startswith('flow:'):
                continue
            op = tag.S.parse(name)
            code = key(tag.to_check(op))
            check(code not in refused and tag.flow_check(tag.ddp(op))[0], code)
            proof = paths14.search(tag.N, op)
            if proof:
                check(paths14.replay(tag.N, op, proof), code)
            refused[code] = 'yes' if proof else 'UNKNOWN', name
    p = out / 'normal.tsv'
    check(seal(p), 'normal')
    with p.open() as src:
        audit = {c: (v, why) for c, v, why, _ in
                 (line.rstrip().split('\t') for line in src) if c in refused}
    hist = Counter()
    with report.open('w') as dest:
        print('prefix', 'need', 'audit', 'test', 'operator', sep='\t', file=dest)
        for code, (need, name) in sorted(refused.items()):
            status, test = audit[code]
            check(not (need == 'yes' and status == 'ONE'), code)
            hist[need, status] += 1
            print(code, need, status, test, name, sep='\t', file=dest)
    print(len(refused), sorted(hist.items()))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('report', type=Path)
    args = ap.parse_args()
    run(args.out, args.report)
