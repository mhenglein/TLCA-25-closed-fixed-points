"""Independent, optional #172 overlap. This file supplies no baseline verdict."""
from argparse import ArgumentParser
from collections import Counter
import importlib.util
from pathlib import Path
from normal14 import PARTS, check, seal, tag
from tag14 import sha

# trees.py from 1e8d68453c1d6b2848139bc633d77189f6fb1fc1
TREES = '4f0d734a013eae063d94bf9be91900e4ea0357ff5a84f6bce1a5dc396a821465'


def overlap(out, source, flow):
    check(sha(source) == TREES, 'wrong #172 source')
    spec = importlib.util.spec_from_file_location('trees', source)
    trees = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(trees)
    check(trees.T is tag, 'not the pinned TAG-N module')
    trees.controls()
    extra = {}
    for i in range(PARTS):
        p = out / f'extra-{i:02d}.tsv'
        check(seal(p), p)
        with p.open() as src:
            for row in src:
                c, v, *_ = row.split('\t')
                check(c not in extra, c)
                extra[c] = v
    tally = Counter()
    with flow.open() as f:
        next(f)
        for row in f:
            code, need, audit, _, name = row.rstrip('\n').split('\t')
            if need != 'yes':
                continue
            op = tag.S.parse(name)
            m = tag.ddp(op)
            hits = tag.flow_check(m)[0]
            check(hits and tag.N.certificate(op) is not None, code)
            proof = trees.certificate(m, hits)
            if proof is not None:
                family = {trees.make_tag(proof, j) for j in range(3)}
                check(len(family) == 3 and not trees.observed(m, family), code)
            current = extra[code] if audit == 'UNKNOWN' else audit
            check(current != 'ONE', code)
            tally[audit, current, 'tree' if proof is not None else '-'] += 1
    print('first pass / complementary pass / optional #172', sorted(tally.items()))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('source', type=Path)
    ap.add_argument('flow', type=Path)
    args = ap.parse_args()
    overlap(args.out, args.source, args.flow)
