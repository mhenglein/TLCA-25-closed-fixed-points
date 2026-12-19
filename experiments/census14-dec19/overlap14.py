"""Independent, optional #172 overlap. This file supplies no baseline verdict."""
from argparse import ArgumentParser
from collections import Counter
import importlib.util
from pathlib import Path
from normal14 import PARTS, check, key, seal, tag
from powers14 import loss
from tag14 import sha

# trees.py from 1e8d68453c1d6b2848139bc633d77189f6fb1fc1
TREES = '4f0d734a013eae063d94bf9be91900e4ea0357ff5a84f6bce1a5dc396a821465'


def overlap(out, source, flow, last=None):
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
                c, v, _, _, template, *_ = row.split('\t')
                check(c not in extra, c)
                extra[c] = v, template
    hand = {}
    if last:
        with last.open() as src:
            next(src)
            for row in src:
                idx, c, *_ = row.split('\t')
                hand[c] = int(idx)
        check(len(hand) == 54, 'hand list')
    tally, later = Counter(), Counter()
    seen = set()
    with flow.open() as f:
        next(f)
        for row in f:
            code, need, audit, reason, name = row.rstrip('\n').split('\t')
            check(code not in seen, code)
            seen.add(code)
            if need != 'yes' and not last:
                continue
            op = tag.S.parse(name)
            check(key(tag.to_check(op)) == code and tag.C.show(op) == name, code)
            m = tag.ddp(op)
            hits = tag.flow_check(m)[0]
            check(hits, code)
            current, cert = extra[code] if audit == 'UNKNOWN' else (audit, '-')
            if need == 'yes':
                check(tag.N.certificate(op) is not None and current == 'INF', code)
            elif current == 'ONE':
                check(loss(op) > 0, code)
                later['excluded by loss', '-'] += 1
                continue
            elif current == 'UNKNOWN':
                check(hand[code] in (18, 24, 42), code)
                reason = 'hand'
            elif audit == 'UNKNOWN':
                check(cert == 'CERT', code)
                reason = 'template'
            else:
                check(reason == 'safe' and tag.C.guard_safe(op[1], 0)
                      and tag.C.free_in(op[1], 0), code)
            proof = trees.certificate(m, hits)
            if proof is not None:
                family = {trees.make_tag(proof, j) for j in range(3)}
                check(len(family) == 3 and not trees.observed(m, family), code)
            result = 'tree' if proof is not None else '-'
            if need == 'yes':
                tally[audit, current, result] += 1
            else:
                later[reason, result] += 1
    check(len(seen) == 197 and sum(tally.values()) == 125, 'first-pass coverage')
    print('first pass / complementary pass / optional #172', sorted(tally.items()))
    if last:
        check(sum(later.values()) == 72, 'later coverage')
        print('remaining flow refusals, conditional on later proofs', sorted(later.items()))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('source', type=Path)
    ap.add_argument('flow', type=Path)
    ap.add_argument('--last', type=Path, help='normal-last.tsv, to include later proofs of need')
    args = ap.parse_args()
    overlap(args.out, args.source, args.flow, args.last)
