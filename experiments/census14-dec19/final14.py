"""Join the proposed hand verdicts and the positive erasure checks.

The arithmetic is conditional on the ordinary proofs in the note.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

from baseline14 import R, table
from normal14 import PARTS, check, decode, seal
from powers14 import normal_rows
from raw14 import TOTAL, records


def manifest(out, dest):
    names = ['normal', 'targets', 'power-targets']
    for family in ('tag', 'audit', 'raw', 'extra', 'direct', 'power-normal', 'power-direct'):
        names.extend(f'{family}-{i:02d}' for i in range(PARTS))
    with dest.open('w') as f:
        for name in sorted(names):
            p = out / (name + '.tsv')
            check(seal(p), p)
            print(p.with_suffix('.sha256').read_text().strip(), p.name, sep='  ', file=f)


def checked_power(code, verdict, line):
    c, v, result, method = line
    check((c, v) == (code, verdict), f'power row {c} {code}')
    k = int(result)
    if v == 'ONE':
        check((method == 'leftmost' and 1 <= k <= 5)
              or (method == 'development' and k == 1), f'no loss {c}')
    else:
        check(v == 'INF' and (k, method) in ((-1, 'retained'), (0, 'limit')), f'loss on INF {c}')
    return v, k, method


def rows(path):
    with path.open() as src:
        next(src)
        for line in src:
            yield line.rstrip('\n').split('\t')


def final(out, results):
    manifest(out, results / 'shards.sha256')
    base = json.loads((results / 'baseline.json').read_text())
    summary = defaultdict(Counter)
    pending = set()
    for i, (old, new) in enumerate(zip(rows(results / 'normal-baseline.tsv'),
                                      rows(results / 'normal-last.tsv'), strict=True), 1):
        idx, c, need, detail, sep = new
        check(old[:2] == [str(i), c] and idx == str(i) and c not in pending, new)
        check(sep == ({18: 'BT', 24: 'BT', 42: 'Lemma-O'}.get(i, 'flow')), new)
        check(need and detail, new)
        pending.add(c)
        summary['last normal proof'][need] += 1
        summary['last normal separation'][sep] += 1
    redex = {c for c, *_ in rows(results / 'redex.tsv')}
    check(len(pending) == 54 and len(redex) == 19, 'hand cases')

    normal, direct, targets = {}, {}, {}
    seq = list(normal_rows(out, pending))
    for part in range(PARTS):
        powers = table(out / f'power-normal-{part:02d}.tsv')
        for (c, v, _), line in zip(seq[part::PARTS], powers, strict=True):
            check(c not in normal, c)
            normal[c] = checked_power(c, v, line)
        powers = table(out / f'power-direct-{part:02d}.tsv')
        for (c, v, *_), line in zip(table(out / f'direct-{part:02d}.tsv'), powers, strict=True):
            check(c not in direct and c not in normal, c)
            if v == 'UNKNOWN':
                redex.remove(c)
                v = 'INF'
            direct[c] = checked_power(c, v, line)
    del seq
    check(not redex and pending <= normal.keys() and normal.keys().isdisjoint(direct), 'wrong hand cases')
    expected = Counter()
    for (c, n, v, _), line in zip(table(out / 'targets.tsv'), table(out / 'power-targets.tsv'), strict=True):
        check(c not in targets and int(n) > 0, c)
        targets[c] = checked_power(c, v, line)
        expected[c] = int(n)
        if c in normal:
            check(targets[c] == normal[c], f'target conflict {c}')
        summary['distinct targets'][v] += 1

    baseline = hashlib.sha256()
    digest = hashlib.sha256()
    evidence = hashlib.sha256()
    fifth = []
    for i, c, j, goal in records(out):
        if j == 0:
            kind = 'normal'
            v, k, method = normal.pop(c)
        elif j == -1:
            kind = 'direct'
            v, k, method = direct.pop(c)
        else:
            kind = 'transferred'
            v, k, method = targets[goal]
            expected[goal] -= 1
        old = v
        if c in pending:
            check(j == 0 and v == 'INF', c)
            pending.remove(c)
            old = 'UNKNOWN'
        key = f'{i}\t{c}\t{j}\t{goal}\t'
        baseline.update(f'{key}{old}\n'.encode())
        digest.update(f'{key}{v}\n'.encode())
        evidence.update(f'{key}{v}\t{k}\t{method}\n'.encode())
        if k == 5:
            fifth.append((i, c, R.show(decode(c))))
        for group in ([kind, 'all'] if j == 0 else [kind, 'redex', 'all']):
            summary[group][v] += 1
            if v == 'ONE':
                summary[group + ' first loss'][k] += 1
            summary[group + ' power method'][method] += 1
    check(not (normal or direct or pending or any(expected.values())), 'unused rows')
    check(baseline.hexdigest() == base['rows sha256'], 'baseline digest mismatch')
    check(sum(summary['all'].values()) == TOTAL, 'total')
    with (results / 'fifth-power.tsv').open('w') as f:
        print('ordinal', 'prefix', 'operator', sep='\t', file=f)
        for row in fifth:
            print(*row, sep='\t', file=f)
    summary['rows sha256'] = digest.hexdigest()
    summary['power rows sha256'] = evidence.hexdigest()
    summary['scope'] = 'Draft conditional on the counting lemmas and ordinary proofs. No formal replay.'
    (results / 'final.json').write_text(json.dumps(summary, sort_keys=True, indent=2) + '\n')
    for label in ('normal', 'redex', 'all', 'all first loss', 'rows sha256'):
        print(label, summary[label])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('results', type=Path)
    args = ap.parse_args()
    final(args.out, args.results)
