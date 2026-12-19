"""Join all baseline shards by term, rejecting incomplete or conflicting evidence."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

from normal14 import PARTS, agree, check, decode, seal
from raw14 import records
from direct14 import R


def table(p):
    check(seal(p), p)
    with p.open() as f:
        for line in f:
            yield line.rstrip('\n').split('\t')


def split(out, name, expected):
    for i in range(PARTS):
        src = table(out / f'{name}-{i:02d}.tsv')
        for code, row in zip(expected[i::PARTS], src, strict=True):
            check(code == row[0], f'wrong {name} shard or row {code}')
            yield row


def baseline(out, results):
    summary = defaultdict(Counter)
    norms = {}
    for c, v, why, st in table(out / 'normal.tsv'):
        check(c not in norms, c)
        norms[c] = v
        summary['audit'][why] += 1
        summary['tag'][st] += 1
        summary['normal first pass'][v] += 1
    todo = sorted(c for c, v in norms.items() if v == 'UNKNOWN')
    for c, v, a, why, temp, rep, st, erase in split(out, 'extra', todo):
        check(agree(c, [a if a in ('INF', 'ONE') else 'UNKNOWN',
                        'INF' if st != '-' or temp == 'CERT' else 'UNKNOWN',
                        'ONE' if erase != '-' else 'UNKNOWN']) == v, c)
        norms[c] = v
        for name, label in [('census', a), ('template', rep), ('need pipeline', st),
                            ('power', erase), ('extra', v)]:
            summary[name][label] += 1
    summary['normal'].update(norms.values())
    unknown = sorted(c for c, v in norms.items() if v == 'UNKNOWN')
    with (results / 'normal-baseline.tsv').open('w') as f:
        print('id', 'prefix', 'operator', sep='\t', file=f)
        for i, c in enumerate(unknown, 1):
            print(i, c, R.show(decode(c)), sep='\t', file=f)

    goals, expected = {}, Counter()
    for c, n, v, why in table(out / 'targets.tsv'):
        check(c not in goals and v in ('ONE', 'INF'), c)
        if len(c) == 14:
            check(norms[c] == v, c)
        expected[c] = int(n)
        goals[c] = v
        summary['transfer certificate'][why] += int(n)
    small = [code for _, code, j, _ in records(out) if j == -1]
    direct = {}
    for c, v, why, also in split(out, 'direct', small):
        check(c not in direct and (also == '-' or v == 'INF'), c)
        check((v == 'ONE') == why.startswith('erase'), c)
        direct[c] = v
        summary['direct certificate'][why] += 1
        summary['direct first pass'][v] += 1
    with (results / 'redex.tsv').open() as f:
        next(f)
        for line in f:
            c, why, params, name = line.rstrip().split('\t')
            check(direct[c] == 'UNKNOWN' and R.show(decode(c)) == name, c)
            check(why in ('prefix', 'wrapped', 'context'), c)
            direct[c] = 'INF'
            summary['direct follow-up'][why] += 1
    reached = Counter()
    digest = hashlib.sha256()
    for i, c, j, goal in records(out):
        if j == 0:
            v = norms.pop(c)
        elif j == -1:
            v = direct.pop(c)
            summary['direct'][v] += 1
        else:
            v = goals[goal]
            reached[goal] += 1
            summary['transferred'][v] += 1
        summary['all'][v] += 1
        if j != 0:
            summary['redex'][v] += 1
        digest.update(f'{i}\t{c}\t{j}\t{goal}\t{v}\n'.encode())
    check(not norms and not direct and reached == expected, 'unused terms or target count mismatch')
    summary['rows sha256'] = digest.hexdigest()
    summary['distinct targets'] = len(reached)
    (results / 'baseline.json').write_text(json.dumps(summary, sort_keys=True, indent=2) + '\n')
    for k in ('normal', 'transferred', 'direct', 'redex', 'all', 'rows sha256'):
        print(k, summary[k])


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('results', type=Path)
    args = ap.parse_args()
    baseline(args.out, args.results)
