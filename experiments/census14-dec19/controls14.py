"""Small independent controls, differential tests and injected failures."""
from collections import Counter
import hashlib
from pathlib import Path
import tempfile

from check14 import rank
from direct14 import R, direct
from normal14 import (N, PARTS, L, agree, check, decode, develop, finish, indices,
                      key, rows, seal, tag)
import paths14


def reject(fn, why):
    try:
        fn()
    except ValueError:
        return
    raise ValueError(f'accepted {why}')


def corruptions():
    reject(lambda: agree('both', ['INF', 'ONE']), 'conflict')
    reject(lambda: decode('L1'), 'open term')
    reject(lambda: decode('L00'), 'trailing input')
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        p = d / 'tag-00.tsv'
        for text in ('0\tx\n', '0\tx\n0\ty\n', '1\tx\n'):
            p.with_suffix('.partial').write_text(text)
            finish(p)
            reject(lambda: list(rows(d, 'tag', 0)), 'incomplete/duplicate/wrong shard')
        p.write_text('bad\n')
        reject(lambda: seal(p), 'changed digest')
    check(sorted(k for part in range(PARTS) for k in indices(part))
          == list(range(len(tag.C.normals(N, 0)))), 'partition')
    op = tag.S.parse('λx.x')
    cert = paths14.search(tag.N, op)
    check(cert and paths14.replay(tag.N, op, cert), 'identity proof')
    edited = dict(cert)
    edited[next(iter(edited))] = ((('v', 7), 'N'),)
    check(not paths14.replay(tag.N, op, edited), 'bad leaf')
    check(not paths14.replay(tag.N, op, {}), 'missing root')
    try:
        develop.dev(R.parse('(λx.x x) (λx.x x)'), cap=5)
    except develop.Limit:
        return
    raise ValueError('intermediate cap ignored')


def tests():
    corruptions()
    print('negative controls PASS', flush=True)
    for name, expected in tag.KNOWN:
        check(paths14.describe(tag, tag.S.parse(name))[0] == expected, name)
    for name in tag.N.CONTROLS + tag.OMEGA_CONTROLS:
        check(paths14.describe(tag, tag.S.parse(name))[0] == '-', name)
    for name, expected in [('λx.x', 'INF'), ('λx y.y', 'ONE'),
                           ('(λx.x x) (λx.x x)', 'INF'),
                           ('λx.(λy.y y) (λy.y y)', 'ONE'),
                           ('λx y.(λz.z z) (y (x (λz.y)))', 'ONE'),
                           ('(λx.x x) (λx y z.x x y)', 'UNKNOWN')]:
        got = direct(R.parse(name))
        check(got[0] == expected, f'{name} {got}')
    print('TAG-N and direct controls PASS', flush=True)
    nraw = 0
    for n in range(1, 11):
        for i, t in enumerate(R.L.raw(n, 0)):
            check(rank(t) == (n, i) and decode(key(t)) == t, 'rank')
            u, count = develop.dev(t)
            check(u == L.dev(t) and count == L.node(u), 'development')
            nraw += 1
    print('first developments through 10', nraw, flush=True)
    small = Counter()
    for n in range(1, 12):
        for op in tag.C.normals(n, 0):
            st = tag.describe(op)
            check(st == paths14.describe(tag, op), tag.C.show(op))
            small[st[0]] += 1
    print('TAG-N through 11', sorted(small.items()), flush=True)
    ops = tag.C.normals(N, 0)
    pilot = Counter()
    digest = hashlib.sha256()
    for k in range(0, len(ops), 1024):
        op = ops[k]
        st, why = tag.describe(op)
        check((st, why) == paths14.describe(tag, op), k)
        pilot[st] += 1
        digest.update(f'{k}\t{st}\t{why}\t{tag.C.show(op)}\n'.encode())
    print('pilot', sorted(pilot.items()), digest.hexdigest(), flush=True)
    print('PASS')


if __name__ == '__main__':
    tests()
