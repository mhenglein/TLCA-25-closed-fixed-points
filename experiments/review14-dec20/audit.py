"""Independent checks of the size-14 draft. No census imports. Run with assertions."""
import hashlib
import json
import sys
from collections import Counter
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / 'results/census14-dec19'
DIGITS = '0123456789abcd'


@cache
def count(n, depth, normal=False, operator=False):
    if n == 1:
        return depth
    bind = 0 if normal and operator else count(n-1, depth+1, normal)
    return bind + sum(count(i, depth, normal, True)*count(n-1-i, depth, normal)
                      for i in range(1, n-1))


def parse(code):
    # Reverse prefix evaluation. Track how many binders the fragment needs.
    stack = []
    for ch in reversed(code):
        if ch == 'A':
            f, d = stack.pop()
            a, e = stack.pop()
            stack.append(((f, a), max(d, e)))
        elif ch == 'L':
            body, d = stack.pop()
            stack.append(((body,), max(0, d-1)))
        else:
            i = DIGITS.index(ch)
            stack.append((i, i+1))
    (term, need), = stack
    assert need == 0
    return term


# A closure is (term, environment). A negative index denotes a freshly opened
# neutral, indexed by level. Eliminate a binder by extending the environment.
def readback(t, env=(), depth=0):
    args = []
    while True:
        if isinstance(t, int):
            if t < 0:
                assert 0 <= depth+t < len(DIGITS)
                head = DIGITS[depth+t]
                break
            t, env = env[t]
        elif len(t) == 2:
            args.append((t[1], env))
            t = t[0]
        elif args:
            env = (args.pop(),) + env
            t = t[0]
        else:
            return 'L' + readback(t[0], ((-depth-1, ()),) + env, depth+1)
    return 'A'*len(args) + head + ''.join(readback(a, e, depth) for a, e in reversed(args))


def verify_manifest(work, name):
    lines = (RESULTS / name).read_text().splitlines()
    for row in lines:
        digest, path = row.split()
        assert hashlib.sha256((work/path).read_bytes()).hexdigest() == digest, path
    print('matched', name, len(lines), flush=True)


def rows(path):
    with path.open() as stream:
        for line in stream:
            yield line.rstrip('\n').split('\t')


def powers(work, group):
    out = {}
    for path in sorted(work.glob('power-' + group + '*.tsv')):
        for code, verdict, power, method in rows(path):
            assert code not in out and verdict in ('ONE', 'INF')
            out[code] = verdict, int(power), method
    return out


def check_routes(work, table, group):
    is_normal = group == 'normal'
    report = 'normal-last.tsv' if is_normal else 'redex.tsv'
    final = rows(RESULTS/report)
    next(final)
    pending = [r[int(is_normal)] for r in final]
    last = set(pending)
    assert len(last) == len(pending) == (54 if is_normal else 19)
    extra = {}
    if is_normal:
        for path in work.glob('extra-*.tsv'):
            for code, v, *_ in rows(path):
                assert code not in extra
                extra[code] = v
    seen = set()
    for path in work.glob('normal.tsv' if is_normal else 'direct-*.tsv'):
        for code, v, *_ in rows(path):
            assert code not in seen
            seen.add(code)
            if is_normal and v == 'UNKNOWN':
                v = extra.pop(code)
            if v == 'UNKNOWN':
                last.remove(code)
                v = 'INF'  # conditional on the corresponding paper argument
            assert table[code][0] == v
    assert not extra and not last and seen == table.keys()
    print('matched routes', group, len(seen), flush=True)


def coverage(work):
    verify_manifest(ROOT, 'sources.sha256')
    verify_manifest(work, 'shards.sha256')
    final = json.loads((RESULTS/'final.json').read_text())
    normal = powers(work, 'normal-')
    direct = powers(work, 'direct-')
    targets = powers(work, 'targets')
    assert len(normal) == count(14, 0, True)
    check_routes(work, normal, 'normal')
    check_routes(work, direct, 'direct')
    wanted = Counter()
    for code, number, verdict, _ in rows(work/'targets.tsv'):
        assert code not in wanted and targets[code][0] == verdict
        assert normal.get(code, targets[code]) == targets[code]
        wanted[code] = int(number)
    assert wanted.keys() == targets.keys()
    seen, totals, uses = set(), Counter(), Counter()
    sha, evidence = hashlib.sha256(), hashlib.sha256()
    for path in sorted(work.glob('raw-*.tsv')):
        for ordinal, code, step, goal in rows(path):
            assert int(ordinal) == len(seen) and code not in seen and len(code) == 14
            seen.add(code)
            t = parse(code)
            if 'AL' not in code:
                assert step == '0' and goal == code
                v, k, method = normal[code]
            elif step == '-1':
                assert goal == '-'
                v, k, method = direct.pop(code)
            else:
                assert int(step) > 0 and 'AL' not in goal and readback(t) == goal, code
                uses[goal] += 1
                v, k, method = targets[goal]
            totals[v] += 1
            prefix = '\t'.join((ordinal,code,step,goal,v))
            sha.update((prefix+'\n').encode())
            evidence.update(f'{prefix}\t{k}\t{method}\n'.encode())
    assert len(seen) == count(14, 0) and not direct and wanted == uses
    assert totals == final['all'] and sha.hexdigest() == final['rows sha256']
    assert evidence.hexdigest() == final['power rows sha256']
    print('distinct', len(seen), 'transfers', uses.total(), totals, flush=True)


def lift(t, n, depth=0):
    if isinstance(t, int):
        return t + n if t >= depth else t
    return tuple(lift(a, n, depth+(len(t)==1)) for a in t)


def plug(t, arg, depth=0):
    if isinstance(t, int):
        if t == depth:
            return lift(arg, depth)
        return t-1 if t > depth else t
    return tuple(plug(a, arg, depth+(len(t)==1)) for a in t)


def has_marker(t):
    return t == -1 if isinstance(t, int) else any(map(has_marker, t))


def step(t, parallel):
    if isinstance(t, int):
        return None
    if len(t) == 1:
        a = step(t[0], parallel)
        return None if a is None else (a,)
    f, x = t
    if isinstance(f, tuple) and len(f) == 1:
        if not parallel:
            return plug(f[0], x)
        b, a = step(f[0], True), step(x, True)
        return plug(f[0] if b is None else b, x if a is None else a)
    b = step(f, parallel)
    if b is not None and not parallel:
        return b, x
    a = step(x, parallel)
    if b is None and a is None:
        return None
    return (f if b is None else b, x if a is None else a)


def erasure(code, k, method):
    op = parse(code)
    t = -1  # a symbol distinct from every de Bruijn index
    for i in range(1, k+1):
        t = (op, t)
        for _ in range(410):
            if not has_marker(t):
                assert i == k, (code, k, i)
                return
            new = step(t, method == 'development')
            if new is None:
                break
            t = new
        else:
            raise ValueError(code)
    raise ValueError(('retained', code, k))


def verify_ones(work):
    checked = set()
    for group in ['normal-', 'direct-', 'targets']:
        for code, (v, k, method) in powers(work, group).items():
            if v == 'ONE' and code not in checked:
                assert 1 <= k <= 5
                erasure(code, k, method)
                checked.add(code)
    print('erasure witnesses on distinct sources or targets', len(checked))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    coverage(Path(sys.argv[1]))
    verify_ones(Path(sys.argv[1]))
