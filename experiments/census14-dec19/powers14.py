"""Check positive erasure certificates and try to falsify every INF classification."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import time

from normal14 import (PARTS, L, census, check, decode, finish, seal, tag)
from baseline14 import table

C = tag.C


def loss(op, *, steps=400, cap=4000):
    """First loss at k <= 5. At every earlier power require a normal form.

    On a miss the diagnostic is either a limit/cycle or five normal forms.
    Neither kind of miss implies infinitude.
    """
    t = ('v', 0)
    for i in range(1, 6):
        t = ('a', op, t)
        seen = set()
        for _ in range(steps):
            if not C.free_in(t, 0):
                return i
            if t in seen:
                return 0
            seen.add(t)
            u = C.step_normal(t)
            if u is None:
                break
            if C.size(u) > cap:
                return 0
            t = u
        else:
            return 0
    return -1


def erased(f):
    """A second strategy for divergent operators, only on the first power."""
    t = f, 0
    for i in range(1, 4):
        # Only run on direct rows with a small, already found join.
        t = L.dev(t)
        if not C.free_in(census(t), 0):
            return i
    return None


def audit_route(op, why):
    b = op[1]
    if why == 'head':
        head = C.head_normalize(op, 100, 2000)
        if head is None or head == C.LOOP:
            return False
        d, h, _ = C.spine(head)
        return h == ('v', d-1)
    if why == 'safe':
        return C.free_in(b, 0) and C.guard_safe(b, 0)
    if why == 'arguments':
        return C.active_test(op)
    if why == 'constant':
        return not C.free_in(b, 0)
    return True


def confirm(rows, out, name):
    p = out / f'power-{name}.tsv'
    if seal(p):
        return
    tallies = Counter()
    with p.with_suffix('.partial').open('w') as dst:
        for c, v, why in rows:
            f = decode(c)
            op = census(f)
            check(audit_route(op, why), f'audit disagreement {c} {why}')
            if v == 'ONE':
                result = loss(op)
                if result <= 0:
                    check(why == 'erase1' and erased(f), f'unchecked ONE {c}')
                    method = 'development'
                    result = 1
                else:
                    method = 'leftmost'
            else:
                check(v == 'INF', c)
                result = loss(op, steps=24, cap=120)
                check(result <= 0, f'INF erased at power {result} on {c}')
                method = 'retained' if result == -1 else 'limit'
            tallies[method] += 1
            print(c, v, result, method, sep='\t', file=dst)
    finish(p)
    print(name, sorted(tallies.items()), flush=True)


def normal_rows(out, final):
    extra = {c: v for i in range(PARTS) for c, v, *_ in table(out / f'extra-{i:02d}.tsv')}
    for c, v, reason, _ in table(out / 'normal.tsv'):
        if v == 'UNKNOWN':
            v = extra.pop(c)
        if v == 'UNKNOWN':
            check(c in final, c)
            v = 'INF'
        yield c, v, reason
    check(not extra, 'unused extra records')


def run(out, results):
    start = time.monotonic()
    with (results / 'normal-last.tsv').open() as src:
        next(src)
        final = {row.split('\t')[1] for row in src}
    with (results / 'redex.tsv').open() as src:
        next(src)
        redex = {row.split('\t')[0] for row in src}
    check(len(final) == 54 and len(redex) == 19, 'incomplete hand cases')
    confirm(((c, v, r) for c, n, v, r in table(out / 'targets.tsv')), out, 'targets')
    for i in range(PARTS):
        items = []
        for c, v, reason, _ in table(out / f'direct-{i:02d}.tsv'):
            if v == 'UNKNOWN':
                check(c in redex, c)
                v = 'INF'
            items.append((c, v, reason))
        confirm(items, out, f'direct-{i:02d}')
    ordered = list(normal_rows(out, final))
    for i in range(PARTS):
        confirm(ordered[i::PARTS], out, f'normal-{i:02d}')
    print('PASS', round(time.monotonic() - start, 2))


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('out', type=Path)
    ap.add_argument('results', type=Path)
    args = ap.parse_args()
    run(args.out, args.results)
