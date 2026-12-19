"""Independent size-13 coverage by prefix slots. Pass need.py's --sizes 13-13 TSV."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'small-census'))
import redexes13 as audit
import tagneed as tags
import template


@cache
def count(left, slots, normal):
    # Slots are filled in preorder. Each stores depth and whether it is a function.
    if not slots or left < len(slots):
        return int(not slots and not left)
    depth, function = slots[-1]
    rest = slots[:-1]
    n = depth * count(left - 1, rest, normal)
    if not normal or not function:
        n += count(left - 1, rest + ((depth + 1, False),), normal)
    return n + count(left - 1, rest + ((depth, False), (depth, True)), normal)


def inspect(t, depth=0):
    if isinstance(t, int):
        assert 0 <= t < depth
        return 1, True
    if len(t) == 1:
        n, ok = inspect(t[0], depth + 1)
        return n + 1, ok
    f, a = t
    n, x = inspect(f, depth)
    m, y = inspect(a, depth)
    return n + m + 1, x and y and (isinstance(f, int) or len(f) == 2)


def run(path):
    start = ((0, False),)
    total, normal = [count(13, start, flag) for flag in (False, True)]
    print('all, normal, non-normal', total, normal, total - normal)
    raw = audit.L.raw(13, 0)
    assert len(raw) == len(set(raw)) == total
    nf = set()
    for t in raw:
        n, ok = inspect(t)
        assert n == 13 and ok == audit.E.normal(t)
        if ok:
            nf.add(t)
    assert len(nf) == normal
    assert nf == {audit.L.as_indices(t) for t in audit.L.normal(13, 0)}
    assert nf == {tags.to_check(t) for t in tags.C.normals(13, 0)}
    routes = {}
    with open(path, encoding='utf-8') as data:
        for row in data:
            size, status, _, term = row.rstrip('\n').split('\t')
            assert size == '13' and term not in routes
            routes[term] = status
    assert len(routes) == normal
    assert set(routes) == {tags.C.show(t) for t in tags.C.normals(13, 0)}
    tail = (ROOT / 'small-census/unsettled-13.txt').read_text().splitlines()
    assert len(tail) == len(set(tail)) == 126
    # Use a different order of existing certificates. Only expensive cases
    # reach the template or the original census. A dash is never a verdict.
    source = {audit.L.as_indices(t): t for t in audit.L.normal(13, 0)}
    cfg = SimpleNamespace(fuel=400, hfuel=400, cap=400, depth=3, iters=6,
                          shape_steps=12, shape_states=60, shape_fuel=2000,
                          shape_cap=600, proposed=True)
    candidates = [t for n in range(1, 9) for t in tags.C.normals(n, 0)]
    settings = template.config([])
    counts = Counter()
    manual = []
    for f in tags.C.normals(13, 0):
        name = tags.C.show(f)
        reason = audit.E.tag(source[tags.to_check(f)])
        if reason != '?':
            counts[reason] += 1
        elif routes[name] != '-':
            assert routes[name] in {'BT', 'C002', 'CYCLE', 'INJ', 'NEED', 'WIT', 'ZERO'}
            counts['later tests'] += 1
        elif template.run(f, settings)[0] == 'CERT':
            counts['template'] += 1
        else:
            status, certs, _, _ = tags.C.certify(f, candidates, cfg)
            if status == 'UNSETTLED':
                manual.append(tail.index(name) + 1)
            else:
                assert status in ('ONE', 'INF')
                counts[status, certs[0][1].split(':')[0]] += 1
    print('normal routes', counts, 'manual', sorted(manual))
    assert sorted(manual) == [20, 27, 50, 87]
    assert sum(counts.values()) + len(manual) == normal
    print('listed 126', Counter(routes[t] for t in tail))
    assert [i for i, t in enumerate(tail, 1) if routes[t] == '-'] == [20, 27, 50, 87, 90, 111]
    for i in (90, 111):
        f = tags.to_check(tags.S.parse(tail[i-1]))
        join = audit.L.meet((f, (f, 0)), (f, (f, (0,))))
        assert join is not None
        print('second-power erasure', i, join)
    for i, term in enumerate(tail, 1):
        if routes[term] == '-':
            print(i, term)


if __name__ == '__main__':
    run(sys.argv[1])
