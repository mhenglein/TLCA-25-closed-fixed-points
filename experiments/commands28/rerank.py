"""Check the direct tail bound on every reachable stage shape.
Run in the same folder as ranks.py. Tree sharing is by exact constructor tuple.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ranks as r


def stages(m, found):
    if m in found:
        return
    found.add(m)
    head, args = r.parts(m)
    assert r.pool[head] == ("F", 0) and len(args) == 4
    t = args[3]
    while True:
        h, a = r.parts(t)
        if r.pool[h] == ("G", 0):
            assert len(a) == 2
            break
        assert r.pool[h] == ("F", 0) and len(a) == 5
        stages(r.app(h, *a[:4]), found)
        t = a[4]


def main():
    rows = 0
    for p in range(4):
        m = r.normal(r.initial(p))
        found = set()
        stages(m, found)
        tops = []
        for n in sorted(found):
            w = r.width(n)
            tops.append(w)
            for extra in range(3):
                # Simulate full residual completion at every stage in the exterior.
                x = r.normal(r.refill(n, extra))
                assert r.width(x) == w+2*extra
                assert r.stats(r.inspect(x))[1] == r.stats(r.inspect(n))[1]
                rows += 1
        print("rank", p, "distinct concrete stage shapes", len(found),
              "min and max top tail", min(tops), max(tops))
    print("PASS", rows, "additional rank checks")


if __name__ == "__main__":
    main()
