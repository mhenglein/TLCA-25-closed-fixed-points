"""β replay for the tied program and exhaustive small reversal checks."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
p = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, omega, one, head, need = (
    p[k] for k in ("app", "lam", "I", "K", "omega", "one", "head", "need"))
lift = p["old"]["lift"]


def part(t):
    return app(lift(t, 3), 1) if t is not None else 1


def controller(s=None, t=None):
    return lam(3, app(part(s), app(2, 2, 1, app(part(t), 0))))


def run(d, f, x):
    return app(d, d, f, x)


def beta(c):
    stop = lam(2, I)
    params = [I, K, omega, app(omega, I), stop, 0]
    for s, t, f, x in product(params, repeat=4):
        d = controller(s, t)
        actual = head(run(d, f, x), 3)
        target = app(s, f, run(d, f, app(t, f, x)))
        need(actual == target, "unfold")
        c["unfoldings"] += 1
    d = controller(I, I)
    first = one(d, (0, 0, 0, 0))
    need(first == controller(None, I), "outer identity")
    reduced = one(first, (0, 0, 0, 1, 1, 0))
    need(reduced == controller(), "shared binder")
    for f, x in product(params, repeat=2):
        t = run(controller(stop, I), f, x)
        need(head(t, 5) == I, "reset")
        c["resets"] += 1


def maps(c):
    for n in range(1, 6):
        for r in product(range(n), repeat=n):
            c["tables"] += 1
            if len({r[i] for i in r}) == 1:
                c["constant_square"] += 1
                c["nonconstant_map"] += len(set(r)) > 1
                need(len({a for a in range(n) if r[a] == a}) == 1, "center")
                need(n > 2 or len(set(r)) == 1, "two classes")


def checks(c):
    # Negative numbers are the two anchors.
    a = (-2, -1)
    for p0 in (5, 7, 11, 13):
        cycle = range(p0)
        base = {(x, x) for x in a} | set(product(a, cycle)) | set(product(cycle, a))
        for m in range(4):
            for ds in combinations(cycle, m):
                relation = base | {(i, (i+d) % p0) for i, d in product(cycle, ds)}
                # Every reversal on a single cycle is a constant anchor or a reflection.
                # Compare all actions on the entire bipartite support.
                good = 0
                for perm in permutations(a):
                    acts = [dict(zip(a, perm)) | {
                        i: r if r < 0 else (r-i) % p0 for i in cycle}
                        for r in range(-2, p0)]
                    for l, r in product(acts, repeat=2):
                        preserves = all((l[i], r[j]) in relation for i, j in relation)
                        c["action_pairs"] += 1
                        good += preserves
                predicted = sum({(h-d) % p0 for d in ds} == set(ds) for h in cycle)
                need(good == predicted * 2 * p0, "offset symmetry")
                c["offset_sets"] += 1
                c["no_reversal"] += good == 0
                if m < 3:
                    need(good > 0, "small set")
                if ds == (0, 1, 3):
                    need((good == 0) == (p0 >= 7), "prime control")
        for shift, i in product(cycle, repeat=2):
            y = (-i-2*shift) % p0
            need((y+shift) % p0 == (-i-shift) % p0, "reflection on quotient")
            need((-y-2*shift) % p0 == i, "raw involution")
            c["phase_tests"] += 1


def check():
    c = Counter()
    beta(c)
    maps(c)
    checks(c)
    return dict(sorted(c.items()))


if __name__ == "__main__":
    result = check()
    f = root / "results/shared-operator/trace.json"
    need(result == json.loads(f.read_text()), "fixture")
    print(result)
