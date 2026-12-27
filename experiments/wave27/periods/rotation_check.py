"""Finite-dynamics control for the periodic-rotation route.

This is a falsification control for a purely orbit-theoretic argument. It does
not model lambda-beta conversion. For a finite endomap f, rot_d applies f to
the previous coordinate. Its fixed tuples should be in bijection with Fix(f^d).
"""

from itertools import product


def iterate(f, x, n):
    for _ in range(n):
        x = f[x]
    return x


def fixed(f):
    return tuple(i for i, y in enumerate(f) if y == i)


def period(f, x, limit):
    y = x
    for d in range(1, limit + 1):
        y = f[y]
        if y == x:
            return d
    return None


def rot(f, tup):
    d = len(tup)
    return tuple(f[tup[(i - 1) % d]] for i in range(d))


def fixed_rot(f, d):
    return tuple(t for t in product(range(len(f)), repeat=d) if rot(f, t) == t)


def fixed_power(f, d):
    return tuple(x for x in range(len(f)) if iterate(f, x, d) == x)


def disjoint_cycles(f):
    seen = set()
    out = []
    for x in range(len(f)):
        if x in seen:
            continue
        row = []
        y = x
        while y not in seen:
            row.append(y)
            seen.add(y)
            y = f[y]
        # A finite endomap can have a tail. Keep only the eventual cycle.
        if y in row:
            out.append(tuple(row[row.index(y) :]))
    # Independently enumerate periodic points by powers. Count once per map pair.
    flat = [x for cycle in out for x in cycle]
    assert len(flat) == len(set(flat))
    assert set(flat) == {x for x in range(len(f)) if period(f, x, len(f))}

    return tuple(out)


def commuting_phase_checks(max_n=4):
    checked = 0
    for n in range(1, max_n + 1):
        for f in product(range(n), repeat=n):
            for g in product(range(n), repeat=n):
                if any(f[g[x]] != g[f[x]] for x in range(n)):
                    continue
                for cycle in disjoint_cycles(f):
                    cells = set(cycle)
                    if not all(g[x] in cells for x in cycle):
                        continue
                    phases = [
                        k
                        for k in range(len(cycle))
                        if all(g[x] == iterate(f, x, k) for x in cycle)
                    ]
                    assert len(phases) == 1
                    checked += 1
    return checked


def check_formula(f, max_d):
    for d in range(1, max_d + 1):
        rows = fixed_rot(f, d)
        expected = fixed_power(f, d)
        assert tuple(t[0] for t in rows) == expected
        assert all(t == tuple(iterate(f, t[0], i) for i in range(d)) for t in rows)


def first_example():
    for n in range(1, 6):
        for f in product(range(n), repeat=n):
            if len(fixed(f)) != 1:
                continue
            if not any(period(f, x, n) == 2 for x in range(n)):
                continue
            check_formula(f, 5)
            return f
    raise AssertionError("no finite control found")


def exhaustive_control(max_n=4, max_d=5):
    checked = 0
    for n in range(1, max_n + 1):
        for f in product(range(n), repeat=n):
            check_formula(f, max_d)
            checked += 1
    return checked


def main():
    f = first_example()
    checked = exhaustive_control()
    phase_checked = commuting_phase_checks()
    print("control map f =", f)
    print("Fix(f) =", fixed(f))
    print("least periods =", tuple(period(f, x, len(f) + 1) for x in range(len(f))))
    for d in (1, 2, 3, 4):
        rows = fixed_rot(f, d)
        print("d =", d, "Fix(f^d) =", fixed_power(f, d), "Fix(rot_d) =", rows)
    print("PASS formula for", checked, "finite maps of sizes <= 4 and d <= 5")
    print("PASS commuting phase lemma on", phase_checked,
          "invariant cycles of commuting map pairs of sizes <= 4")


if __name__ == "__main__":
    main()
