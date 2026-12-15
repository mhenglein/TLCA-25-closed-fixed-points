"""Pure beta controls for the two commuting stream equations."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, check, one, redex, walk = (
    base[k] for k in ("app", "lam", "I", "K", "omega", "need", "one", "redex", "walk"))
lift = base["old"]["lift"]
right = lam(2, 0)
zero = right
suc = lam(3, app(1, app(2, 1, 0)))


def pair(a, b):
    return (app(0, lift(a, 1), lift(b, 1)),)


def double(a, v):
    return pair(pair(v, a), I)


def test(j):
    return app(j, K, I, I)


p = (pair(app(suc, app(0, K)), app(0, right)),)
q = (pair(app(suc, app(0, K)), double(test(0), app(0, right))),)
driver = (pair(app(0, 0), I),)
c1 = app(driver, driver)


def repeat(a):
    d = (double(lift(a, 1), app(0, 0)),)
    return app(d, d)


c2 = repeat(I)


def normal(t, frozen=()):
    # Leftmost reduction with explicitly designated subterms kept intact.
    def step(u, path=()):
        if isinstance(u, int) or u in frozen:
            return None
        if redex(u):
            return path
        for i, v in enumerate(u):
            found = step(v, path + (i,))
            if found is not None:
                return found
        return None

    for _ in range(512):
        path = step(t)
        if path is None:
            return t
        t = one(t, path)
    raise RuntimeError("UNKNOWN at step bound")


def shift(r):
    return lam(2, app(1, app(r, 0)))


def F(r, e):
    return lam(2, pair(app(0, e), app(1, app(shift(r), 0))))


def guard(t):
    return lam(2, app(test(0), (app(2, 1),), lift(t, 2)))


def stream_checks():
    # Open query, open stream, open tag.
    check(normal(app(p, app(q, 0))) == normal(app(q, app(p, 0))), "movement")
    for r in (p, q):
        v = guard(1)
        check(normal(app(shift(r), app(v, 0))) ==
              normal(app(v, app(shift(r), 0))), "moving the guard")
    # A genuinely open curve for the double-step start. Unfold only once.
    h = app(0, I, I)
    d = pair(0, repeat(h))
    # Normalize while preserving any self-application representing repeat.
    # Inside the pair the index variable has been lifted once.
    target = pair(app(suc, 0), repeat(h))
    keep = tuple(lift(repeat(h), n) for n in range(9))
    check(normal(app(p, d), keep) == normal(target, keep), "curve P")
    expanded = pair(app(suc, 0), one(repeat(h), ()))
    check(normal(app(q, d), keep) == normal(expanded, keep), "curve Q")

    calls = 0
    for c, period in ((c1, 1), (c2, 2)):
        def fold(t):
            # Reduce beta and compare at the same two-digit prefix of c.
            return normal(t, (c,))

        e = pair(zero, c)
        a, b = F(p, e), F(q, e)
        # First expose precisely the two stream entries at the start.
        expanded = one(c, ())
        if period == 1:
            expanded = one(expanded, (0, 0, 1))
        check(expanded == double(I, c), "unfold tail")

        def compare(t, u):
            # Use equality at the pair e_1 by one more *actual* reduction
            # of the unexpanded tail for each occurrence of e_1.
            left, right_term = fold(t), fold(u)
            if left == right_term:
                return
            nxt = pair(fold(app(suc, zero)), c)
            for i, side in enumerate((left, right_term)):
                for path, sub in walk(side):
                    if sub != nxt:
                        continue
                    updated = one(side, path + (0, 1))
                    if period == 1:
                        updated = one(updated, path + (0, 1, 0, 0, 1))
                    if updated == (left if i else right_term):
                        return
            raise AssertionError("no common term in the displayed comparison")

        compare(app(a, app(b, 0)), app(b, app(a, 0)))
        n = zero
        for i in range(16):
            point = pair(n, c)
            for tag in (O, K, app(O, I), 1):
                check(normal(app(guard(tag), 0, point), (O, c)) ==
                      app(0, point), "guard fails at numeral")
                calls += 1
            n = normal(app(suc, n))
    return calls


def states():
    values = {}
    for word_length in range(5):
        for word in product((0, 1), repeat=word_length):
            term = 0
            for bit in word:
                term = normal(app((p, q)[bit], term))
            degrees = word.count(0), word.count(1)
            check(values.setdefault(degrees, term) == term, "dependent on order")
    check(len(set(values.values())) == len(values), "loss of an exponent")
    return len(values)


def arithmetic():
    count = hits = 0
    for a, b in product(range(4), repeat=2):
        if a + b == 0:
            continue
        def times(i, j):
            return {(i + k*a, j + k*b) for k in range(5)}

        for i, j, h, u in product(range(5), repeat=4):
            x, y = i-h, j-u
            match = x*b == y*a and (x % a == 0 if a else y % b == 0)
            common = times(i, j) & times(h, u)
            check(match == bool(common), "integer multiple test")
            count += 1
            hits += match
    return [count, hits]


def tests():
    return dict(guard_readings=stream_checks(), distinct_shifts=states(),
                lattice=arithmetic())


if __name__ == "__main__":
    evidence = (root / "results/commuting-equations/trace.json").read_text()
    check(json.dumps(tests(), indent=2, sort_keys=True) + "\n" == evidence, "trace")
    print("PASS commuting-equations")
