"""Small direct falsifiers for S28. No beta decision procedure is assumed."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "route-c"))
from beta import parse, steps


def check(ok):
    if not ok:
        raise AssertionError("failed control")


def beta_witnesses():
    omega = "(λx.x x) (λx.x x)"
    t = parse("λx f.f (x (λv.f v))")
    x, y = parse(omega), parse(f"λz.({omega}) z")
    check(x != y and [u for _, u in steps(x)] == [x] and [u for _, u in steps(y)] == [y])
    goal = parse(f"λf.f (({omega}) (λv.f v))")
    for term, bound in [(x, 1), (y, 2)]:
        u = t, term
        paths = []
        for _ in range(bound):
            path, u = next((p, v) for p, v in steps(u) if v != u)
            paths.append(path)
        check(u == goal)
        print("T collision, path", paths)
    for f in ["λa.a", omega, "λx y.x", "(λk.k k) (λk.k k k)"]:
        d = parse(f"λx.({f}) (x x)")
        u = d, d
        v = parse(f), u
        check(u != v and ((), v) in list(steps(u)))
        check(((1,), (parse(f), v)) in list(steps(v)))
    print("PASS four fixed self-applications and their first unfoldings")


# Words are computed directly from the three anchor returns.
def words():
    for a, b in [(0, 1), (0, 0)]:
        edges = {(a, a), (a, b), (b, b)}
        counts = []
        for n in range(13):
            ok = {w for w in product(set([a, b]), repeat=n)
                  if all(e in edges for e in zip((a,) + w, w))}
            check(ok == {(a,) * i + (b,) * (n-i) for i in range(n+1)})
            counts.append(len(ok))
        print("chain", "separate" if a != b else "merged", counts)


# Finite signature with independent input atoms and one layer of calls.
# Include one certified third spelling for each of the two commands.
def congruence():
    a, b, x, y, z = inputs = tuple("ABXYZ")
    calls = tuple(product(inputs, repeat=2))
    universe = inputs + calls
    # Extra names represent proofs for A, B and X, including a duplicate X.
    requests = (a, b, x, x)
    separated = 0
    comparisons = 0
    for answers in product((a, b), repeat=len(requests)):
        cls = {node: i for i, node in enumerate(universe)}

        def merge(u, v):
            if cls[u] == cls[v]:
                return False
            old = cls[v]
            for w in universe:
                if cls[w] == old:
                    cls[w] = cls[u]
            return True

        for u, v in [(a, a), (a, b), (b, b), (a, x), (b, y)]:
            merge((u, v), v)  # certified fixed calls
        merge((b, y), b)
        for v, result in zip(requests, answers):
            merge((a, v), result)
        changed = True
        while changed:
            changed = False
            for (u, v), (s, t) in product(calls, repeat=2):
                if cls[u] == cls[s] and cls[v] == cls[t]:
                    changed |= merge((u, v), (s, t))
        conflict = answers[0] != a or answers[1] != b or answers[2] != answers[3]
        check(conflict == (cls[a] == cls[b]))
        separated += int(not conflict)
        for (u, v), (s, t) in product(calls, repeat=2):
            equal = cls[(u, v)] == cls[(s, t)]
            special = {cls[u], cls[s]} <= {cls[a], cls[b]} and cls[v] == cls[b]
            check(equal == (cls[v] == cls[t] and (cls[u] == cls[s] or special)))
            comparisons += 1
        for u, allowed in [(a, {cls[a], cls[b]}), (b, {cls[b]})]:
            check({cls[v] for v in inputs if cls[(u, v)] == cls[v]} == allowed)
    print("finite ground congruences", 16, "separated", separated, "comparisons", comparisons)
    check(separated == 2 and comparisons == 10000)


if __name__ == "__main__":
    beta_witnesses()
    words()
    congruence()
