"""Direct checks of the open projections and full rounds in shift.md.

Use Python 3.12 without -O. In the rotation the constructor H is a
free letter. The full-round test uses all terms through six nodes.
"""

from functools import lru_cache

from heights import I, OMEGA, app, bind, develop, fill
from walk_words import contract, kind


@lru_cache(None)
def terms(n, d):
    if n == 1:
        return ("z", *range(d))
    bodies = tuple((b,) for b in terms(n - 1, d + 1))
    applications = tuple(
        (a, b) for j in range(1, n - 1) for a in terms(j, d)
        for b in terms(n - 1 - j, d))
    return bodies + applications


def check_developments():
    # (λu.I) I supplies a binder after reduction. It is not a
    # syntactic abstraction, so substitution still commutes once.
    delayed = (bind("u", I), I)
    assert develop(delayed) == I
    total = 0
    for v in [delayed, (I, OMEGA), OMEGA, "w", (("w", I), "v")]:
        for n in range(1, 7):
            for term in terms(n, 0):
                assert develop(fill(term, "z", v)) == fill(develop(term), "z", develop(v))
                total += 1
    # Negative control at an actual abstraction.
    test = ("z", "z")
    assert develop(fill(test, "z", I)) != fill(develop(test), "z", develop(I))
    return total


def reduce_head(t, limit=500):
    """Only deterministic weak head steps. Never reduce in an input."""
    for counter in range(limit):
        u, path = t, ""
        while kind(u) == "a" and kind(u[0]) != "l":
            path += "0"
            u = u[0]
        if kind(u) != "a":
            return t, counter
        t = contract(t, path)
    raise AssertionError("head cutoff")


def project(t):
    """Continue through the exposed H letters, stopping at an open projection."""
    v, cost = reduce_head(t)
    if kind(v) == "a" and v[0] == "H":
        sub, more = project(v[1])
        return ("H", sub), cost + more
    return v, cost


def tuple_of(items):
    return bind("s", app("s", *items))


def children(term):
    """Read an exposed tuple in source order without any selectors."""
    assert kind(term) == "l"
    node, reversed_children = term[0], []
    while kind(node) == "a":
        reversed_children.append(node[1])
        node = node[0]
    assert node == 0
    return reversed_children[::-1]


def rotation(m):
    pi = [bind(" ".join("t" + str(i) for i in range(m)), "t" + str(j))
          for j in range(m)]
    start = [("x", selector) for selector in pi]
    op = bind("x", tuple_of(start[1:] + [("H", start[0])]))
    t, direct = "z", [("z", p) for p in pi]
    tests = 0
    for n in range(2 * m + 2):
        for j, p in enumerate(pi):
            q, i = divmod(n + j, m)
            predicted = ("z", pi[i])
            for _ in range(q):
                predicted = ("H", predicted)
            assert direct[j] == predicted
            assert project((t, p))[0] == predicted
            tests += 1
        if n > 0:
            exposed = reduce_head(t)[0]
            assert [project(c)[0] for c in children(exposed)] == direct
        if n < m:
            # Check that the selected input is literally untouched.
            expected_cost = n * (m + 2) + m + 1
            for payload in ["q", (I, "q"), OMEGA, bind("r", "r")]:
                x = tuple_of([payload] * m)
                u = (fill(t, "z", x), pi[0])
                # The last selection after n outer steps is projection n+1.
                seen = 0
                target = (x, pi[n])
                for _ in range(n):
                    for step_no in range(m + 2):
                        path = "0" if step_no == 0 else (
                            "" if step_no == 1 else "0" * (m + 1 - step_no))
                        u = contract(u, path)
                        seen += 1
                assert u == target
                u = contract(u, "")
                seen += 1
                for k in reversed(range(m)):
                    u = contract(u, "0" * k)
                    seen += 1
                assert u == payload
                assert seen == expected_cost
        direct = direct[1:] + [("H", direct[0])]
        t = (op, t)
    return tests


if __name__ == "__main__":
    print("open contexts", check_developments())
    print("rotation projections", sum(rotation(m) for m in range(1, 7)))
