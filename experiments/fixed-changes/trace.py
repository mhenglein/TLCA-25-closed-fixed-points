"""Mixed calls, finite forest folds and the four rows for #149."""
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, need, redex, I, K, omega = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "I", "K", "omega"))
totals = Counter()

# A literal code for the identity. This checks the calls, not feedback.
J = lam(2, app(1, 0))
S = lam(3, app(2, 0, app(1, 0)))
Q = lam(4, 0)
read = lam(2, app(0, J, S, K, I, 1))
unpack = lam(2, app(0, lam(2, app(1, J, S, K, I, 3))))


def call(left, right, outer, packed):
    def suffix(tags):
        if packed:
            return unpack, (app(0, Q, tags[0]),)
        return (*tags, read, Q)

    def half(tags):
        n = 2 if packed else len(tags) + 2
        return lam(n, app(0, app(n - 1, n - 1, *suffix(tags))))

    return app(half(left), half(right), *suffix(outer))


def to(t, target):
    for _ in range(24):
        if t == target:
            return t
        u, path = t, ()
        while isinstance(u, tuple) and len(u) == 2 and not redex(u):
            u, path = u[0], path + (0,)
        need(redex(u), "unexpected head stop")
        t = one(t, path)
        totals["beta contractions"] += 1
    raise AssertionError("head limit")


def calls():
    escape = call((omega,), (omega,), (omega,), True)
    printed = call((I,), (I,), (I,), False)
    for packed, n in [(True, 1)] + [(False, i) for i in range(5)]:
        for tags in [(I, K, omega), (omega, I, K),
                     (escape, printed, omega), (printed, escape, printed)]:
            a, b, c = [tuple(tags[(j + i) % 3] for j in range(n))
                       for i in range(3)]
            start = call(a, b, c, packed)
            mid = call(b, b, a, packed)
            end = call(b, b, b, packed)
            t = to(start, app(I, mid))
            t = to(t, mid)
            to(t, app(I, end))
            totals["mixed calls"] += 1


# Nodes are (root colour, child tuple). U is the sole default.
@cache
def tails(size):
    if size == 0:
        return ((),)
    return tuple((child,) + tail for k in range(1, size + 1)
                 for child in trees(k) for tail in tails(size - k))


@cache
def trees(size):
    return tuple(product("UAB", tails(size - 1)))


def word(tree):
    p, children = tree
    return ("" if p == "U" else p) + "".join(map(word, children))


@cache
def fold(tree):
    p, children = tree
    rest = [fold(child) for child in children]
    if None in rest:
        return None
    while rest and rest[-1] == "U":
        rest.pop()
    while rest and p == "U":
        p = rest.pop(0)
    return None if rest else p


def forests():
    for n in range(1, 7):
        for t in trees(n):
            w = word(t)
            need(fold(t) == ((w or "U") if len(w) <= 1 else None),
                 "fold disagrees with direct word")
            p, children = t
            front = "U", ((p, ()),) + children
            back = p, children + (("U", ()),)
            for child in (front, back):
                need(word(child) == w and fold(child) == fold(t), "expansion")
                totals["elementary expansions"] += 1
            totals["three-colour trees"] += 1


def rows():
    # Normalize only by sufficient equations. A singleton gives F(v),
    # which simplifies further if v is one of the three fixed inputs.
    def phi(*values):
        values = tuple(v for v in values if v != "U")
        if not values:
            return "U"
        if len(values) == 1 and isinstance(values[0], str):
            return values[0]
        return values

    def flatten(v):
        if isinstance(v, str):
            return "" if v == "U" else v
        return "".join(map(flatten, v))

    c = phi(phi("A", "A"))
    table = []
    for row in ["UUU", "ABU", "AUB", "UAB"]:
        x, y, z = row
        p = phi(phi(x, x), phi(y, y))
        q = phi(phi(phi("A", z), "A"))
        need(p == c or q == c, "overlap")
        answer = q if p == c else p
        table.append((row, flatten(answer)))
    need([v for r, v in table] == ["", "AABB", "ABA", "ABA"], "union rows")
    # Each variable occurs in exactly two rows. Total length 10 forces 5.
    for w in product(range(3), repeat=5):
        outputs = ["".join(row[i] for i in w if row[i] != "U") for row, v in table]
        need(outputs != [v for r, v in table], "unexpected substitution word")
        totals["candidate words excluded"] += 1
    return table


calls()
forests()
print(json.dumps({"checks": totals, "rows": rows()}, sort_keys=True, indent=2))
