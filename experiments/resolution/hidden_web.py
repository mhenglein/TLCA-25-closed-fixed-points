"""Finite witness for the single E test in notes/resolution/hidden-test.md.

No imports from the lambda evaluator or from the construction of the probes.
The finite membership check expands all the arrow rules, *without* using
the least-support argument in the proof. Only that proof handles fresh
arrows of the infinite completion. Run with Python 3.12 without arguments.
"""
from functools import cache
from itertools import combinations_with_replacement, product

colors = ("g", "0", "1")
atoms = frozenset(colors)
codes = {}
reverse = {}


def code(domain, value, name=None):
    key = frozenset(domain), value
    if key in reverse:
        assert name is None or reverse[key] == name
        return reverse[key]
    name = name or f"b{len(codes)}"
    assert name not in codes and name not in atoms
    codes[name] = key
    reverse[key] = name
    return name


states = {"g": frozenset({"g", *(code({i}, i, "r"+i) for i in colors)})}
for i in ("0", "1"):
    states[i] = frozenset({i, code(set(), i, "k"+i)})
binder = {i: code(states["g"], i, "a"+i) for i in colors}
triggers = {i: frozenset({i, binder[i]}) for i in colors}
rules = [(frozenset({s}), v) for i in colors
         for s in sorted(triggers[i]) for v in sorted(states[i])]
heads = [code(b, v) for b, v in rules]
old = atoms | codes.keys()
loops = set()
for i, h in enumerate(heads):
    p = "p" + str(i)
    loops.add(code({p}, h, p))
tokens = old | loops


def legal(xs):
    return all(compatible(x, y) for x, y in combinations_with_replacement(xs, 2))


@cache
def compatible(x, y):
    if x in atoms and y in atoms:
        return x == y
    if y in atoms:
        return compatible(y, x)
    if x in atoms:
        return all(y != binder[i] or i == x for i in colors)
    if x in loops and y in loops:
        return True
    a, r = codes[x]
    b, t = codes[y]
    return not legal(a | b) or compatible(r, t)


def feed(xs, ys):
    return frozenset(codes[x][1] for x in xs if x in codes and codes[x][0] <= ys)


def check_structure():
    assert len(reverse) == len(codes)
    for x, (a, r) in codes.items():
        assert a <= tokens and r in tokens and legal(a)
    for x, y in combinations_with_replacement(sorted(tokens), 2):
        c = compatible(x, y)
        assert c == compatible(y, x)
        assert x != y or c
        if x in codes and y in codes:
            a, r = codes[x]
            b, t = codes[y]
            assert c == (not legal(a | b) or compatible(r, t))
    assert legal(heads)
    for i, j in product(colors, repeat=2):
        assert legal(states[i] | states[j]) == (i == j)
        result = j if i == "g" else i
        assert feed(states[i], states[j]) == {result}
        assert all(compatible(x, y) == (i == j)
                   for x in triggers[i] for y in triggers[j])
    # Each dependency outside a p goes to earlier tokens. A p has
    # itself as sole domain member and returns an earlier token.
    seen = set(atoms)
    for w, (a, r) in codes.items():
        assert r in seen and (a <= seen or (w in loops and a == {w}))
        seen.add(w)


def curried():
    for w, (a, t) in codes.items():
        if t in codes:
            b, v = codes[t]
            yield w, a, b, v


def direct_rules():
    # w = [A][B]t belongs to D_X exactly when A A X has t.
    supports = {x: [] for x in tokens}
    for w, a, _, t in curried():
        for h in feed(a, a):
            if h in codes and codes[h][1] == t:
                supports[w].append(codes[h][0])
    # A rule for D_X D_X X needs w in D_X, each token of A in D_X,
    # and B contained in X. No test on whether w belongs to A.
    out = set()
    for w, a, b, t in curried():
        choices = [supports[x] for x in a | {w}]
        for witness in product(*choices):
            demand = b.union(*witness)
            if legal(demand):
                out.add((demand, t))
    return out


if __name__ == "__main__":
    check_structure()
    actual = direct_rules()
    assert actual == set(rules)
    print(f"{len(tokens)} tokens, {len(loops)} self references, {len(actual)} rules")
    print("All pairs, domains, 9 application cases and direct supports agree.")
