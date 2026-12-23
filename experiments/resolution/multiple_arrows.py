"""A finite check for §6 of notes/resolution/multiple-arrows.md.

No imports from the lambda evaluator or from the other web experiments.
Directly test all clauses, even ones unused by the proposed derivations.
In addition to the stated identity experiment, try every legal subset
of a small pool of older tokens as the family of requested outputs.
Only the mathematical proof covers the infinite completion.
"""
from functools import cache
from itertools import combinations, product

atoms = frozenset({"a+", "a-"})
cycles = frozenset({"e+", "e-"})
new = frozenset({"t", "o", "o1", "v"})
base = {
    "e+": [((), "e+")], "e-": [((), "e-")],
    "x": [((), "a-")], "h": [((), "x")], "j": [(("h",), "x")],
    "i": [(("a+",), "a+")], "k": [((), "i")],
    "r+": [(("e+",), "e+")], "r-": [(("e-",), "e-")],
}


def compute(request):
    clauses = base.copy()
    tagged = {"q" + r: [(("k",), r)] for r in request}
    clauses.update(tagged)
    # Single-clause witnesses for the abstraction a at {t}.
    clauses.update({"pass" + q: [(("t",), q)] for q in tagged})
    clauses.update({
        "o1": [((), "t")], "o": [((), "o1")],
        "t": [(("t",), "v"), (("o",), "t")],
        "v": [(("j",), q) for q in ["v", *tagged]],
    })
    tokens = atoms | clauses.keys()

    @cache
    def conflict(a, b):
        if a in atoms or b in atoms:
            return a in atoms and b in atoms and a != b
        if a in new | cycles and b in new | cycles:
            return a != b
        return rule(a, b)

    def legal(items):
        return not any(conflict(a, b) for a, b in product(items, repeat=2))

    def rule(a, b):
        return any(legal(x + y) and conflict(c, d)
                   for x, c in clauses[a] for y, d in clauses[b])

    if not legal(request):
        return None

    for a, b in product(tokens, repeat=2):
        assert conflict(a, b) == conflict(b, a), (a, b)
        if a == b:
            assert not conflict(a, b)
        if a in clauses and b in clauses:
            assert conflict(a, b) == rule(a, b), (a, b)
    for family in clauses.values():
        for domain, result in family:
            assert set(domain) <= tokens and legal(domain) and result in tokens

    def apply(xs, ys):
        return frozenset(r for a in xs for d, r in clauses.get(a, [])
                         if set(d) <= ys)

    def abstract(body):
        return frozenset(a for a, family in clauses.items()
                         if all(r in body(frozenset(d)) for d, r in family))

    def K(z):
        return abstract(lambda _: z)

    I = abstract(lambda y: y)
    J = abstract(lambda y: apply(y, apply(y, y)))
    a = abstract(lambda y: apply(apply(y, apply(y, K(K(y)))), J))
    U = apply(a, a)
    V = apply(U, K(I))
    delta = abstract(lambda y: apply(y, y))
    assert not apply(delta, delta)
    assert "t" in a and "t" not in delta
    assert "k" in K(I) and "j" in J and conflict("k", "j")
    assert set(tagged) <= U and set(request) <= V
    for term in (I, J, a, U, V, delta):
        assert legal(term)
    if set(request) == {"r+", "r-"}:
        assert set(request) <= I
        assert {e for e in cycles if e in apply(V, {e})} == cycles
        assert conflict(*cycles)
        print(f"Identity witness on {len(tokens)} tokens. "
              f"V contains {sorted(V)}. Both recursive inputs return.")
    return len(tokens)


if __name__ == "__main__":
    pool = sorted(atoms | base.keys())
    cases = [n for k in range(len(pool) + 1)
             for choice in combinations(pool, k)
             if (n := compute(choice)) is not None]
    print(f"Checked {len(cases)} legal requests from {len(pool)} tokens, "
          f"including the empty one. Largest core has {max(cases)} tokens.")
