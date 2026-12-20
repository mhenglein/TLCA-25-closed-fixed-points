"""Finite controls for simultaneous assignments through the normal embedding."""
from itertools import product
from algebra import (call, cell, code, head, label, lam, one, p0, p1, parse,
                     paths, term, zero)

omega = parse("(λx.x x) (λx.x x)")


def selectors(n):
    names = " ".join("a" + str(j) for j in range(n))
    return [f"(λ{names}.a{j})" for j in range(n)]


def mutual():
    # Each row keeps one unguarded argument slot besides the two recursive
    # calls. A full selector must be consumed before the tag is supplied.
    cases = 0
    for n in range(1, 4):
        select = selectors(n)

        def row(j):
            inner = f"(r r {select[(j+1) % n]} token)"
            outer = f"(r r {select[j]} token)"
            if j % 2:
                outer = f"({outer} x)"
            state = label(cell(p0, f"({outer} {inner})"))
            for arg in ["x", "y", "z"]:
                state = label(cell(state, arg))
            return f"(λtoken x y z.{code(state)})"

        half = term("(λr i.i " + " ".join(map(row, range(n))) + ")")
        for tag in (parse(zero), parse(one)):
            token = (omega, tag)
            loops = [call(half, half, parse(i), token) for i in select]
            for j, y in enumerate(loops):
                for k in range(3):
                    args = [term(code(p1)), term(code(p0))][:k]
                    t = call(y, *args)
                    # Indexing before supply costs 2+n steps.
                    for d in range(n+4+k):
                        if d:
                            t = head(t, 1)
                        if d < n+3+k:
                            assert t[1] == (args[-1] if k else token)
                        else:
                            assert lam(t)
                            assert any(paths(t, loops[(j+1) % n]))
                            assert any(paths(t, loops[j]))
                        cases += 1
    print(cases, "two-reducer checks on nested calls, indices and pending arguments")


def classify(rows):
    # Each equation is constant, a guarded product, a copy, or a call
    # headed by the first input. Chase only the leading call at first.
    effective = []
    for i in range(len(rows)):
        seen = set()
        deps = set()
        while rows[i][0] == "call":
            if i in seen:
                return "head cycle"
            seen.add(i)
            deps.update(rows[i][2:])
            i = rows[i][1]
        effective.append(deps | set(rows[i][1:]))
    live = set(range(len(rows)))
    while True:
        keep = {i for i in live if live & effective[i]}
        if keep == live:
            return "guarded" if live else "unique"
        live = keep


def graphs():
    # Independent test by reachability in the original, uncomposed graph.
    counts = dict.fromkeys(["head cycle", "guarded", "unique"], 0)
    for n in range(1, 4):
        kinds = [("const",)] + [("call", j) for j in range(n)]
        kinds += [(s, j, k) for s in ("call", "guard") for j, k in product(range(n), repeat=2)]
        for rows in product(kinds, repeat=n):
            def cycle(heads):
                edges = {(i, j) for i, row in enumerate(rows)
                         for j in ((row[1:2] if row[0] == "call" else ()) if heads else row[1:])}
                for k in range(n):
                    edges |= {(i, j) for i in range(n) for j in range(n)
                              if (i, k) in edges and (k, j) in edges}
                return any(i == j for i, j in edges)
            verdict = "head cycle" if cycle(True) else "guarded" if cycle(False) else "unique"
            assert classify(rows) == verdict
            counts[verdict] += 1
    print("Graphs of arity up to three", counts)


def erasure():
    # A receiver of infinite order may erase a whole applied argument.
    arg = parse("λu.u u u u u u u u u")
    target = term(code(p0))
    receiver = (target,)  # closed K target after its first contraction
    assert head((receiver, arg), 1) == target
    # The normal representation retains it through a T block.
    stored = head((target, arg), 7)
    assert any(paths(stored, arg))
    # Consuming the tag before the index leaves an application at arity 0.
    bad = parse("λr i b.i (λx.x) (λy.y)")
    badstop = head(call(bad, bad, parse("(λx y.x)"), (omega, arg)), 3)
    assert not lam(badstop) and not any(paths(badstop, arg))
    print("Erasing receiver and premature tag controls passed")


if __name__ == "__main__":
    erasure()
    graphs()
    mutual()
