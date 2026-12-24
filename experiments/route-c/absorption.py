"""Directed path controls for route-c-absorption.md. No beta oracle."""
from itertools import product


def compose(left, right):
    return {(x, z) for x, y in left for u, z in right if u == y}


def powers(n, rel):
    ident = {(i, i) for i in range(n)}
    result = [ident]
    for _ in range(n):
        result.append(compose(result[-1], rel))
    assert result[-1] == result[-2]
    return result


def closure(n, rel):
    # Independent breadth-first computation.
    result = set()
    for start in range(n):
        seen, todo = {start}, [start]
        while todo:
            v = todo.pop()
            for x, y in rel:
                if x == v and y not in seen:
                    todo.append(y)
                    seen.add(y)
        result.update((start, v) for v in seen)
    return result


def graph_tests():
    counts = [0, 0]
    for n in range(1, 5):
        pairs = list(product(range(n), repeat=2))
        for flags in product((0, 1), repeat=n*(n-1)):
            choices = iter(flags)
            rel = {(x, y) for x, y in pairs if x == y or next(choices)}
            p = powers(n, rel)
            for k in range(1, n):
                # Largest set of changes allowed by the one-link inclusion.
                free = {(x, y) for x, y in pairs
                        if all((x, z) in p[k] for t, z in p[k] if t == y)}
                long = closure(n, free)
                assert compose(long, p[k]) == p[k]
                assert long <= p[k]
                counts[0] += 1
                counts[1] += bool(compose(p[k], long) - p[k])
    print("graphs with budget, failures of the opposite order:", counts)


def model(n, up):
    # b=0, a=n-1. The reverse distance from a to b is n-1.
    a = n-1
    dom = range(n)
    rel = {(x, y) for x, y in product(dom, repeat=2) if x <= y+1}
    p = powers(n, rel)
    assert (a, 0) in p[a] - p[a-1]
    # Every edge is the action on b,a of a unary map preserving rel.
    for x, y in rel:
        f = [x]*a + [y]
        if y > x:
            f = [min(x+i, y) for i in dom]
        assert (f[0], f[a]) == (x, y)
        assert all((f[u], f[v]) in rel for u, v in rel)
    # Every two inputs have a common successor a and predecessor 0.
    assert all((x, a) in rel and (0, x) in rel for x in dom)
    moves = set()
    for i in range(a):
        c, d = (i, i+1) if up else (i+1, i)

        def D(x, y):
            return d if (x, y) == (0, a) else c

        assert all(D(x, x) == c for x in dom) and D(0, a) == d
        assert all((D(x, z), D(y, w)) in rel
                   for (x, y), (z, w) in product(rel, repeat=2))
        moves.add((d, c))
    assert moves <= rel
    if up:
        # Diamond and compatibility alone fail already at the first lift.
        assert (a, 0) in closure(n, moves) - p[1]
        assert compose(moves, rel) - rel
    else:
        for k in range(1, n):
            assert compose(moves, p[k]) <= p[k]
        backwards = {(c, d) for d, c in moves}
        assert (a, 0) in closure(n, backwards) - p[1]
        assert all((x, y) in p[x-y] - p[x-y-1]
                   for x, y in closure(n, backwards) if x > y)


def schedules():
    # Compute minimum total budget by inserting waits in
    # the schedule, separately from the backward max/plus formula.
    choices = list(product("CE", (1, 2, 3)))
    count = 0
    for length in range(1, 6):
        for word in product(choices, repeat=length):
            need = 0
            for direction, radius in reversed(word):
                need = max(need, radius) if direction == "C" else need+radius
            # An expansion contributes real slots. A contraction needs
            # its slots anywhere after it and can overlap later demands.
            used = sum(r for sign, r in word if sign == "E")
            for idle in range(4):
                if all(r <= idle+sum(t for s, t in word[j+1:] if s == "E")
                       for j, (sign, r) in enumerate(word) if sign == "C"):
                    break
            assert need == used+idle
            count += 1
    print("mixed schedules:", count)


if __name__ == "__main__":
    graph_tests()
    schedules()
    for size in range(3, 11):
        model(size, True)
        model(size, False)
    print("two families of controls at sizes 3 through 10 passed")
