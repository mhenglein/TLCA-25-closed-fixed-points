"""Finite controls for systems.md. No search for a closed lambda operator."""
from hashlib import sha256
from itertools import product
from pathlib import Path
from collections import Counter
import json
import random


# An equation is one tuple, with operation followed by arguments. Variables
# 0..n-1 may reference each other arbitrarily. Six extra nodes are reserved
# for a, d, b, P(b,b), t = J(P(a,t)) with color 17, and P(a,t).
def constants(n):
    return [('a',), ('d',), ('J', n+3), ('P', n+2, n+2),
            ('J', n+5), ('P', n, n+4)]


def solve(system, choose=0):
    n = len(system)
    a, d, b, bb, t, _ = range(n, n+6)
    rows = list(system) + constants(n)
    # Choose representatives. An exposed P with unresolved child may leave
    # a projection unresolved. All remaining alias/projection cycles use b.
    root = [None if row[0] in ('=', 'L', 'R') else i for i, row in enumerate(rows)]
    while True:
        updated = False
        for i, row in enumerate(system):
            if root[i] is not None:
                continue
            op, j = row
            k = root[j]
            if k is None:
                continue
            if op != '=':
                ref = rows[k]
                k = root[ref[1 if op == 'L' else 2]] if ref[0] == 'P' else b
            if k is not None:
                root[i] = k
                updated = True
        if not updated:
            break
    root = [b if k is None else k for k in root]
    graph = {i: (row[0], *(root[j] for j in row[1:]))
             for i, row in enumerate(rows) if root[i] == i}
    holes = [i for i in graph if graph[i][0] == 'V']

    def compare(i):
        todo, seen, deps = [(i, b)], set(), set()
        while todo:
            u, v = todo.pop()
            if (u, v) in seen:
                continue
            seen.add((u, v))
            left, right = graph[u], graph[v]
            if left[0] == 'V' and v == b:
                deps.add(u)
            elif left[0] != right[0]:
                return True, set()
            else:
                todo.extend(zip(left[1:], right[1:], strict=True))
        return False, deps

    questions = {j: compare(j) for h in holes for j in graph[h][1:]}
    on = set()
    order = []

    def mismatch(j):
        seed, deps = questions[j]
        return seed or not deps.isdisjoint(on)

    while True:
        activate = [h for h in holes if h not in on and mismatch(graph[h][2])]
        if not activate:
            break
        order.append(activate)
        on.update(activate)

    color = {h: b for h in holes if h not in on}
    for layer in order:
        assigned = {}
        for h in layer:
            _, first, second = graph[h]
            val = color[second] if graph[second][0] == 'V' else second
            assigned[h] = d if mismatch(first) and graph[val][0] == 'a' else a
        color.update(assigned)

    # Fill an actual constructor graph, decorate it, and give the checker
    # only roots and final graph, with no information on how tests resolved.
    def final(i):
        j = root[i]
        return color.get(j, j)

    filled = {i: (row[0], *(final(j) for j in row[1:]))
              for i, row in graph.items() if row[0] != 'V'}
    tag = {a: 0, d: 0, b: 0, bb: 0, t: 17, t+1: 17}
    tag.update({i: 0 for i in filled if filled[i][0] in ('a', 'd')})
    for i in filled:
        u, path = i, set()
        while u not in path and u not in tag:
            path.add(u)
            u = filled[u][-1]
        z = tag.get(u, choose)
        for k in path:
            tag[k] = z
    return [final(i) for i in range(len(rows))], filled, tag, len(order)


# Independent predicate. Equality is by successive partitions on all nodes.
# It does not interpret the solver's hole dependencies or its saturation order.
def classes(graph, tag):
    partition = dict.fromkeys(graph, 0)
    while True:
        keys, out = {}, {}
        for i, row in graph.items():
            key = row[0], tag[i], tuple(partition[j] for j in row[1:])
            out[i] = keys.setdefault(key, len(keys))
        if partition == out:
            return out
        partition = out


def verify(system, roots, graph, tag):
    n = len(system)
    a, d, b, bb, t, pt = range(n, n+6)
    assert roots[n:] == list(range(n, n+6))
    assert [graph[i] for i in roots[n:]] == constants(n)
    assert [tag[i] for i in roots[n:]] == [0, 0, 0, 0, 17, 17]
    bare = classes(graph, dict.fromkeys(graph, 0))
    eq = classes(graph, tag)
    for i, row in graph.items():
        assert row[0] in ('a', 'd', 'P', 'J') and tag[i] >= 0
        if bare[i] == bare[b] or row[0] in ('a', 'd'):
            assert tag[i] == 0
        else:
            assert tag[i] == tag[row[-1]]
    for i, row in enumerate(system):
        op, *args = row
        x = roots[i]
        ys = [roots[j] for j in args]
        if op in ('a', 'd', 'P', 'J'):
            assert graph[x][0] == op
            assert list(map(eq.get, graph[x][1:])) == list(map(eq.get, ys))
            continue
        if op == '=':
            y, = ys
        elif op in ('L', 'R'):
            val = graph[ys[0]]
            y = val[1 if op == 'L' else 2] if val[0] == 'P' else b
        else:
            assert op == 'V'
            w, z = ys
            if eq[z] == eq[b]:
                y = b
            elif eq[w] != eq[b] and eq[z] == eq[a]:
                y = d
            else:
                y = a
        assert eq[x] == eq[y], (i, system, graph)
    return eq


def options(n, operands):
    return ([("=", j) for j in (n, n+1, n+2, n+4)]
            + [(op, j) for op in ('=', 'J', 'L', 'R') for j in operands]
            + [(op, j, k) for op in ('P', 'V') for j in operands for k in operands])


def trials():
    for n in (1, 2, 3):
        yield f"all-{n}", product(options(n, range(n)), repeat=n)
    # Special feedback family: the outputs are L(X), R(X), V(w,z), J(X),
    # and X itself. Check all five values in one simultaneous system.
    h = (('L', 4), ('R', 4), ('V', 1, 0), ('J', 4), ('P', 2, 3))
    yield 'H', [h]
    # Prior audit controls, including consecutive projections and an alias.
    yield 'critic', [(('P', 4, 1), ('J', 0)),
                     (('J', 1), ('L', 0)),
                     (('P', 1, 2), ('R', 0), ('L', 0)),
                     (('V', 3, 1), ('J', 0)),
                     (('V', 3, 1), ('P', 2, 0)),
                     (('L', 1), ('P', 2, 3), ('R', 1), ('=', 0))]
    rng = random.Random(2804)
    for n in (4, 9, 20):
        choices = options(n, range(n+6))
        # One third of random rows force a unary opcode.
        unary = [r for r in choices if len(r) == 2]
        yield f"seed-{n}", (tuple(rng.choice(unary if not rng.randrange(3) else choices)
                                  for _ in range(n)) for _ in range(4000))


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    manifest = {}
    for family, pool in trials():
        digest, layers = sha256(), Counter()
        for system in pool:
            roots, graph, tag, rounds = solve(system)
            eq = verify(system, roots, graph, tag)
            if family == "H":
                b = len(system) + 2
                assert eq[roots[4]] == eq[b+1]
                assert eq[roots[0]] == eq[roots[1]] == eq[b]
            layers[rounds] += 1
            digest.update(repr((system, [eq[i] for i in roots])).encode())
            digest.update(b"\n")
        manifest[family] = dict(cases=sum(layers.values()), layer_counts=dict(layers),
                                sha256=digest.hexdigest())

    # Constant a or a section V(b, a), both through a. Also test a mixed
    # compositional residual with the nonzero constant t supplied as input.
    for system in [(('J', 1), ('P', 2, 0)),
                   (('J', 1), ('P', 2, 0), ('V', 5, 3)),
                   (('J', 1), ('P', 2, 0), ('V', 5, 7))]:
        found = set()
        for n in range(64):
            roots, graph, tag, _ = solve(system, choose=n)
            eq = verify(system, roots, graph, tag)
            assert eq[roots[0]] != eq[len(system)+2]
            found.add(tag[roots[0]])
        assert found == set(range(64))

    # Mutations must fail the separate checker.
    rejects = []
    for mode in ('V', 'cycle', 'alias', 'decoration'):
        rows = (('V', 6, 4), ('J', 2), ('P', 4, 1), ('=', 1))
        roots, graph, tag, _ = solve(rows)
        if mode == 'V':
            roots[0] = 5
        elif mode == 'cycle':
            graph[2] = ('P', 4, 6)
        elif mode == 'alias':
            roots[3] = 6
        else:
            tag[1] = 3
        try:
            verify(rows, roots, graph, tag)
        except AssertionError:
            rejects.append(mode)
    assert len(rejects) == 4
    print(json.dumps(dict(program_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          controls=manifest, residuals=[3, 64], rejected=rejects,
                          seed=2804), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
