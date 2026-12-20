"""Finite attempts to break the graph comparison in route-c-networks.md."""
from itertools import product
from beta import parse
from inert import apply, head_steps
from menu import cell
from patterns import K, S
from probe import I, OMEGA


def compare(nodes):
    """Maximal relation closed under child comparisons, by deletion."""
    pairs = set(product(range(len(nodes)), repeat=2))
    while True:
        keep = {(i, j) for i, j in pairs
                if nodes[i][0] == nodes[j][0] and
                all(p in pairs for p in zip(nodes[i][1:], nodes[j][1:]))}
        if pairs == keep:
            return pairs
        pairs = keep


def views(nodes):
    """Independent test by distinguishing finite rooted trees."""
    col = [0] * len(nodes)
    for _ in nodes:
        ids = {}
        nxt = []
        for label, *children in nodes:
            sig = label, tuple(col[c] for c in children)
            nxt.append(ids.setdefault(sig, len(ids)))
        col = nxt
    return {(i, j) for i, j in product(range(len(nodes)), repeat=2)
            if col[i] == col[j]}


def check_links(nodes, valid):
    """Forward rule only. Reference numbers are checked before using a link."""
    rows = sorted((i, j) for i, j in valid if len(nodes[i]) == 3)
    refs = {row: k for k, row in enumerate(rows)}
    printed, obligations = set(), []
    for i, j in rows:
        v, x, y = nodes[i]
        w, a, b = nodes[j]
        assert v == w
        for s, t in [(x, a), (y, b)]:
            if s == t or (len(nodes[s]) == 1 and nodes[s] == nodes[t]):
                continue
            k = refs[s, t]
            assert (s, t) == rows[k]
            obligations.append((s, t, k))
        printed.add(((x, y), (a, b)))
    # Derive output equalities once without reading any child proofs.
    equal = [nodes[i][0] == nodes[j][0] and
             (nodes[i][1:], nodes[j][1:]) in printed for i, j in rows]
    assert all(equal)
    for s, t, k in obligations:
        u, v = rows[k]
        assert s == u and equal[k] and v == t


def graphs():
    # A repeated loop vs one node. A constant first field hides a leaf change.
    sample = [(0, 0, 0), (0, 2, 2), (0, 1, 1),
              (0, 3, 5), (0, 4, 6), ("S",), ("K",)]
    good = compare(sample)
    check_links(sample, good)
    assert (0, 1) in good and (3, 4) not in good
    assert sample[3][0] == sample[4][0]
    # A local proof without its recursive obligations would equate two leaves.
    assert sample[5] != sample[6]
    total = hidden = 0
    for n in (1, 2, 3):
        options = [("S",), ("K",), *product(range(2), range(n), range(n))]
        for nodes in product(options, repeat=n):
            valid = compare(nodes)
            assert valid == views(nodes)
            check_links(nodes, valid)
            total += 1
            hidden += any(x[0] == y[0] and (i, j) not in valid
                          for i, x in enumerate(nodes) for j, y in enumerate(nodes))
    print(f"{total} labelled graphs, {hidden} with false root-only matches")


def periods():
    # Compare all phase solutions across two displays of each repeated orbit.
    tests = matches = 0
    for bits in product(range(2), repeat=4):
        def step(pair):
            x, y = pair
            return bits[2*x+y], bits[2*y+x]
        for start in product(range(2), repeat=2):
            states = []
            z = start
            for r in range(1, 5):
                states.append(z)
                z = step(z)
                tests += 1
                if z != start:
                    continue
                nodes = []
                for count in [1, 2]:
                    offset = len(nodes)
                    for i, row in enumerate(states * count):
                        child = offset + 2*((i-1) % (r*count))
                        for j, value in enumerate(row):
                            nodes.append((value, child+j, child+1-j))
                valid = compare(nodes)
                assert valid == views(nodes)
                check_links(nodes, valid)
                assert all((i, i+2*r) in valid for i in range(2*r))
                matches += 1
    print(f"{tests} return tests, {matches} repeated phase diagrams")


def reductions():
    # Dummy classifier I only tests the projection and assembly steps.
    b = parse(r"λj x y k.k ((x (λr s.r)) (y (λr s.r))) (j (λs.s x y))")
    right = parse(r"λr s.s")
    pairs = 0
    for f, tag, z in product((K, S, OMEGA), (I, OMEGA), (I, K, OMEGA)):
        x, y = cell(f, (OMEGA, tag)), cell(z, OMEGA)
        gate = apply(b, I, x, y)
        left_part = head_steps((gate, K), 6)
        assert left_part == ((x, K), (y, K))
        assert head_steps(left_part, 3) == (f, (y, K))
        assert head_steps((y, K), 3) == z
        assert head_steps((gate, right), 7) == cell(x, y)
        pairs += 1
    print(f"{pairs} gate inputs checked by both beta reducers")


def probes():
    # Trace only the forced right path. Two leaf kinds read t and z.
    graphs_checked = 0
    for n in range(1, 5):
        for edges in product(range(-2, n), repeat=n):
            for d in range(6):
                i = 0
                for depth in range(d+1):
                    values = ["b", ("omega", d-depth), "a"]
                    if edges[i] < 0:
                        inputs = ["b", "b", "a"] if edges[i] == -1 else ["b", "omega", "b"]
                        assert len(set(zip(inputs, values))) > len(set(inputs))
                        break
                    i = edges[i]
                else:
                    assert values[1] == ("omega", 0)  # Cannot be another gate.
                graphs_checked += 1
    print(f"{graphs_checked} right-path tests including cycles")


if __name__ == "__main__":
    graphs()
    periods()
    reductions()
    probes()
