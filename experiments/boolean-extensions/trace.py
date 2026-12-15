"""Small checks for the period lift, the auxiliary edges and Boolean factors."""
from itertools import product, combinations
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
m = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, need, redex = (m[k] for k in ("app", "lam", "one", "need", "redex"))
lift = m["old"]["lift"]
I, O = m["I"], m["omega"]
T, B = m["bits"]


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def main_tag(h, y):
    return pair(T, pair(h, y))


def heads(s, target, cap=12):
    for count in range(cap+1):
        if s == target:
            return count
        u = s
        path = ()
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "head stuck")
            u = u[0]
            path += (0,)
        s = one(s, path)
    raise AssertionError("increase the explicit path budget")


def syntax():
    # Free 0,1,2 in the ambient scope stand for K,F,t.
    v = lam(2, pair(app(3, app(0, T)), app(2, main_tag(app(1, 1), 0))))
    h = app(v, v)
    image = pair(app(1, app(2, T)), app(0, main_tag(h, 2)))
    n = heads(app(h, 2), image)
    for u in (I, O, app(O, 0), app(2, I)):
        for w in (I, app(O, I), 1):
            n += heads(app(pair(u, w), T), u)
            n += heads(app(pair(u, w), B), w)
            n += heads(app(pair(I, u), T), I)
    for k in (1, 2, 3, 4):
        for i in range(k):
            s = lam(k, k-1-i)
            n += heads(app(s, *([0]*k)), 0)
            n += heads(app(s, *range(k)), i)
    return n


def graph(size, broken=False):
    # t is a pair with first projection. Check each endomap separately.
    # No finite lambda algebra or C021 realizer is assumed by this check.
    names = tuple(range(size))
    def periodic(h, t):
        u = t
        for _ in range(size):
            u = h[u]
            if u == t:
                return True
        return False

    matrices = comparisons = 0
    for h in product(names, repeat=size):
        on = [periodic(h, x) for x in names]
        def cls(x):
            return ("cycle", x//2) if on[x] else ("alone", x)
        def ordinary(t):
            return ("main", t)
        adj = {}
        def add(a, b):
            adj.setdefault(a, set()).add(b)
            adj.setdefault(b, set()).add(a)
        for i, j in combinations(names, 2):
            if on[i] and on[j] and i//2 == j//2:
                add(ordinary(i), ordinary(j))
        # Pack all valid rule truth patterns. The position i//2=0 models
        # the carrier with fixed first component for the two answers.
        rules = [(0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)]
        if broken:
            rules.append((1, 1, 0, 1))
        for j, (p, q, u, v) in enumerate(rules):
            add(("aux", j, p), ordinary(u))
            add(("aux", j, q), ordinary(v))
        for i in names:
            seen = {ordinary(i)}
            todo = [ordinary(i)]
            while todo:
                for y in adj.get(todo.pop(), ()):
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            for j in names:
                if (ordinary(j) in seen) != (cls(i) == cls(j)):
                    need(broken, "new connection")
                    return "counterexample detected"
                comparisons += 1
        matrices += 1
    need(not broken, "unsound rule should change a kernel")
    return matrices, comparisons


def factors(n, d):
    # n colors on d product coordinates. Two descriptions of every partition.
    colors = range(n)
    points = range(d)
    masks = tuple(product(range(2), repeat=d))
    def choose(mask, u, v):
        return tuple(u[j] if mask[j] else v[j] for j in points)
    witnesses = set()
    for parts in product(masks, repeat=n):
        if not all(sum(c[j] for c in parts) == 1 for j in points):
            continue
        word = (-1,)*d
        for i in colors:
            word = choose(parts[i], (i,)*d, word)
        need(tuple(tuple(int(x == i) for x in word) for i in colors) == parts,
             "recover colors")
        witnesses.add(word)
    need(witnesses == set(product(colors, repeat=d)), "missing partition")
    # The global distinction disappears at every individual coordinate.
    if d >= 2:
        extra = tuple(j % 2 for j in points)
        need(all(extra != (i,)*d for i in colors), "extra collapses globally")
        need(all(extra[j] in colors for j in points), "missing local answer")
    return len(witnesses)


def checks():
    return dict(contractions=syntax(), actions=list(graph(4)), bad=graph(4, True),
                partitions=[[n, d, factors(n, d)] for n in (2, 3, 4)
                            for d in (1, 2, 3)])


if __name__ == "__main__":
    result = checks()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/boolean-extensions/trace.json"
    need(result == json.loads(out.read_text()), "stored results changed")
