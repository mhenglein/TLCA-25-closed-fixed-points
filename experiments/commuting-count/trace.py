"""Counts in the A104 grammar. No beta-equivalence oracle or external packages."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import runpy

A, B, INF = "a", "b", "infinite"


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def count(n, equations):
    """Integers are variables, unary tuples L, binary tuples Z, A and B constants."""
    vertices = list(range(n)) + [A, B]
    arrows, nodes = [], []

    def add(t):
        if t not in vertices:
            args = tuple(map(add, t))
            if len(args) == 1:
                arrows.append((args[0], len(vertices)))
            else:
                nodes.append((len(vertices), *args))
            vertices.append(t)
        return vertices.index(t)

    eq = [(add(x), add(y)) for x, y in equations]
    total = 0
    for choices in product(range(3), repeat=n+len(arrows)):
        colors = list(choices[:n]) + [0, 1] + [None]*(len(vertices)-n-2)
        for v, (_, i) in zip(choices[n:], arrows):
            colors[i] = v
        for i, j, k in nodes:
            colors[i] = min(2, colors[j]+colors[k])
        if any(colors[i] != colors[j] for i, j in eq):
            continue
        if any(colors[i] < 2 and colors[i] != colors[j] for i, j in arrows):
            continue
        cls = [n+c if c < 2 else i for i, c in enumerate(colors)]
        definitions = {(i, j, k) for i, j, k in nodes if colors[i] == 2}
        equal = set(eq)
        while True:
            for i, j in equal:
                a, b = cls[i], cls[j]
                if a != b:
                    if colors[a] != colors[b]:
                        break
                    cls = [a if u == b else u for u in cls]
            else:
                # Recompute incidences after quotienting.
                l, z, rev = {}, {}, {}
                for i, j in arrows:
                    equal.add((cls[j], l.setdefault(cls[i], cls[j])))
                for i, j, k in definitions:
                    a, b = z.setdefault(cls[i], (cls[j], cls[k]))
                    equal.update([(a, cls[j]), (b, cls[k])])
                    equal.add((cls[i], rev.setdefault((cls[j], cls[k]), cls[i])))
                if any(cls[i] != cls[j] for i, j in equal):
                    continue
                if any(i in z and colors[j] < 2 for i, j in l.items()):
                    break
                more = {(j, z[i][1], z[i][0]) for i, j in l.items() if i in z}
                if more - definitions:
                    definitions.update(more)
                    continue
                known = {n, n+1}
                while True:
                    done = {i for i, (j, k) in z.items() if j in known and k in known}
                    if done <= known:
                        break
                    known.update(done)
                if not set(cls) <= known:
                    return INF
                total += 1
            break
    return total


def joint(*maps):
    return count(len(maps[0]), [(i, t) for f in maps for i, t in enumerate(f)])


def z(a, b):
    if (a, b) in ((A, A), (A, B), (B, A)):
        return b if a == A else a
    return (a, b)


def swap(a):
    if a in (A, B):
        return a
    if isinstance(a, tuple) and len(a) == 2:
        return z(a[1], a[0])
    return (a,)


def compose(f, g):
    def put(t):
        if isinstance(t, int):
            return g[t]
        if t in (A, B):
            return t
        if len(t) == 1:
            return swap(put(t[0]))
        return z(put(t[0]), put(t[1]))
    return tuple(map(put, f))


def inputs(t):
    if isinstance(t, tuple):
        return set().union(*(inputs(u) for u in t))
    return {t} if isinstance(t, int) else set()


def acyclic(f):
    return not inputs(compose(f, f))


def enumeration():
    rows = [0, 1, (0,), (1,), A, B, (A, 0), (0, A), (A, 1), (1, A),
            (0, 1), (1, 0), (0, 0), (1, 1)]
    maps = list(product(rows, repeat=2))
    ground = {A, B}
    for _ in range(2):
        ground |= {z(x, y) for x in ground for y in ground}
    # Independent check by evaluating finite normal ground trees directly.
    sol = {f: {x for x in product(ground, repeat=2) if compose(f, x) == x} for f in maps}
    counts, stats = Counter(), Counter()
    for f, g in combinations_with_replacement(maps, 2):
        k = joint(f, g)
        counts[str(k)] += 1
        if k != INF:
            require(k == len(sol[f] & sol[g]), ("ground", f, g, k))
        if len(inputs(f)) == len(inputs(g)) == 2:
            stats["all_inputs"] += 1
            require(k == INF or k in (0, 1, 2, 4), ("powers", f, g, k))
        fg, gf = compose(f, g), compose(g, f)
        if fg == gf:
            stats["commuting"] += 1
            require(k == (1 if acyclic(fg) else INF), ("product", f, g, k))
        elif fg == compose(g, g) or gf == compose(f, f):
            # One generator c satisfies f c = g c = c^2.
            stats["right_only"] += 1
            c = g if fg == compose(g, g) else f
            require(k == (1 if acyclic(c) else INF), ("cofinal", f, g, k))
    return dict(ground=len(ground), maps=len(maps), pairs=sum(counts.values()),
                counts=dict(counts), tests=dict(stats))


def controls():
    for n in range(1, 7):
        s = A
        for i in range(n):
            s = (s, i)
        p = tuple((A, i) for i in range(n+1))
        q = tuple((i, A) for i in range(n)) + (s,)
        require(joint(p, q) == n+1, ("sum", n))
        require(joint(p, tuple((i, A) for i in range(n+1))) == 2**(n+1), ("cube", n))
    require(joint((0, (0,)), (0, A)) == INF, "forwarding")
    require(joint((1, 1), (A, 0)) == 1, "cyclic product")
    require(count(0, []) == 1 and count(0, [(A, B)]) == 0, "ground")


def syntax():
    p = runpy.run_path(str(Path(__file__).resolve().parents[1] / "regular-separation/probe.py"))
    app, lam, head = (p[k] for k in ("app", "lam", "head"))
    k = lam(2, 1)
    flip = lam(3, app(0, 1, 2))
    # The two variables outside z are t and v. The arbitrary v must remain.
    u = lam(1, app(0, 1, 2, k))
    require(head(app(u, flip), 6) == 1, "free exchange source")
    read = lam(3, 2)
    require(head(app(u, read), 4) == 0, "free source tag")


def check_all():
    syntax()
    controls()
    return enumeration()


if __name__ == "__main__":
    result = check_all()
    path = Path(__file__).resolve().parents[2] / "results/commuting-count/trace.json"
    require(result == json.loads(path.read_text()), "fixture")
    print("PASS", result)
