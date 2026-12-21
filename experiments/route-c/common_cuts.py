"""Finite controls for route-c-common-cuts.md. Python 3, no dependencies."""
from itertools import product

import beta
import reference
from adjacent import development
from feedback_rows import apply, contract


def paint(t, colours, depth=0):
    """Replace each free input occurrence in preorder, respecting binders."""
    if isinstance(t, int):
        return t if t < depth else depth + next(colours)
    return tuple(paint(child, colours, depth + beta.lam(t)) for child in t)


def count(t, depth=0):
    if isinstance(t, int):
        return int(t >= depth)
    return sum(count(child, depth + beta.lam(t)) for child in t)


def bind(t, n):
    for _ in range(n):
        t = (t,)
    return t


def replay():
    paths = cases = 0
    for source in (
        "λx.(λu.λb.u (u b)) (λy.x y x)",
        "λx.(λu.λb.b u u) ((λd.x) (x x))",
        "λx.λb.(λv.λw.b (v w x) x) ((λs.s) x)",
        "λx.(λf.f (λu.u x) x) (λy z.λu.u y z)",
        "λx.(λy.λz.z) (λu.x u)",
    ):
        t = beta.parse(source)[0]
        wave = t
        for _ in range(3):
            wave = development(wave)
        cone = beta.cone(t, limit=500, nodes=200)
        assert cone.complete and wave in cone.parents
        # A diagonal may have been partly reduced before occurrences are split.
        for parent in cone.parents:
            rest = beta.cone(parent, limit=500, nodes=200)
            assert rest.complete and wave in rest.parents
            paths += 1
            for colours in product(range(3), repeat=count(parent)):
                p = bind(paint(parent, iter(colours)), 3)
                for path in rest.path(wave):
                    pos = (0, 0, 0) + path
                    a = contract(beta.steps, p, pos)
                    assert a == contract(reference.steps, p, pos)
                    p = a
                assert paint(p[0][0][0], iter([0]*count(wave))) == wave
                cases += 1
    print(paths, "diagonal paths,", cases, "colourings")


def arities():
    # Normal code for the n-ary Church tuple. The first j binder is unused.
    for n in range(1, 7):
        code = bind(apply(0, *range(n, 0, -1)), n+2)
        j = beta.parse("λa b.a b")
        w = bind(apply(0, j, *range(n, 0, -1)), n+1)
        call = apply((2, 2), j, w, code)
        half = bind(apply(0, *([call]*n)), 3)
        seed = half, half
        s = apply(seed, j, w, code)
        for engine in beta.steps, reference.steps:
            assert not list(engine(half))
            assert contract(engine, seed) == bind(apply(0, *([s]*n)), 2)
            # Replace every descendant independently under fresh binders.
            inputs = list(range(n))
            read = bind(apply(0, *(i+2 for i in inputs)), 2)
            t = bind(apply(read, j, w, code), n)
            for depth in (2, 1, *range(n, -1, -1), *range(n, -1, -1)):
                t = contract(engine, t, (0,)*(depth+n))
            assert t == bind(apply(0, *(i+1 for i in inputs)), n+1)
    print("seed arities 1..6, two reduction engines")


def trees():
    # At a pair node, a uniform layer can select left, right or both.
    # A missing branch supplies the centre throughout its remaining leaves.
    words = {(1,)}
    for n in range(1, 4):
        words = {tuple(b*x for b in mask for x in v)
                 for mask in ((1, 0), (0, 1), (1, 1)) for v in words}
        if n == 2:
            assert (1, 0, 0, 1) not in words
        assert len(words) == 3**n
        print(n, "layers,", len(words), "uniform,", 2**(2**n)-1, "nonempty masks")


if __name__ == "__main__":
    replay()
    arities()
    trees()
