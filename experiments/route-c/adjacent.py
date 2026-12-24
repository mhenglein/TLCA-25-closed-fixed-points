"""All cuts vs adjacent cuts, plus a two-level witness with literal beta steps."""
from functools import lru_cache
from itertools import product
from random import Random

from algebra import head
from beta import app, cone, lam, parse, steps, subst


def compare(limit, hit, adjacent):
    # Names 0,1 for old target/source, 2+2*j and 3+2*j for emissions.
    @lru_cache(None)
    def match(j, n, x, age, y):
        f, b = 2*j+2, 2*j+3
        if not n:
            return hit(x, age, y)
        if adjacent:
            def old(z):
                return match(j+1, n-1, x, age+1, z)
            return (old(y)
                    or (old(f) and match(j+1, n-1, b, 0, y))
                    or (old(b) and (hit(f, 0, y) if n == 1
                                    else match(j+1, n-2, f, 1, y))))

        # Materialize the target in chronological order. The front
        # carries the previous root into a new child before overwriting.
        root = (x, age)
        children = []
        for _ in range(n):
            children = [(root[0], root[1]+1, 0)] + [
                (v, a, w+1) for v, a, w in children] + [(b, 0, 0)]
            root = (f, 0)
        for cut in range(2*n+1):
            row = [f]*cut + [y] + [b]*(2*n-cut)
            if hit(*root, row[0]) and all(
                match(j+1, w, v, a, z)
                for (v, a, w), z in zip(children, row[1:])
            ):
                return True
        return False
    return [match(0, n, 0, 0, 1) for n in range(limit+1)]


def predicate_tests():
    count = 0
    # Exhaust the possible nontrivial threshold entries through two waves
    # actually read by the full enumeration, via partial assignments.
    table = {}
    def hit(x, age, y):
        if x == y:
            return True
        lo, hi = table.get((x, y), (0, 3))
        if lo <= age < hi:
            raise KeyError(((x, y), lo, age, hi))
        return age >= hi

    def walk():
        nonlocal count
        try:
            expected = compare(2, hit, False)
            assert expected == compare(2, hit, True)
            count += 1
        except KeyError as exc:
            k, lo, age, hi = exc.args[0]
            for interval in ((lo, age), (age+1, hi)):
                table[k] = interval
                walk()
            table[k] = (lo, hi)
    walk()
    rng = Random(151)
    for _ in range(2000):
        table = {k: (rng.randrange(13),)*2 for k in product(range(18), repeat=2)}
        assert compare(8, hit, False) == compare(8, hit, True)
    print(count, "partial tables through two waves and 2000 samples through eight")


def development(t):
    if app(t):
        a, b = t
        if lam(a):
            return subst(development(a[0]), development(b))
        return development(a), development(b)
    return (development(t[0]),) if lam(t) else t


def example():
    i = "(λz.z)"
    l = f"(λz.z {i})"
    c = f"(λz.{i})"
    k, d = "(λx y.x)", "(λx y.y)"
    x = f"({i} {i} {l} {i})"
    y = f"({d} {i} {i})"
    # Normal open print templates on a two-state address.
    f, b = f"t {l} {c} {i}", f"t {i} {i}"
    terms = list(map(parse, [x, y] + [p.replace("t", z) for z in (k, d) for p in (f, b)]))
    cones = [cone(t) for t in terms]
    assert all(s.complete for s in cones)
    def hit(v, n, u):
        t = terms[v]
        for _ in range(n):
            t = development(t)
        return t in cones[u].parents
    assert compare(2, hit, False) == compare(2, hit, True) == [False, False, True]
    assert [j for j in range(1, 6) if hit(0, 2, j)] == [2]
    assert not hit(3, 1, 1) and hit(3, 1, 4) and hit(5, 0, 1)
    print("complete cones", [len(s.parents) for s in cones])

    # Verify the entire field, including child comparisons, independently.
    front = f"(λp q a t w v.p p q a t (a ({f})) ((p p q a {d} w (q p q a {d})) v))"
    back = f"(λp q a t.p p q a {d} (a ({b})) (q p q a {d}) (q p q a t))"
    assert all(not list(steps(parse(z))) for z in [front, back])

    def field(z):
        return parse(f"λa.{front} {front} {back} a {k} (a {z}) ({back} {front} {back} a {k})")

    def build(z, counts):
        t = field(z)
        def node(path, n, address):
            nonlocal t
            if not n:
                return
            cut = counts.get(address, n)
            for _ in range(cut):
                t = head(t, 6, path)
            for h in range(cut, 2*n):
                t = head(t, 4, path + (1,)*(h+1))
            for h in range(1, 2*n+1):
                node(path + (1,)*h + (0,), min(h-1, 2*n-h), address+(h,))
        node((0,), 2, ())
        return t

    # The two trees have the same generators and the same stage shapes.
    target = build(x, {})
    source = build(y, {(): 3, (3,): 2})
    def verify(u, v, n, age):
        # Ignore no data except the payloads currently being compared.
        assert u[0][0] == v[0][0] and u[0][1][0] == v[0][1][0]
        a, z = u[0][1][1], v[0][1][1]
        for _ in range(age if n == 0 else 0):
            z = development(z)
        assert z in cones[terms.index(a)].parents
        total = 1
        left, right = u[1], v[1]
        for h in range(1, 2*n+1):
            w = min(h-1, 2*n-h)
            incoming_age = age+1 if h == n else int(h < n)
            total += verify(left[0], right[0], w, incoming_age)
            left, right = left[1], right[1]
        assert left == right
        return total
    assert verify(source[0], target[0], 2, 0) == 9
    print("all nine target positions reached by the literal opposing field")


if __name__ == "__main__":
    example()
    predicate_tests()
