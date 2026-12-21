"""Attack the pending-call test. All lambda tests use pure beta."""
from collections import Counter
from itertools import product
from beta import parse, steps, lam, app
from inert import apply, contract
import reference

I, A, B, O = map(parse, ("λx.x", "λx y.x", "λx y.y", "(λx.x x)(λx.x x)"))
FLIP = parse("λb.b (λx y.y) (λx y.x)")


def half(op, update):
    # λc r.op (r (update c) r)
    return (((op, apply(0, (update, 1), 0)),),)


def seed(op, update, c):
    s = half(op, update)
    return apply(s, c, s)


def arms(op, update, c):
    t = seed(op, update, c)
    first = contract(t, (0,))
    second = contract(first, ())
    assert second == (op, seed(op, update, (update, c)))
    return t, first, second


def normal(t):
    for _ in range(80):
        q = next(steps(t), None)
        if q is None:
            return t
        t = contract(t, q[0])
    raise AssertionError("normalization budget")


def check_updates():
    for op, u, c in product([O, I, A, (I, O)], [I, FLIP, (A, B)], [A, B, O]):
        arms(op, u, c)
    assert [normal((FLIP, c)) for c in (A, B)] == [B, A]
    # The next tags can already agree before the self argument is consumed.
    # This defeats a proposed inference of equality of the initial tags.
    _, p, _ = arms(O, (A, A), A)
    _, q, _ = arms(O, (A, A), B)
    assert p != q

    def drop(t):
        path = (0, 0, 1, 0, 1)
        return contract(contract(t, path + (0,)), path)

    assert drop(p) == drop(q)
    print("36 double contractions, flip and premature collision replayed")


def subterm(t, pos):
    for i in pos:
        t = t[i]
    return t


def pending():
    # Normal probe standing for one marked operator. We skip the enclosing
    # beta redex at this probe, as the real wait cannot supply a binder.
    # This tests transport only, not the existence or separation of waits.
    probe = parse("λx y z u v.v u z y x")

    def hits(t, path=()):
        if t == probe:
            yield path
        elif not isinstance(t, int):
            for i, sub in enumerate(t):
                yield from hits(sub, path + (i,))

    def classify(t, mark):
        assert mark[-1] == 0
        arg = subterm(t, mark[:-1] + (1,))
        if app(arg) and app(arg[0]) and isinstance(arg[0][0], int):
            j = arg[0][0]
            assert arg[1] == j
            # Find r, even beneath extra binders introduced by copying.
            path = mark[:-1]
            while path:
                side, path = path[-1], path[:-1]
                block = subterm(t, path)
                if lam(block):
                    assert side == 0
                    if j == 0:
                        break
                    j -= 1
            else:
                raise AssertionError("missing r")
            parent = subterm(t, path[:-1])
            if lam(parent):
                call = subterm(t, path[:-2])
                assert path[-2] == 0 and app(call)
                assert normal(call[1]) == A
                return "neither"
            assert path[-1] == 0 and app(parent)
            return "tag only"
        # Fully exposed call, possibly reduced further under the probe.
        reference._named(arg, [], 0)
        return "both"

    seen, report = set(), Counter()
    # Different markings on the two halves. Only the first copy is tracked.
    for body in ("λz.z", "λz.λk.k z z", "λz.(λv.v z) z", "λz.λk.z k"):
        op = parse(body)
        # Use an inline body op (probe (...)) rather than (op probe) (...).
        front = (((op, (probe, apply(0, (FLIP, 1), 0))),),)
        back = (((op, (O, apply(0, (FLIP, 1), 0))),),)
        todo = {apply(front, (I, A), back)}
        for depth in range(5):
            later = set()
            for t in todo - seen:
                seen.add(t)
                marks = list(hits(t))
                assert marks
                report.update(classify(t, m) for m in marks)
                red = list(steps(t))
                assert red == list(reference.steps(t))
                for path, u in red:
                    if path + (0,) not in marks:
                        later.add(u)
            todo = later
    assert min(report[k] for k in ("neither", "tag only", "both")) > 0
    print(len(seen), "reducts", dict(report))


def meeting(nxt, i, j):
    seen = set()
    while (i, j) not in seen:
        if i == j:
            return True
        seen.add((i, j))
        i, j = nxt[i], nxt[j]
    return False


def check_tables():
    total = strict = 0
    for n in range(1, 6):
        dom = range(n)
        for u in product(dom, repeat=n):
            # Independent saturation by inverse images of already equal pairs.
            rel = {(i, i) for i in dom}
            while True:
                more = {(i, j) for i, j in product(dom, repeat=2)
                        if (u[i], u[j]) in rel}
                if more == rel:
                    break
                assert rel < more
                rel = more
            for i, j in product(dom, repeat=2):
                assert ((i, j) in rel) == meeting(u, i, j)
                strict += i != j and (i, j) in rel
                total += 1
    assert not meeting((1, 0), 0, 1)  # same orbit, different phases
    print(total, "tag pairs,", strict, "unequal pairs coalescing")


def check_rows():
    pair = parse("λx y k.k x y")
    update = parse("λz k.k (z (λx y.x)) ((z (λx y.x)) (z (λx y.y)))")
    for n, t in product([I, FLIP, (A, A), (A, B)], [I, A, B]):
        assert normal((update, apply(pair, n, t))) == normal(apply(pair, n, (n, t)))
    checks = 0
    for q in range(10):
        def passes(k):
            return k % q == 0 if q else k == 0

        for i, j, r, s in product(range(9), repeat=4):
            if passes(j-i+r-s) and passes(j-i):
                assert passes(r-s)
                checks += 1
    print("12 universal-row reductions,", checks, "admitted offset cases")


if __name__ == "__main__":
    check_updates()
    pending()
    check_tables()
    check_rows()
