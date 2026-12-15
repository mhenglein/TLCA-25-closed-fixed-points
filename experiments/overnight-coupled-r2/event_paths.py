"""Head event and counterexample checks for §§35–36. Run with python3 -B.

Marks wrap nodes. Multiple marks at the same node count as one. The plain
comparison uses the ordinary, unmarked beta code after every step. The
standard probes run first on the recursive singleton fixture in power_paths.
"""
from check import ap, counts, i, ident, lam, normal, pair, parse, step
from head_marks import erase, kind, plug, tick
from power_paths import apply_many, fixture
from shared_gate import enter


def peel(u):
    colored = False
    while kind(u) == 3:
        u = u[0]
        colored = True
    return u, colored


def flag(u, bit):
    return tick(u) if bit and kind(u) != 3 else u


def marked(u):
    (left, v), here = peel(u)
    op, inherited = peel(left)
    if kind(op) == 1:
        y = flag(plug(op[0], flag(v, inherited)), inherited or here)
        return y, inherited
    y, hit = marked(left)
    return flag((y, v), here), hit


def checked(u):
    y, hit = marked(u)
    assert erase(y) == step(erase(u))
    counts["labelled steps"] += 1
    return y, hit


def drop_f(u):
    (op, v), _ = peel(u)
    assert erase(op) == 0
    return v


def moving():
    # The variables are f = 0 and x = 1.
    a = parse(f"λf r x s.s {ident} (r r (f x))")[0]
    b = parse(f"λf r t.f (r r (λs.s {ident} t))")[0]
    c = ap(a, a, 1)
    event = ap(tick(b), b, c)
    z, old = c, c
    for depth in range(1, 9):
        event, hit = checked(event)
        assert hit
        event, _ = checked(event)
        event = drop_f(event)
        z = pair(i, z)
        assert erase(event) == ap(b, b, z)
        assert checked(event)[1]
        # The earlier operand C(x) expands to Q^depth(C(f^depth x)).
        current = ap(a, a, apply_many(0, depth-1, 1))
        expanded = enter(current, 2)
        shifted = pair(i, ap(a, a, apply_many(0, depth, 1)))
        for _ in range(depth - 1):
            current = pair(i, current)
            expanded = pair(i, expanded)
            shifted = pair(i, shifted)
        assert current == old and expanded == shifted
        old = expanded
        counts["shifted records"] += 1


def finite():
    # The normalizing example can show the same componentwise comparison
    # at arbitrary gaps. The second operator never acquires a mark.
    for depth in range(1, 9):
        body = "(λu.x) t"
        for _ in range(depth):
            body = f"f ({body})"
        first = parse(f"λx f t.{body}")[0][0]
        term = (tick(first), i)
        term, hit = checked(term)
        assert hit
        for _ in range(depth):
            term = drop_f(term)
        second, arg = erase(term)
        assert lam(second) and arg == i
        result, hit = checked(term)
        assert erase(result) == 1 and not hit
        # Compare the first abstraction to the second after x := f^depth x.
        local = first[0]
        for _ in range(depth):
            local = local[1]
        left = (apply_many(1, depth, step(local)),)
        right = (apply_many(1, depth, second[0]),)
        assert normal(left) and left == right
        counts["independent records"] += 1


def controls():
    # An application mark survives substitution onto a marked variable.
    nested = ((tick(0),), i)
    assert checked(tick(nested)) == (tick(i), False)
    # The supplied root and the result both receive the lambda's bit.
    fn = parse("λp x.p x")[0]
    result, hit = checked((tick(fn), i))
    assert hit and peel(result)[1] and peel(peel(result)[0][1])[1]
    counts["bit controls"] += 2


if __name__ == "__main__":
    fixture()
    moving()
    finite()
    controls()
    print(dict(counts))
