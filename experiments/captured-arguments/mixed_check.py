"""Literal head stops and hostile rewrites of the four-slot code.

Raw steps are on de Bruijn terms. The second check uses the separately
specified macro rule. It selects a single node by occurrence, without globally
rewriting a shared subexpression or suppressing the inactive fields.
"""
from itertools import product
from random import Random
import json

from directed_check import I as ID, O, ap, lam, names, raw, sites, step, vr
from encoded_check import head, split


def start(g, i):
    return ap(g, g, i, g, i, g, i, g)


def diag(u, a, x):
    return ap(u, a, x, a, x)


def cr(u, x, y):
    return ap(u, x, y, x, y)


def hold(l, g, t):
    return ap(l, l, g, *([I]*5), t)


I = lam("a u d h v r f", ap("u", "a", "a", "a", ap("d", "d", "h", "v", "r", "f", "h", "d")))
J = lam("a u w x y z", ap("u", "a", cr("u", "x", "w"), "a",
                             cr("u", diag("u", "a", diag("u", "a", "z")), "y")))
D = lam("d b", ap("b", start("d", I), ap("d", "d", J)))
L = lam("l g p q r s h t", diag(ap("g", "g", J), start("g", I), hold("l", "g", "t")))
A = start(D, I)
Q = ap(D, D, J)


def u4(a, b, c, d):
    return ap(Q, a, b, c, d)


def F(x):
    return diag(Q, A, x)


def C(x, y):
    return cr(Q, x, y)


def Z(x):
    return hold(L, D, x)


def expand(a, b, c, d):
    return u4(A, C(b, a), A, C(F(F(d)), c))


def linear_use(t):
    def check(v):
        if v[0] == "v":
            return {v[1]} if isinstance(v[1], int) else set()
        if v[0] == "@":
            return check(v[1]) | check(v[2])
        seen = check(v[1])
        assert 0 in seen
        return {n-1 for n in seen if n}
    assert check(t) == set()


def turn(t, arity):
    """Consume just the selected head round. No reduction of arguments."""
    phases = []
    for _ in range(arity):
        op, stack = split(t)
        width = len(stack)
        p = head(t)
        assert p is not None and p == (0,)*(width-1)
        phases.append([width, "D" if op == D else "other"])
        t = step(t, names(t), {p})[0]
    return t, phases


def literal():
    x = vr("x")
    tests = [x, ID, O, lam("s", ap("s", x, lam("r", "s"))), ap(O, lam("s", "x"))]
    assert all(not sites(t) for t in (I, J, D, L))
    for v in (I, J, D, F(x)):
        linear_use(v)
    u, sa = turn(A, 9)
    assert u == F(A)
    for i, v in enumerate(tests):
        a, b, c, d = (tests[(i+j) % len(tests)] for j in range(4))
        u, su = turn(u4(a, b, c, d), 8)
        assert u == expand(a, b, c, d)
        u, sz = turn(Z(v), 8)
        assert u == F(Z(v))
    for seq in (su, sz):
        assert all(width not in (6, 7, 8) or op != "D" for width, op in seq[1:])
    t = F(x)
    widths = []
    for k in range(3):
        linear_use(t)
        widths.append(sum(v == x for _, v in raw(t)))
        assert widths[-1] == 2**k + 8**k
        if k < 2:
            t, _ = turn(t, 8)
    return dict(arity={"A": sa, "U": su, "Z": sz}, payloads=len(tests),
                live_x_one_input=widths)


# Abstract syntax for individual full rounds. 0 is A. Positive integers
# are three labels on otherwise identical restart codes.
def f(x):
    return (0, x, 0, x)


def pair(x, y):
    return (x, y, x, y)


def make(t):
    if isinstance(t, int):
        return t
    x, y = t
    return pair(make(x), f(make(y)))


def open_at(t, path):
    if path:
        i = path[0]
        return t[:i]+(open_at(t[i], path[1:]),)+t[i+1:]
    if isinstance(t, int):
        return f(t)
    a, b, c, d = t
    return (0, pair(b, a), 0, pair(f(f(d)), c))


def switch(t):
    if isinstance(t, int):
        return t
    x, y = t
    # F C(x,y) is C(y,x) on G-fixed inputs. The code for M
    # stores C(x,F y), so it becomes M(F y,F x).
    return (switch(y), switch(x))


def read(t):
    if isinstance(t, int):
        return t
    s, r = read(t[0]), read(t[1])
    if s == 0:
        return switch(r)
    if r == 0:
        return s
    return (s, switch(r))


def recoveries():
    rng = Random(14934)
    classes = {1: [1, 2, 3]}
    for n in range(2, 6):
        classes[n] = [p for k in range(1, n)
                      for p in product(classes[k], classes[n-k])]
    count = begun = 0
    for trees in classes.values():
        assert len(trees) == len(set(trees))
        for tree in trees:
            t = make(tree)
            for i in range(10):
                assert read(t) == tree
                path, node = [], t
                while isinstance(node, tuple) and rng.randrange(5):
                    j = rng.randrange(4)
                    path.append(j)
                    node = node[j]
                t = open_at(t, path)
                begun += not path
                count += 1
            assert read(t) == tree
            assert read(f(t)) == switch(tree)
            assert read(f(f(t))) == tree
    return dict(trees=[len(t) for t in classes.values()],
                root_turns=begun, all_turns=count)


def timing():
    # Test the actual affine identity. Equal speeds give a false control.
    ok = 0
    positive = 0
    for i, j, k, l in product(range(9), repeat=4):
        left = (i+2*k)-(j+2*l)
        right = (i+4*k)-(j+4*l)
        assert 2*left-right == i-j
        ok += 1
        positive += int(left == 0 and i != j)
    assert positive
    return dict(splits=ok, first_branch_only_would_lose=positive)


if __name__ == "__main__":
    print(json.dumps(dict(literal=literal(), histories=recoveries(), timing=timing()),
                     indent=2, sort_keys=True))
