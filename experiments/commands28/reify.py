"""An actual closed syntax reifier and two independent reduction paths.

A test input is Scott data for a closed term. The expected output is the
normal two-constructor code of exactly that same syntax. A test never asks
for a normal form of the represented term. No simulation of the certificate
checker or enumeration is assumed by this experiment.
"""
from functools import cache
from itertools import count
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from discount import A, L, V, I, PI, apps, pack
from tag_replay import named, indices, next_terms, named_children
from tagmotion import OMEGA


def lam(params, t):
    for x in reversed(params):
        t = ("l", x, t)
    return t


def call(f, *args):
    for x in args:
        f = ("a", f, x)
    return f


def reifier():
    name = count()
    # lookup lookup i env = i (env first) (lambda pred. lookup lookup pred (env second))
    r, i, env, p, left, right = [next(name) for _ in range(6)]
    fst = lam((left, right), left)
    snd = lam((left, right), right)
    find = lam((r, i, env), call(i, call(env, fst),
               lam((p,), call(r, r, p, call(env, snd)))))
    # Two free constructor parameters a,b are bound by the output wrapper.
    t, a, b, q, node, e, n, f, u, body, v, s, j = [next(name) for _ in range(13)]
    pushed = lam((s,), call(s, v, e))
    read = lam((n,), call(find, find, n, e))
    app = lam((f, u), call(a, call(q, q, f, e), call(q, q, u, e)))
    bind = lam((body,), call(b, lam((v,), call(q, q, body, pushed))))
    loop = lam((q, node, e), call(node, read, app, bind))
    return indices(lam((t, a, b), call(loop, loop, t, lam((j,), j))))


def sc(i):
    return PI if i == 0 else L(L(A(V(0), sc(i - 1))))


def tree(t):
    if isinstance(t, V):
        b = A(V(2), sc(t.i))
    elif isinstance(t, A):
        b = apps(V(1), tree(t.f), tree(t.x))
    else:
        b = A(V(0), tree(t.b))
    return L(L(L(b)))


@cache
def terms(n, d):
    if n == 1:
        return tuple(V(i) for i in range(d))
    return (tuple(L(u) for u in terms(n - 1, d + 1))
            + tuple(A(x, y) for k in range(1, n - 1)
                    for x in terms(k, d) for y in terms(n - 1 - k, d)))


def trial(r, t, bound=600):
    cur = A(r, tree(t))
    goal = L(L(pack(t)))
    for i in range(bound + 1):
        direct = next(next_terms(cur), None)
        other = next(named_children(named(cur, (), count())), None)
        if direct is None:
            assert other is None and cur == goal
            return i
        assert other is not None and indices(other) == direct
        cur = direct
    raise AssertionError("UNKNOWN at contraction bound")


def main():
    r = reifier()
    inputs = [x for i in range(2, 8) for x in terms(i, 0)]
    assert len(set(inputs)) == len(inputs)
    costs = [trial(r, t) for t in inputs]
    print(f"PASS all {len(inputs)} closed terms of 2 to 7 nodes, {sum(costs)} steps, "
          f"range {min(costs)} to {max(costs)}")
    deep = V(17)
    for _ in range(18):
        deep = L(deep)
    extra = [OMEGA, A(L(I), OMEGA), L(A(V(0), OMEGA)), deep]
    print("PASS divergent, erased, nested and 18-binder inputs", [trial(r, t) for t in extra])


if __name__ == "__main__":
    main()
