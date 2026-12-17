"""Literal beta paths for the early prints, with stub programs at later addresses."""

from functools import cache
import json
import sys


class Term:
    """Intern for literal equality. Substitution rejects all possible captures."""

    def __init__(self, op, x, y):
        self.op, self.x, self.y = op, x, y
        if op == "var":
            self.free, self.normal = frozenset([x]), True
        elif op == "lam":
            self.free, self.normal = y.free - {x}, y.normal
        else:
            self.free = x.free | y.free
            self.normal = x.op != "lam" and x.normal and y.normal


node = cache(Term)


def var(s):
    return node("var", s, None)


def app(f, *args):
    for x in args:
        f = node("app", f, x)
    return f


def lam(names, body):
    for s in reversed(names.split()):
        body = node("lam", s, body)
    return body


@cache
def sub(q, name, value):
    if name not in q.free:
        return q
    if q.op == "var":
        return value
    if q.op == "lam":
        assert q.x not in value.free
        return lam(q.x, sub(q.y, name, value))
    return app(sub(q.x, name, value), sub(q.y, name, value))


def step(q):
    assert q.op == "app"
    if q.x.op == "lam":
        return sub(q.x.y, q.x.x, q.y)
    return app(step(q.x), q.y)


def get(q, path):
    for c in path:
        assert q.op == ("lam" if c == "d" else "app")
        q = q.x if c == "l" else q.y
    return q


def at(q, path, f):
    if not path:
        return f(q)
    c, rest = path[0], path[1:]
    if c == "d":
        assert q.op == "lam"
        return lam(q.x, at(q.y, rest, f))
    assert q.op == "app"
    if c == "l":
        return app(at(q.x, rest, f), q.y)
    assert c == "r"
    return app(q.x, at(q.y, rest, f))


def run(q, actions):
    for path, count in actions:
        for _ in range(count):
            q = at(q, path, step)
    return q


def arity(q):
    n = 0
    while q.op == "app":
        q, n = q.x, n + 1
    return n


names = "p t f0 g0 f1 g1 f2 g2 u0 v0 u1 v1 i w"
I = lam("v", var("v"))
omega = lam("v", app(var("v"), var("v")))
K = lam("x y", var("y"))
L = lam("x y", var("x"))
marker = lam("v", app(var("v"), L))
zero = lam("h z", var("z"))
a, b, k, s, y, z = map(var, "a b k s y z".split())


def pair(m, n):
    return lam("s", app(s, m, n))


def base(d, th, r=0, index=zero):
    i = 2 + 2*r + (6 if th is not None else 0)
    args = (*d, a, index) if th is None else (*d, a, index, th)
    return app(d[i], *args), app(d[i+1], *args)


def field(d, old, th=None):
    f, g = base(d, th)
    return lam("a", app(f, app(a, old), g))


def keys(d):
    om, t = app(d[-1], d[-1]), app(d[1], *d)
    f, g = base(d, None)
    h, w = base(d, None, 1)
    return field(d, om), lam("a", app(f, app(a, t), app(app(h, app(a, om), w), g)))


def install(n, dense):
    d = tuple(map(var, names.split()))
    p, t, om = app(d[0], *d), app(d[1], *d), app(d[-1], d[-1])
    B, C = keys(d)
    out = [lam(names, pair(field(d, q), field(d, q, key))) for q, key in [(p, B), (t, C)]]

    def wait(body, end):
        params = " ".join([f"y{j}" for j in range(n)] + ["s"])
        return app(d[-2], lam(params, body), *([I]*n), end)

    # At unused late positions substitute a normal, index-guarded stub.
    stub = app(k, I, I, p)
    deep = (wait(app(s, I, d[1], *d), K), p)
    later = [wait(app(s, lam("l z", app(m, z))), marker) for m in [stub, p]]
    links = [(wait(app(s, d[1], *d), I), om), deep, later if dense else deep,
             (pair(b, field(d, t, C)), pair(b, field(d, p, B))),
             (pair(b, app(stub, K)), pair(b, app(p, K)))]
    for ix, (front, back) in enumerate(links):
        th = b if ix >= 3 else None
        r = ix - 3 if ix >= 3 else ix
        pars = names + (" a k b" if ix >= 3 else " a k")
        stay = ix in (2, 4)
        nxt = lam("h z", app(var("h"), app(k, var("h"), z))) if stay else zero
        f, g = base(d, th, r, k)
        h, w = base(d, th, r if stay else r+1, nxt)
        out.append(lam(pars+" y z", app(f, app(a, front), app(app(h, y, w), z))))
        out.append(lam(pars, app(app(h, app(a, back), w), g)))
    out.extend([I, omega])
    assert len(out) == 14 and all(not q.free and q.normal for q in out)
    return out


left, right = "dlr", "dr"
root, child = "dlrr", "drllrr"


def check(j, width, dense):
    n = j * width
    d = install(n, dense)
    B, C = keys(d)
    P, T = app(d[0], *d), app(d[1], *d)

    def layer(key, old):
        return pair(field(d, old), field(d, old, key))

    def stops(q, count, end):
        for _ in range(count):
            assert q.op == "app" and q.y is end
            q = step(q)
        return q

    for q, key in [(P, B), (T, C)]:
        assert arity(q) == 14 and stops(q, 14, omega) is layer(key, q)
    front, back = ("d", 18), ("dr", 16)
    child_front, child_back = ("drl", 18), ("drlr", 16)
    moved = run(B, [front, child_front, ("drlrl", 18)])
    q = stops(get(moved, root), n+2, I)
    assert arity(q) == 15 and step(q) is T
    assert stops(stops(get(moved, child), n+2, K), 2, omega) is T
    q = get(moved, "drlrllrr")
    if dense:
        q = stops(q, n+2, marker)
        assert q.y.op == q.y.y.op == "lam"
        q = step(q)
        assert q.y is L and step(q).op == "lam"
    else:
        assert stops(stops(q, n+2, K), 2, omega) is T

    path = [front, (root, n+3)]
    assert run(B, path) is C and run(field(d, T), [back]) is C
    cheap = [front, child_back]
    costly = [front, child_front, (child, n+4)]
    M = run(field(d, T), cheap)
    plus = run(C, cheap)
    assert M is run(field(d, P), costly)
    assert plus is run(M, [("drr", 16)]) is run(field(d, P), [back]+costly)

    def under(prefix, acts):
        return [(prefix+pos, cnt) for pos, cnt in acts]

    def threads(acts):
        return under("dllr", acts) + under("drr", acts)

    from_p = threads(path) + [("d", 19), (child, 14)] + under(child+left, [back]+costly)
    from_t = [("dr", 17), (root, 14)] + under(root+left, [back]) + under(child+left, cheap)
    R = run(field(d, T, C), from_t)
    assert R is run(field(d, P, B), from_p)
    assert get(R, root) is pair(C, field(d, T, C))
    assert get(R, child) is pair(plus, field(d, P, B))
    v = pair(M, R)
    open_t = [("", 14)] + under(left, cheap) + under(right, from_t)
    open_p = [("", 14)] + under(left, costly) + under(right, from_p)
    assert run(P, open_p) is v is run(T, open_t)
    u = (under(left+child, open_t) + under(right+root+left, cheap)
         + under(right+root+right, from_t))
    zed = (under(left, cheap) + [(right+"dr", 17)] + under(right+root+left, [("drr", 16)])
           + under(right+child+left, cheap))
    V = run(v, u)
    assert V is run(layer(C, v), zed)
    assert get(V, right+root) is pair(plus, R)
    assert get(V, right+child) is get(v, right+child)
    assert get(v, right+child+right) is field(d, P, B)

    # Split the actual B -> C path and replay both x reductions at every occurrence.
    blocks = [[front, (root, width+3)]] + [[(root, width)] for _ in range(j-1)]
    keys_at = [B]
    for block in blocks:
        keys_at.append(run(keys_at[-1], block))
    assert keys_at[j] is C

    def grow(i, q):
        if i == j:
            assert q is P
            return run(q, open_p)
        q = run(q, [("", 14)])
        for block in blocks[:i]:
            q = run(q, under(right, threads(block)))
        for f in [left, right]:
            q = at(q, f+root, lambda old: grow(i+1, old))
        return q

    def change(i, q, shift):
        if i == j:
            assert q is v
            return q if shift else run(q, u)
        for f in [left, right]:
            q = at(q, f+root, lambda old: change(i+1, old, shift))
        if shift:
            q = run(q, under(right, threads(blocks[i])))
            if i == j-1:
                assert q is layer(C, v)
                q = run(q, zed)
        return q

    x, U = v, V
    for i in reversed(range(j)):
        x = layer(keys_at[i], x)
        if i:
            U = layer(keys_at[i], U)
    assert grow(0, P) is x and change(0, x, False) is layer(B, U)
    assert change(0, x, True) is U and get(U, (right+root)*(j-1)) is V
    return n


LEAN = r"""import FrontierResearch.Directed.Budget

open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Directed.Budget

namespace CrossingCosts
variable {A : Type} {i j : Nat} {m n t : T A}

def operands : T A → Nat
  | app f _ => operands f + 1
  | _ => 0

theorem arityStep (h : Inside m n) : operands m = operands n := by
  induction h with
  | var | lam => rfl
  | app _ _ ih => exact congrArg Nat.succ ih

theorem aritySuffix (h : Inner i m n) : operands m = operands n := by
  induction h with
  | done => rfl
  | more a _ ih => exact (arityStep a).trans ih

theorem matchThread {b c : T A}
    (hm : Rounds i m t) (hn : Rounds j n t)
    (lm : ∀ p, Path m p → operands p = operands t → ∃ f y z, p = app (app (app f b) y) z)
    (rn : ∀ q, Path n q → operands q = operands t →
       ∃ g u v, q = app (app (app g c) u) v) :
    ∃ r, Rounds i b r ∧ Rounds j c r := by
  obtain ⟨p,hp,ip⟩ := factor hm
  obtain ⟨q,hq,iq⟩ := factor hn
  obtain ⟨f,y,z,rfl⟩ := lm p hp (aritySuffix ip)
  obtain ⟨g,u,v,rfl⟩ := rn q hq (aritySuffix iq)
  obtain ⟨_,_,rfl,h,_⟩ := innerApp ip
  obtain ⟨_,_,rfl,h,_⟩ := innerApp h
  obtain ⟨_,r,rfl,_,hr⟩ := innerApp h
  obtain ⟨_,_,e,h,_⟩ := innerApp iq
  cases e
  obtain ⟨_,_,e,h,_⟩ := innerApp h
  cases e
  obtain ⟨_,_,e,_,s⟩ := innerApp h
  cases e
  exact ⟨r,hr,s⟩

theorem excess {fa fb ba bb : Nat}
    (shape : fa + ba = fb + bb) (zeros : ba = bb + 1) : fb = fa + 1 := by
  omega

#print axioms matchThread
#print axioms excess
end CrossingCosts
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert not sys.argv[1:] and __debug__
        params = [(1, 1), (2, 3), (3, 2), (4, 5), (5, 7), (6, 11)]
        report = {}
        for dense in [False, True]:
            for j, width in params:
                n = check(j, width, dense)
                label = "dense" if dense else "sparse"
                report[f"{label} j={j} D={width}"] = n
                sub.cache_clear()
                node.cache_clear()
        print(json.dumps(dict(late_programs="stub", checked_delays=report), indent=2))
