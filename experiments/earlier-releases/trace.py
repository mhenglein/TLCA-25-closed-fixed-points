"""Replay the stage at a variable address, shifts and the two terminal reads."""
from pathlib import Path
from runpy import run_path
import json
import sys

env = run_path(str(Path(__file__).resolve().parents[1] / "certified-histories/trace.py"))
(app, lam, lift, K, E, I, Q, h, pair, pushes, need, at, head, normal, Z) = (
    env[key] for key in "app lam lift K E I Q h pair pushes need at head normal Z0".split()
)
counts = env["prev"]["counts"]
zero = K
const_i = lam(1, I)
slot = (0, 1, 1)
child = (1, 0)
reg = (0, 0, 0)
first, rest = (0, 0, 1), (0, 1)


def succ(n):
    return lam(2, app(0, lift(n, 2)))


def eq(t, k):
    # Scott comparison to a fixed, positive test address or never.
    if k < 0:
        return app(t, E, lam(1, E))
    if k == 0:
        return app(t, K, lam(1, E))
    return app(t, E, lam(1, eq(0, k-1)))


def tail(f, g, a, t):
    return app(g, f, g, a, t)


def stage(f, g, a, t, x, v):
    return app(f, f, g, a, t, app(a, x), v)


def field(f, g, x):
    f, g, t = lift(f, 1), lift(g, 1), succ(zero)
    return (stage(f, g, 0, t, lift(x, 1), tail(f, g, 0, t)),)


def gate(f, g):
    f, g, t = lift(f, 3), lift(g, 3), succ(zero)
    return lam(3, app(2, f, f, g, 0, t, app(0, app(2, Q, 1)), app(2, g, f, g, 0, t)))


def anchor(f, g):
    return lam(2, field(lift(f, 2), lift(g, 2), app(1, 1, 0)))


def controller(f, g, k, u):
    # y t. Gated read only at t = k+1. The sample program knows k.
    a = anchor(lift(f, 3), lift(g, 3))
    number = lam(2, app(0, *([1]*max(k*u, 0))))
    yes = lam(1, app(0, I, const_i, number, K, app(0, I, const_i, h, h, 2), E))
    no = lam(1, app(0, I, const_i, a, a, I))
    return lam(2, app(eq(0, k+1 if k >= 0 else -1), yes, no, 0))


def strict(t):
    delta = lam(2, app(0, I, lam(1, app(2, 2, 0))))
    return app(t, I, const_i, delta, delta, t)


def generator(k, u, opaque):
    m = controller(7, 6, k, u)
    op = lam(1, field(8, 7, 0))
    guard = app(7, lam(6, I), I, I, I, I, I) if opaque else 0
    y = app(guard, Z, Z, op, app(guard, Q, gate(7, 6)))
    link = lam(2, app(0, m, y, 1))
    v = app(strict(2) if opaque else app(2, I, const_i), link, 2, I)
    st = succ(2)
    nxt = app(5, 5, 4, 3, st, 1, tail(5, 4, 3, st))
    f = lam(6, stage(5, 4, 3, 2, v, app(nxt, 0)))
    a = anchor(3, 2)
    b = succ(0)
    back = stage(3, 2, 1, b, app(0, I, const_i, a, a, I), tail(3, 2, 1, b))
    g = lam(4, app(back, tail(3, 2, 1, 0)))
    need(all(normal(t) for t in (f, g, gate(f, g))), "normal generators")
    return f, g


def reach(t, p, target):
    for _ in range(300):
        if at(t, p) == target:
            return t
        t = head(t, p, 1)
    raise AssertionError("head budget")


def open_gate(t, p):
    t = head(t, p, 3)
    for site in ((0,), (0,)+slot, (0, 1)):
        t = head(t, p+site, 1)
    return t


def trial(k, u, opaque):
    f, g = generator(k, u, opaque)
    m = controller(f, g, k, u)
    p = app(Q, gate(f, g))
    a = anchor(f, g)
    s = app(a, a, I)
    op = lam(1, field(f, g, 0))
    z = app(Z, Z, op, p)
    need(open_gate(p, ()) == field(f, g, p), "literal gate")
    need(head(s, (), 2) == field(f, g, s), "anchor")

    t = 1 if opaque else succ(1)
    start = succ(zero) if opaque else zero
    base = lam(3, stage(f, g, 2, t, 0, tail(f, g, 2, t)))

    def update(r, y):
        nxt = app(lift(r, 3), 2, succ(1), 0)
        if opaque:
            link = lam(2, app(0, m, lift(y, 5), 1))
            value = app(strict(t), link, t, I)
        else:
            value = app(m, lift(y, 3), t)
        return lam(3, stage(f, g, 2, t, value, app(nxt, tail(f, g, 2, t))))

    # Leave the test alone under the free address.
    left = head(base, reg, 6)
    pos = reg+slot
    if opaque:
        # Do not evaluate the address. Work inside the link under t and i.
        arg = pos+(0, 0, 1, 0, 0, 0, 1)
        for site in ((0,)*4, (1, 0, 0)):
            left = reach(left, arg+site, I)
            left = head(left, arg+site[:-1], 1)
        need(at(left, arg) == z, "access under unopened guard")
    else:
        left = head(left, pos, 7)
        for site in ((0, 1), (0, 1, 1)):
            left = head(left, pos+site, 1)
    target = head(update(base, z), reg+child, 3)
    need(left == target, "open stage join")

    # An entire literal split using a closed tag.
    tag = lam(3, app(2, 1, 0, I))
    rec = app(4, 4, update(3, 2), pushes(p, u, 2), 1)
    worker = lam(5, app(3, 0, start, rec))

    def call(r, y):
        return app(worker, worker, r, y, tag)

    def prep(y, n):
        # W_n to W_{n+u} by exposing u further cells.
        for i in range(n, n+u):
            y = head(y, rest*i, 3)
            y = head(y, rest*(i+1)+(1,), 1)
        return y

    def shift(y, n):
        # J^u(W_n) to W_{n+u} by the other route.
        for i in range(n+u+1):
            where = rest*i + (first if i < n+u else (1,))
            for j in range(min(u, i)):
                y = open_gate(y, where + ((0,)+slot)*(max(0, i-u)+j))
        return y

    def power(n):
        x = p
        for _ in range(n):
            x = field(f, g, x)
        return x

    total = 2*k+1 if k > 0 else 2
    direct = current = base
    early = w = z
    widths = []
    for i in range(total+1):
        # Execute actual head steps of T at zero, inspect its fields.
        cur = head(call(current, w), (), 4)
        cur = head(cur, (0,), 3)
        site = (0,) + child*i + slot
        need(at(cur, site) == call(update(current, w), pushes(p, u, w)), "continuation")
        if i == total:
            break
        old = w
        w = prep(w, i*u)
        switched = shift(pushes(p, u, old), i*u)
        need(switched == w, "stream square")
        current = head(update(current, old), reg+child, 3)
        cur = head(cur, site+(0, 0, 1)+reg+child, 3)
        need(at(cur, site+(0, 0, 1)) == current, "inner stage")
        if i == 0:
            need(current == target and
                 at(cur, site+(0, 1)) == pushes(p, u, z), "inner stream")
            need(cur == field(f, g, call(current, pushes(p, u, z))), "first split")
        direct = head(update(direct, early), reg+child, 3)
        early = pushes(p, u, early)
        widths.append(i+1)

    raw = head(app(direct, 0, start, I), (), 3)
    for j in range(total):
        x = at(raw, child*j+slot)
        y = at(cur, (0,)+child*j+slot)
        if j == k:
            reach(x, (), p)
            reach(y, (), power(k*u))
        else:
            reach(x, (), s)
            reach(y, (), s)
    return dict(success=k, opaque=opaque, width=widths, direct=0 if k > 0 else None,
                transferred=k*u if k > 0 else None)


LEAN = r"""import Std

namespace EarlierReleases

-- s completed transfers at entry. At relative depth d the selected slot
-- was created at global time h, then moved k times before selection.
def depth (u k s d h : Nat) := d + 1 + (u*k - u*(h-s))

theorem lower (u k s d h : Nat) (hu : 5 ≤ u) (hk : 1 ≤ k)
    (eqn : s + d = h + k + 1) :
    2*k+2 ≤ depth u k s d h ∧
    (depth u k s d h = 2*k+2 → h = s + k ∧ d = 2*k+1) := by
  unfold depth
  by_cases lt : h-s < k
  · have cost : 5 * (k-(h-s)) ≤ u*k - u*(h-s) := by
      rw [← Nat.mul_sub]
      exact Nat.mul_le_mul_right _ hu
    omega
  · omega

theorem attain (u k s : Nat) : depth u k s (2*k+1) (s+k) = 2*k+2 := by
  simp [depth, Nat.add_assoc]

-- Follow the original choice instead of restarting the minimum.
theorem transfer (u k s : Nat) (hs : s ≤ 2*k+1) :
    depth u k s (2*k+1-s) k + s = 2*k+2 + u * min s k := by
  unfold depth
  have q : u*k - u*(k-s) = u * min s k := by
    rw [← Nat.mul_sub, show k-(k-s) = min s k by omega]
  omega

#print axioms lower
#print axioms attain
#print axioms transfer
end EarlierReleases
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        trials = [trial(k, 5, mode) for k, mode in [(-1, False), (1, False), (1, True)]]
        print(json.dumps(dict(trials=trials, steps=counts["beta"]), indent=2))
