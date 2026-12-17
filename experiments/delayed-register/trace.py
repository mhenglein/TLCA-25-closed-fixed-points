"""No extra arguments in the stage. De Bruijn terms checked by fresh names."""
from collections import deque
import json
from pathlib import Path
from runpy import run_path
import sys

e = run_path(str(Path(__file__).resolve().parents[1] / "certified-histories/trace.py"))
(app, lam, lift, K, E, I, Q, h, pushes, need, at, head, normal, Z, succ) = (
    e[name] for name in "app lam lift K E I Q h pushes need at head normal Z0 succ".split()
)
totals = e["prev"]["counts"]
zero = E


def count(t):
    # Skip first I. Read one successor per further I. K stops.
    c = lam(3, app(0, K, K, I, app(2, 2, succ(1)), 1))
    return app(t, lam(1, app(0, c, c, zero)), K)


def nxt(t):
    return lam(1, app(lift(t, 1), 0, I))


def index(n):
    t = lam(1, app(0, I))
    for _ in range(n):
        t = nxt(t)
    return t


def field(p, q, x, j=0, child=None):
    p, q = lift(p, 1), lift(q, 1)

    def end(k):
        return app(q, p, q, 0, index(k))

    def stage(k, y, tail):
        return app(p, p, q, 0, index(k), app(0, lift(y, 1)), tail)

    tail = end(j)
    if child is not None:
        tail = app(stage(j+1, child, end(j+1)), tail)
    return (stage(j, x, tail),)


def gate(p, q):
    p, q = lift(p, 3), lift(q, 3)
    return lam(3, app(2, p, p, q, 0, index(0), app(0, app(2, Q, 1)),
                      app(2, q, p, q, 0, index(0))))


def anchor(p, q):
    return lam(2, field(lift(p, 2), lift(q, 2), app(1, 1, 0)))


def controller(p, q, k, u):
    # At t >= k test returns K. Negative k means always E.
    if k < 0:
        test = app(0, I, E)
    else:
        shift = lam(k+2, app(k+1, *reversed(range(k)), 0))
        test = app(count(0), shift, lam(k+1, k), *([E]*k), K)
    # m r t. test(t) success failure t
    nc = lam(2, app(count(2), lam(1, app(0, *([2]*u))), 0))
    success = lam(1, app(0, I, nc, K, app(0, I, h, h, 2), E))
    failure = lam(1, field(lift(p, 4), lift(q, 4), app(3, 3, 2, nxt(0))))
    return lam(3, app(test, success, failure, 0))


def generator(k, u):
    # p q a t w v
    m = controller(7, 6, k, u)
    op = lam(1, field(8, 7, 0))
    r = app(0, Z, Z, op, app(0, Q, gate(7, 6)))
    link = lam(2, app(0, m, m, r, 1))
    out = app(2, I, link, 2, I)
    st = nxt(2)
    child = app(5, 5, 4, 3, st, 1, app(4, 5, 4, 3, st))
    f = lam(6, app(5, 5, 4, 3, 2, app(3, out), app(child, 0)))
    # p q a t
    a = anchor(3, 2)
    b = nxt(0)
    back = app(3, 3, 2, 1, b, app(1, app(0, I, a, a, I)),
               app(2, 3, 2, 1, b))
    g = lam(4, app(back, app(2, 3, 2, 1, 0)))
    need(normal(f) and normal(g) and normal(gate(f, g)), "normal generator")
    return f, g


def reach(t, path, wanted, limit=350):
    for _ in range(limit):
        if at(t, path) == wanted:
            return t
        t = head(t, path, 1)
    raise AssertionError("trace exhausted")


def probe(k, u):
    p, q = generator(k, u)
    m = controller(p, q, k, u)
    a = anchor(p, q)
    s = app(a, a, I)
    op = lam(1, field(p, q, 0))
    d = gate(p, q)
    x = app(Q, d)
    z = app(Z, Z, op, x)
    need(head(s, (), 2) == field(p, q, s), "S")
    t = head(x, (), 3)
    front, back = (0, 0, 1, 1), (0, 1, 0, 0, 1, 1)
    for where in ((0,), front, (0, 1)):
        t = head(t, where, 1)
    need(t == field(p, q, x), "P")
    for j in range(3):
        y = app(m, m, z, index(j))
        left = head(field(p, q, s, j), (0,), 6)
        left = reach(left, front+(0,)*3, I)
        left = head(left, front, 4)
        left = reach(left, front+(0, 1), app(Z, Z, op, at(left, front+(0, 1, 1))))
        left = reach(left, front+(0, 1, 1), x)
        right = head(field(p, q, y, j), (0, 1), 4)
        right = reach(right, back, s)
        need(left == right == field(p, q, y, j, s), "link")
        totals["links"] += 1
        if j < k or k < 0:
            reach(y, (), field(p, q, app(m, m, z, index(j+1))))
            totals["failures"] += 1
        else:
            for l in range(j+2):
                expected = x
                for _ in range((j-l)*u):
                    expected = app(op, expected)
                reach(app(m, m, pushes(x, l*u, z), index(j)), (), expected)
                totals["reads"] += 1


def depth(k, u, limit):
    # Numbers after 'A' give the index and number of prepended entries.
    q = deque([(("T", 0), 0)])
    seen = set()
    while q:
        state, d = q.popleft()
        if state in seen:
            continue
        seen.add(state)
        kind, j = state[:2]
        if kind == "power" and j == 0:
            return d
        nxt_states = [("S", 0)] + [("A", m, 0) for m in range(limit+1)]
        if kind == "A" and j >= k:
            q.appendleft((("power", max(u*j-state[2], 0)), d))
            continue
        if kind == "T":
            nxt_states.append(("A", 0, u*j))
            if j < limit:
                nxt_states.append(("T", j+1))
        if kind == "A":
            nxt_states.append(("A", j+1, state[2]))
        if kind == "power":
            nxt_states.append(("power", j-1))
        q.extend((s, d+1) for s in nxt_states)
    raise AssertionError("no route")


LEAN = r"""import Std

namespace DelayedRegister

-- Direct path once the auxiliary has been taken.
theorem price (u k l : Nat) (hu : 3 ≤ u) (hk : 1 ≤ k) :
    let c := l + 1 + k + (u*k - u*l)
    2*k+1 ≤ c ∧ (c = 2*k+1 ↔ l = k) ∧ 2*k+1 < 1 + u*k := by
  have a := Nat.mul_le_mul_right k hu
  by_cases h : l < k
  · have b := Nat.mul_le_mul_right (k-l) hu
    rw [Nat.mul_sub u k l] at b
    omega
  · have b := Nat.mul_le_mul_left u (Nat.le_of_not_gt h)
    omega

-- A smaller comparison or an exit through a sufficiently high raw front.
theorem forwardBound (comparison : Nat → Nat → Nat → Prop)
    (step : ∀ i n b, comparison i n b →
      (∃ l, i+1 ≤ l ∧ l+2 ≤ b) ∨
      (∃ m d, m < n ∧ d ≤ b ∧ comparison (i+1) m d))
    (i n b : Nat) (p : comparison i n b) : i+3 ≤ b := by
  induction n using Nat.strongRecOn generalizing i b with
  | ind n ih =>
    rcases step i n b p with ⟨l,a,c⟩ | ⟨m,d,a,c,q⟩
    · omega
    · have := ih m a (i+1) d q
      omega

#print axioms price
#print axioms forwardBound
end DelayedRegister
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        for k in (-1, 1, 2):
            probe(k, 3)
        for k in range(1, 20):
            for u in range(3, 8):
                need(depth(k, u, 2*k+1) == 2*k+1, "shortest path")
                totals["graphs"] += 1
        print(json.dumps(totals, sort_keys=True, indent=2))
