"""Two inserted S's, cheap full binary trees, and prefix charges."""
from itertools import product
from math import comb
from pathlib import Path
import json
import runpy
import sys

old = runpy.run_path(str(Path(__file__).resolve().parents[1] / "release-balance/trace.py"))
(app, lam, walk, need, stats, move, restrict, spine, start, D, base, stage, I, t0,
 succ, at) = (old[k] for k in
              "app lam walk need stats move restrict spine start D base stage I t0 succ at".split())
lift = old["gate"]["lift"]
omega = old["gate"]["omega"]
t1 = (app(0, I, I),)


def B0(p, q, u):
    return (app(0, D, stage(lift(p, 1), lift(q, 1), 0, t0, lift(u, 1),
                            base(lift(p, 1), lift(q, 1), 0, t0))),)


def A(p, q):
    return lam(2, B0(lift(p, 2), lift(q, 2), app(1, 1, 0)))


def raw(p, q, t):
    # At free t this term is normal. For t = t0 the t I prefix gives I.
    return app(t, I, A(p, q), A(p, q), I)


# Only defaults, with literal normal generators.
f = lam(6, stage(5, 4, 3, 2, raw(5, 4, 2),
                 app(app(5, 5, 4, 3, succ(2), 1, base(5, 4, 3, succ(2))), 0)))
g = lam(4, app(stage(3, 2, 1, succ(0), raw(3, 2, 0), base(3, 2, 1, succ(0))),
               base(3, 2, 1, 0)))
S = app(A(f, g), A(f, g), I)


def C(x, y):
    z = stage(f, g, 0, t1, lift(y, 1), base(f, g, 0, t1))
    return (app(0, D, stage(f, g, 0, t0, lift(x, 1), app(z, base(f, g, 0, t0)))),)


R = lam(3, C(app(2, 2, C(1, 1), 0), 1))
oldpos = (0, 1, 0, 1, 1)
backpos = (0, 1, 1, 0, 0, 1, 1)
read = (0, 0, 1, 0, 0, 1, 1, 0, 0)


def back(obj):
    body = spine(obj, 2)
    need(body[0] == B0(f, g, S), "S step")
    # Four steps in the original G, then normalize the two child indices.
    p = (0, 1, 1)
    for i in reversed(range(4)):
        body = move(body, p+(0,)*i)
    for z in (p+(0, 0, 0, 1), p+(0, 1, 1)):
        need(at(body[0], z) == succ(t0), "child numeral")
        body = move(body, z+(0, 0))
    need(at(body[0], backpos) == raw(f, g, t0), "wrong raw")
    for i in (3, 3, 2):
        body = move(body, backpos+(0,)*i)
    need(body[0] == C(S, S), "back release")
    return body


def complete(obj, k, maximum):
    if k == 0:
        need(obj[0] == S, "missing S")
        field = spine(obj, 2)
        need(field[1][read] <= maximum, "leaf interior")
        return [field[1][read]]
    u, v = restrict(obj, oldpos), restrict(obj, backpos)
    need(obj[0] == C(u[0], v[0]), "branch shape")
    need(obj[1][read] <= maximum, "tree interior")
    return complete(u, k-1, maximum)+complete(v, k-1, maximum)


def trial(h, mode, depth):
    y = S
    obj = start(app(R, R, y, h), mode)
    maximum = max(obj[1].values())
    result = []
    for k in range(depth+1):
        field = spine(obj, 3)
        y2 = C(y, y)
        need(field[0] == C(app(R, R, y2, h), y), "X opening")
        need(field[1][read] <= maximum, "route interior")
        leaves = complete(restrict(field, backpos), k, maximum)
        need(len(leaves) == 2**k, "binary count")
        result.append([len(leaves), min(leaves), max(leaves)])
        obj, y = restrict(field, oldpos), y2
    return result


def policies():
    count = 0
    for n in range(1, 5):
        # A policy names one of the two children separately at each fork.
        for policy in product(range(2), repeat=2**n-1):
            costs = [0]
            for i, choice in enumerate(policy):
                costs.extend([costs[i]+choice, costs[i]+1-choice])
            leaves = costs[2**n-1:]
            need([leaves.count(k) for k in range(n+1)] ==
                 [comb(n, k) for k in range(n+1)], "prefix alternatives")
            count += 1
    return count


if __name__ == "__main__" and not sys.argv[1:]:
    need(not any(old["redex"](u) for t in (D, f, g) for _, u in walk(t)), "not normal")
    back(start(S, 1))
    print(json.dumps(dict(unit=trial(I, 1, 4), varying=trial(omega, 2, 4),
                          beta=stats["steps"], policies=policies()), sort_keys=True))

LEAN = r"""
import Std
namespace BranchPrice
variable {A : Type} (same : Nat → A → A → Prop)
-- The two subfamilies can use any two different next choices.
inductive Full : Nat → Nat → (A → Prop) → Prop where
  | leaf {d} {u : A → Prop} (r : A) : u r → Full d 0 u
  | fork {d k} {u l r : A → Prop} : (∀ x, l x → u x) → (∀ x, r x → u x) →
      (∀ x y, l x → r y → same d x y ∧ ¬ same (d+1) x y) →
      Full (d+1) k l → Full (d+1) k r → Full d (k+1) u

variable {same} (spent : Nat → A → Nat)
theorem force
    (apart : ∀ d x y, same d x y → ¬ same (d+1) x y →
      spent d x < spent (d+1) x ∨ spent d y < spent (d+1) y)
    {d k u} (tree : Full same d k u) :
    ∃ x, u x ∧ spent d x + k ≤ spent (d+k) x := by
  induction tree with
  | leaf x hx => exact ⟨x, hx, by simp⟩
  | @fork d k u l r subl subr diff _ _ ih il =>
    obtain ⟨x,hx,ex⟩ := ih
    obtain ⟨y,hy,ey⟩ := il
    obtain ⟨a,b⟩ := diff x y hx hy
    rcases apart d x y a b with h|h
    · exact ⟨x, subl x hx, by rw [show d+(k+1) = d+1+k by omega]; omega⟩
    · exact ⟨y, subr y hy, by rw [show d+(k+1) = d+1+k by omega]; omega⟩

theorem unbounded
    (apart : ∀ d x y, same d x y → ¬ same (d+1) x y →
      spent d x < spent (d+1) x ∨ spent d y < spent (d+1) y)
    {ok : A → Prop} (trees : ∀ k, ∃ d, Full same d k ok) (C : Nat) :
    ∃ x n, ok x ∧ C < spent n x := by
  obtain ⟨d,t⟩ := trees (C+1)
  obtain ⟨x,hx,c⟩ := force spent apart t
  exact ⟨x,d+(C+1),hx,by omega⟩

#print axioms force
#print axioms unbounded
end BranchPrice
"""

if __name__ == "__main__" and sys.argv[1:]:
    need(sys.argv[1:] == ["--stdin"], "arguments")
    print(LEAN, end="")
