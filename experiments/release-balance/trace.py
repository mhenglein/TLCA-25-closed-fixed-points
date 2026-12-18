"""Literal additive labels on old routes. No self-referential program is run."""
import json
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parents[1]
gate = runpy.run_path(str(root / "gate-intervals/trace.py"))
app, walk, labelled, I, at, redex, need, stats = (
    gate[k] for k in "app walk labelled I at redex need stats".split())
lam = gate["e"]["lam"]
D = runpy.run_path(str(root / "meeting-prefix/trace.py"))["D"]
t0 = (app(0, I),)


def succ(t):
    return (app(gate["lift"](t, 1), 0, I),)


def base(p, q, a, t):
    return app(q, p, q, a, t)


def stage(p, q, a, t, x, v):
    return app(p, p, q, a, t, app(a, x), v)


# Normal f, g with closed test payloads I. Only movement outside payloads
# is exercised. p q a t w v are 5 4 3 2 1 0 in f. In g, p q a t are 3 2 1 0.
f = lam(6, stage(5, 4, 3, 2, I,
                 app(app(5, 5, 4, 3, succ(2), 1, base(5, 4, 3, succ(2))), 0)))
g = lam(4, app(stage(3, 2, 1, succ(0), I, base(3, 2, 1, succ(0))),
               base(3, 2, 1, 0)))
G = base(f, g, 0, t0)
Y0 = (G,)


def layer(v):
    return app(stage(f, g, 0, succ(t0), I, base(f, g, 0, succ(t0))), v)


def layers(v, b):
    for _ in range(b):
        v = layer(v)
    return v


def call(b):
    nxt = (layers(app(2, 0), b),)
    term = lam(3, app(0, D, stage(f, g, 0, t0, app(2, 2, nxt), app(1, 0))))
    return app(term, term, Y0)


def start(t, mode):
    return t, {p: (0 if mode == 0 else 1 if mode == 1 else 1 + i % 7)
               for i, (p, _) in enumerate(walk(t))}


def move(obj, path):
    return labelled(*obj, path)[:2]


def restrict(obj, pos):
    t, weights = obj
    child = at(t, pos)
    return child, {p: weights[pos+p] for p, _ in walk(child)}


def spine(obj, count):
    for i in reversed(range(count)):
        obj = move(obj, (0,) * i)
    return obj


def table(b, mode, n, k):
    obj = start(call(b), mode)
    maximum = max(obj[1].values())
    rows = []
    tags = []
    for i in range(n + 1):
        obj = spine(obj, 2)
        tags.append(obj[1][(0, 0, 1, 0, 0, 1, 1, 0, 0)])
        H = restrict(obj, (0, 1))
        obj = restrict(H, (0, 1, 1))
        # Complete a front, pass the enclosing first child of the selected slot.
        front = spine(H, 6)
        need(at(front[0], (1, 0, 0, 1, 1)) == obj[0], "wrong slot")
        tail = restrict(front, (1, 1))
        # A second front changes the index from the left but not from the slot.
        need(restrict(spine(front, 6), (1, 1, 1)) == tail, "moving index")
        weights = []
        for j in range(1, k + 1):
            if redex(tail[0]):
                tail = move(tail, ())
            if tail[0] == G:
                need(j > b * i, "premature recursive G")
                tail = spine(tail, 4)
            else:
                need(j <= b * i, "L did not end in G")
            need(tail[0] == layer(tail[0][1]), "not L")
            cost = tail[1][()]
            if j <= b*i:
                need(cost <= 5*maximum + 1, "cached price")
            elif mode:
                need(cost >= j-b*i, "fresh price")
            weights.append(cost)
            tail = restrict(tail, (1,))
        rows.append(weights)
    need(len(set(tags)) == 1, "changed tag interior")
    return rows

def guarded(t, q, i=0):
    if isinstance(t, int):
        out = t
    elif len(t) == 1:
        out = (guarded(t[0], q, i+1),)
    else:
        out = app(i, guarded(t[0], q, i), guarded(t[1], q, i))
    for _ in range(q):
        out = app(i, out)
    return out


def decode(t, q):
    c = (guarded(t, q),)
    need(not any(redex(u) for _, u in walk(c)), "non-normal guard")
    obj = move(start(app(c, I), 0), ())

    def open_node(obj, ref, p):
        for _ in range(q):
            obj = move(obj, p)
        if isinstance(ref, int):
            return obj
        if len(ref) == 2:
            obj = move(obj, p+(0,))
        for j, child in enumerate(ref):
            obj = open_node(obj, child, p+(j,))
        return obj

    u, w = open_node(obj, t, ())
    need(t == u and min(w.values()) >= q, "unpaid node")
    return len(w)


def main():
    for term in (f, g, D):
        need(not any(redex(t) for _, t in walk(term)), "generator")
    need(spine(start(G, 1), 4)[0] == layer(G), "G block")
    dummy = table(1, 0, 0, 10)
    need(len(set(dummy[0][1:])) == 1, "zero control")
    rows = {str(b): table(b, 1, 4, 10) for b in (1, 2)}
    varied = table(3, 7, 3, 11)
    checks = [decode(t, j) for t in (I, app(I, D), app((app(0, 0),), app(I, I)))
              for j in (1, 3)]
    print(json.dumps(dict(unit=rows, zero=dummy[0], varying_last=varied[-1],
                          paid_nodes=sum(checks), contractions=dict(stats)), sort_keys=True))


LEAN = r"""import Std
namespace ReleaseBalance

theorem isolation {e k h : Nat} (high : 4 ≤ h)
    (cut : k + 1 + h ≤ max e (k+1) + 3) :
    k + 1 + h ≤ e + 3 := by omega

theorem strictExit {d e k h b : Nat} (high : 3 + b < h)
    (cost : e ≤ d + b + 1)
    (cut : d ≤ k → k + 1 + h ≤ max e (k+1) + 3) :
    k < d := by
  apply Nat.lt_of_not_ge
  intro hkd
  have result := isolation (show 4 ≤ h by omega) (cut hkd)
  omega

theorem noRun {S : Type} (cost : S → Nat) (P : S → Prop)
    (step : ∀ x, P x → ∃ y, P y ∧ cost y < cost x) :
    ∀ x, ¬ P x := by
  have aux : ∀ n, ∀ x, cost x < n → ¬ P x := by
    intro n
    induction n with
    | zero => exact fun x lt => False.elim (Nat.not_lt_zero _ lt)
    | succ n ih =>
      intro x hx hx'
      obtain ⟨y, hy, lt⟩ := step x hx'
      exact ih y (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hx)) hy
  exact fun x => aux _ x (Nat.lt_succ_self _)

theorem noMonotone (A W : Nat → Nat → Nat) (b c i : Nat)
    (speed : 1 ≤ b)
    (late : ∀ n k, 0 < k → k ≤ b * n → W n k ≤ c)
    (early : ∀ r n, ∃ k, 0 < k ∧ r < W n k)
    (forward : ∀ n k, 0 < k → A n k ≤ A (n+1) k)
    (upper : ∀ n k, 0 < k → A n k ≤ c * W (i+n) k)
    (lower : ∀ n k, 0 < k → W (i+n) k ≤ c * A n k) : False := by
  obtain ⟨k, pos, high⟩ := early (c * (c * c)) (i+0)
  have mono : ∀ j, A 0 k ≤ A j k := by
    intro j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => exact Nat.le_trans ih (forward j k pos)
  have far : k ≤ b * (i+k) :=
    Nat.le_trans (Nat.le_add_left k i) (by simpa using Nat.mul_le_mul_right (i+k) speed)
  exact Nat.not_le_of_gt high (Nat.le_trans (lower 0 k pos) (Nat.mul_le_mul_left c
    (Nat.le_trans (mono k) (Nat.le_trans (upper k k pos)
      (Nat.mul_le_mul_left c (late _ _ pos far))))))

theorem separate {a b c : Nat} (W V : Nat → Nat → Nat) (gap : a < b)
    (late : ∀ n, V (n+1) (b*(n+1)) ≤ c)
    (early : ∀ n, (b-a)*(n+1) ≤ W (n+1) (b*(n+1)))
    (transport : ∀ n k, W n k ≤ c * V n k) : False := by
  let n := c * c
  have large : n + 1 ≤ (b-a)*(n+1) := by
    simpa using Nat.mul_le_mul_right (n+1) (show 1 ≤ b-a by omega)
  exact Nat.not_succ_le_self n (Nat.le_trans large (Nat.le_trans (early n)
    (Nat.le_trans (transport _ _) (Nat.mul_le_mul_left c (late n)))))

#print axioms isolation
#print axioms strictExit
#print axioms noRun
#print axioms noMonotone
#print axioms separate
end ReleaseBalance
"""

if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(not sys.argv[1:], "unknown options")
        main()
