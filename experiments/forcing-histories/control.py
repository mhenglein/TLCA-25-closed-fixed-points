"""Structural and finite controls for forcing-histories, plus Lean stdin."""
from itertools import product
from pathlib import Path
import json
import runpy
import sys


def controls():
    root = Path(__file__).resolve().parents[2]
    ops = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
    app, lam, head, need, I, omega = (
        ops[k] for k in "app lam head need I omega".split())
    shift = ops["old"]["lift"]
    bits = (lam(2, 1), lam(2, 0))

    def pair(x, y):
        return lam(1, app(0, shift(x, 1), shift(y, 1)))

    def proj(k, t):
        return app(t, bits[k])

    # An opaque proxy in place of the classifier. Only checks pair structure.
    def layer(b, t):
        return pair(proj(0, t), pair(I, pair(bits[b], t)))

    def words(n):
        return product((0, 1), repeat=n)

    tested = 0
    for n in range(5):
        for w in words(n):
            for x in (0, omega, I, app(omega, I)):
                t = pair(x, omega)
                for bit in reversed(w):
                    t = layer(bit, t)
                first = head(proj(0, t), 3 * (n + 1))
                second = head(proj(1, t), 3)
                need(first == x, "first projection")
                # Compare the actual pair after reducing only its first field.
                left, right = t[0]
                t1 = ((app(0, head(left[1], 3 * n)), right),)
                need(layer(0, pair(x, second)) == layer(0, t1), "installation")
                tested += 1

    # Finite kernel links. Take connected components of an undirected graph
    # without adding any special decoding operation for the E tags.
    anchors, names, classes = {1, 3}, range(9), {}

    def b(i, y, tail):
        return "B", i, (y, tail)

    def e(j, y):
        return "E", j, y

    def link(x, y):
        joined = classes.get(x, {x}) | classes.get(y, {y})
        for v in joined:
            classes[v] = joined

    def block(x):
        return frozenset(classes.get(x, {x}))

    k = b(0, 1, None)
    for y, i, tail in product(anchors, range(2), (None, 0, 1)):
        link(k, b(i, y, tail))
    for j, y in product(range(10), names):
        if y < j:
            link(e(j, y), b(0, y, None))

    base = [b(i, y, t) for y, i, t in product(names, range(2), (None, 0, 1))]
    for p, q in product(base, repeat=2):
        want = p == q or (p[2][0] in anchors and q[2][0] in anchors)
        need((block(p) == block(q)) == want, "base kernel")
    for j, y in product(range(10), names):
        if y not in anchors:
            hits = [q for q in base if block(q) == block(e(j, y))]
            need(hits == ([b(0, y, None)] if y < j else []), "second letter")

    # Synthetic bounded computations for the initial 00 tree. Each row
    # states the time and bit of a possible halt. Check every prefix.
    rows = [(2, 0), (6, 1), (0, 1), (8, 0), (10, 0), (2, 1), (5, 1), (4, 1)]

    def valid(w):
        return not any(w[:2]) and all(
            len(w) - 2 < r or bit != v
            for bit, (r, v) in zip(w[2:], rows))

    widths = []
    for n in range(11):
        level = [w for w in words(n) if valid(w)]
        need(level and all(valid(w[:j]) for w in level for j in range(n)),
             "nonempty prefix-closed tree")
        widths.append(len(level))
    return {"kernel_pairs": len(base)**2, "projection_cases": tested,
            "simulated_widths": widths}


probe = r"""import FrontierResearch.Histories
namespace Prefix
variable {X Y : Type} (g : Bool → X → X) (A : X → Prop)

def word : List Bool → X → X
  | [], x => x
  | b::bs, x => g b (word bs x)

structure Free : Prop where
  stable : ∀ b x, ¬ A x → ¬ A (g b x)
  split : ∀ b c x y, ¬ A (g b x) → g b x = g c y → b = c ∧ x = y

theorem outside (d : Free g A) (w : List Bool) {x : X} (h : ¬ A x) :
    ¬ A (word g w x) := by
  induction w with
  | nil => exact h
  | cons b w ih => exact d.stable b _ ih

theorem peel (d : Free g A) {u v : List Bool} {x y : X}
    (ne : ¬ A x) (e : word g u x = word g v y) (h : u.length ≤ v.length) :
    ∃ r, v = u ++ r ∧ x = word g r y := by
  induction u generalizing v with
  | nil => exact ⟨v,rfl,e⟩
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have z := d.split b c _ _ (outside g A d (b::u) ne) e
      obtain ⟨r, rfl, f⟩ := ih z.2 (Nat.le_of_succ_le_succ h)
      exact ⟨r, by rw [z.1]; rfl, f⟩

theorem terminal (d : Free g A) {u v : List Bool} {x y : X}
    (ne : ¬ A x) (stop : ∀ b t, x ≠ g b t)
    (e : word g u x = word g v y) : v.length ≤ u.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨r, rfl, f⟩ := peel g A d ne e (Nat.le_of_not_ge h)
  cases r with
  | nil => simp at h
  | cons b r => exact stop b _ f

def it {Z : Type} (f : Z → Z) : Nat → Z → Z
  | 0, x => x
  | n+1, x => f (it f n x)

def allImages {Z : Type} (f : Z → Z) (z : Z) := ∀ n, ∃ t, it f n t = z

variable (L : X → Y) (W : Y → X) (F : Y → Y)
def lift (x : X) := W (F (L x))

theorem power (s : ∀ y, L (W y) = y) (n : Nat) (x : X) :
    it (lift L W F) (n+1) x = W (it F (n+1) (L x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [it, ih, lift, s]
    rfl

theorem transport (s : ∀ y, L (W y) = y) (x : X) :
    allImages (lift L W F) x ↔ ∃ y, allImages F y ∧ W y = x := by
  constructor
  · intro m
    refine ⟨L x, ?_, ?_⟩
    · intro n
      cases n with
      | zero => exact ⟨L x,rfl⟩
      | succ n =>
        obtain ⟨t, ht⟩ := m (n+1)
        rw [power L W F s] at ht
        exact ⟨L t, by rw [← ht, s]⟩
    · obtain ⟨t, ht⟩ := m 1
      rw [power L W F s] at ht
      rw [← ht, s]
  · rintro ⟨y,m,rfl⟩ n
    cases n with
    | zero => exact ⟨W y,rfl⟩
    | succ n =>
      obtain ⟨t,ht⟩ := m (n+1)
      exact ⟨W t, by rw [power L W F s, s, ht]⟩

theorem fixed (s : ∀ y, L (W y) = y) (x : X) :
    lift L W F x = x ↔ ∃ y, F y = y ∧ W y = x := by
  constructor
  · intro h
    unfold lift at h
    have a := congrArg L h
    rw [s] at a
    exact ⟨L x,a,by rw [← a, h]⟩
  · rintro ⟨y,hy,rfl⟩
    rw [lift,s,hy]

#print axioms Prefix.terminal
#print axioms Prefix.transport
#print axioms Prefix.fixed
end Prefix
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(probe)
    elif sys.argv[1:]:
        raise SystemExit("only --stdin is supported")
    else:
        print(json.dumps(controls(), sort_keys=True))
