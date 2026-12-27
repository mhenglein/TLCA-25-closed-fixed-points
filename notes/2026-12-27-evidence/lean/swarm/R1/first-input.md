# first-input.lean

Historical Lean input for swarm/R1. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace R1
set_option autoImplicit false
variable {A G : Type}

-- An activation is represented by its latest lookup, of its earliest push.
structure Data (A G : Type) where
  group : A → G
  time : A → Nat
  block : Nat → Nat
  q : G → Nat
  r : G → Nat
  s : A → Nat → Int

namespace Data
variable (d : Data A G)
def useBlock (a : A) := d.block (d.time a)
def birth (P : G) := d.block (d.q P)
def diff (a : A) (Q : G) := d.s a (d.r Q) - d.s a (d.q Q)
def edge (a : A) (Q : G) := d.useBlock a = d.birth Q ∧
  d.s a (d.q Q) = 0 ∧ d.s a (d.r Q) = 1

inductive Path : A → G → Prop where
  | one {a Q} : d.edge a Q → Path a Q
  | cons {a b Q} : d.edge a (d.group b) → Path b Q → Path a Q

structure Laws : Prop where
  bits : ∀ a t, d.s a t = 0 ∨ d.s a t = 1
  external : ∀ a, d.birth (d.group a) < d.useBlock a
  order : ∀ i j, i < j → d.block i ≤ d.block j
  right : ∀ Q i, i < d.r Q → d.block i ≤ d.birth Q
  future : ∀ a t, t ≤ d.time a → d.s a t = 0
  afterQ : ∀ Q, d.q Q ≤ d.r Q
  sign : ∀ a Q, d.useBlock a = d.birth Q → 0 ≤ d.diff a Q
  -- Subtract (7) at the cuts, expanding each recipient over its activations.
  pay : ∀ a Q, d.useBlock a < d.birth Q → ∃ xs : List A,
    (∀ b ∈ xs, d.edge a (d.group b)) ∧
    d.diff a Q + (xs.map (fun b => d.diff b Q)).sum = 0
  -- A crossing of q(P) selected with P strictly encloses its first transfer.
  nest : ∀ a c t, d.s a t = 1 → d.s c t = 1 →
    d.q (d.group c) < d.q (d.group a) → d.q (d.group a) ≤ d.time c →
    d.time a < d.time c
  force : ∀ a c t, d.s a t = 1 → d.s c t = 1 → d.time a < d.time c →
    d.q (d.group c) < d.time a → ∀ u, d.s c u ≤ d.s a u

theorem witness (f : A → Int) (xs : List A) (h : (xs.map f).sum ≠ 0) :
    ∃ b ∈ xs, f b ≠ 0 := by
  induction xs with
  | nil => simp at h
  | cons b ys ih =>
    by_cases e : f b = 0
    · simp [e] at h
      obtain ⟨c,m,v⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ m, v⟩
    · exact ⟨b, by simp, e⟩

theorem detect (L : d.Laws) (a : A) (Q : G) (h : d.diff a Q ≠ 0) :
    d.Path a Q := by
  by_cases earlier : d.useBlock a < d.birth Q
  · obtain ⟨xs,es,tot⟩ := L.pay a Q earlier
    obtain ⟨b,m,v⟩ := witness (fun b => d.diff b Q) xs (by omega)
    have e := es b m
    have progress : d.useBlock a < d.useBlock b := e.1 ▸ L.external b
    exact .cons e (detect L b Q v)
  have bound : d.useBlock a ≤ d.birth Q := by
    by_cases lt : d.time a < d.r Q
    · exact L.right Q _ lt
    have z := L.future a (d.r Q) (by omega)
    have w := L.future a (d.q Q) (by have := L.afterQ Q; omega)
    unfold diff at h
    omega
  have eq := Nat.le_antisymm bound (Nat.le_of_not_gt earlier)
  have pos := L.sign a Q eq
  have x := L.bits a (d.q Q)
  have y := L.bits a (d.r Q)
  unfold diff at h pos
  exact .one ⟨eq, by omega, by omega⟩
termination_by d.birth Q - d.useBlock a
decreasing_by omega

theorem extend {a c : A} {Q : G} (p : d.Path a (d.group c)) (e : d.edge c Q) :
    d.Path a Q := by
  generalize he : d.group c = B at p
  induction p with
  | one u => subst B; exact .cons u (.one e)
  | cons u _ ih => exact .cons u (ih he)

-- xs contains the actual crossing activations at r(Q), one per moving group.
theorem inheritLoss (L : d.Laws) (a b : A) (Q : G) (e : d.edge a Q)
    (start : d.s b (d.q (d.group a)) = 1)
    (xs : List A)
    (cross : ∀ c ∈ xs, d.s c (d.r Q) = 1 ∧
      d.q (d.group c) < d.q (d.group a) ∧ d.q (d.group a) ≤ d.time c)
    (balance : d.s b (d.q (d.group a)) - d.s b (d.r Q) =
      (xs.map (fun c => d.diff b (d.group c))).sum) :
    d.s b (d.q Q) = 1 ∨ d.Path b Q := by
  by_cases h : d.diff b Q = 0
  · by_cases kept : d.s b (d.q Q) = 1
    · exact .inl kept
    right
    unfold diff at h
    obtain ⟨c,m,v⟩ := witness (fun c => d.diff b (d.group c)) xs (by omega)
    obtain ⟨s,p,w⟩ := cross c m
    obtain ⟨eq,z,y⟩ := e
    have lt := L.nest a c _ y s p w
    have lo : d.useBlock a ≤ d.useBlock c := L.order _ _ lt
    have hi : d.useBlock c ≤ d.birth Q := L.right Q _ (by
      by_contra hn
      have := L.future c (d.r Q) (Nat.le_of_not_gt hn)
      omega)
    have pa : d.q (d.group a) < d.time a := by
      by_contra hn
      have := L.order _ _ (Nat.lt_of_le_of_lt (Nat.le_of_not_gt hn) lt)
      have ex := L.external a
      unfold birth useBlock at ex
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hn) with u | u
      · rw [u] at ex; omega
      · have := L.order _ _ u; omega
    have le := L.force a c _ y s lt (Nat.lt_trans p pa) (d.q Q)
    have bit := L.bits c (d.q Q)
    exact d.extend (d.detect L b _ v) ⟨by omega, by omega, s⟩
  · exact .inr (d.detect L b Q h)
#print axioms detect
#print axioms inheritLoss
end Data
end R1

```
