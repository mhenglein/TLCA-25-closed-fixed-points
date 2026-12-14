import FrontierResearch.BareSeed.Marks

/-! Above an initial bound, all large counters come from copies of
one argument, provided the argument stays the same after erasing counters. -/
namespace FrontierResearch.BareSeed.Origin
open Marks Marks.M
set_option autoImplicit false
variable {A B : Type} {m k : Nat}

def records {A : Type} (m : Nat) (q : T A) : M A → Prop
  | var _ => True
  | app u v => records m q u ∧ records m q v
  | lam n b => (n ≤ m ∨ plain (lam n b) = q) ∧ records m (ren some q) b

theorem start (q : T A) {u : M A} (h : peak u ≤ m) : records m q u := by
  induction u with
  | var => trivial
  | app _ _ ih jh =>
    rw [peak, Nat.max_le] at h
    exact ⟨ih _ h.1, jh _ h.2⟩
  | lam _ _ ih =>
    rw [peak, Nat.max_le] at h
    exact ⟨.inl h.1, ih _ h.2⟩

theorem shift (r : A → B) {u : M A} {q : T A} (h : records m q u) :
    records m (ren r q) (rename r u) := by
  induction u generalizing B with
  | var => trivial
  | app _ _ ih jh => exact ⟨ih _ h.1, jh _ h.2⟩
  | lam n t ih =>
    rw [records] at h
    have a := ih (Option.map r) h.2
    rw [renRen] at a
    rw [rename, records, renRen]
    refine ⟨?_,a⟩
    rcases h.1 with e|e
    · exact .inl e
    · exact .inr ((eraseRen r (lam n t)).trans (congrArg (ren r) e))

theorem exchange (s : A → M B) (q : T A) :
    sub (fun x => plain (lift s x)) (ren some q) =
      ren some (sub (fun x => plain (s x)) q) := by
  rw [eraseLift, subRen, renSub]
  rfl

theorem copy (s : A → M B) {u : M A} {q : T A} (h : records m q u)
    (a : ∀ x, records m (sub (fun x => plain (s x)) q) (s x)) :
    records m (sub (fun x => plain (s x)) q) (fill s u) := by
  induction u generalizing B with
  | var x => exact a x
  | app _ _ ih jh => exact ⟨ih _ h.1 a, jh _ h.2 a⟩
  | lam n t ih =>
    rw [records] at h
    have z : ∀ x, records m (sub (fun y => plain (lift s y)) (ren some q))
          (lift s x) := by
      intro x
      rw [exchange]
      cases x with
      | none => trivial
      | some v => exact shift some (a v)
    have b := ih _ h.2 z
    rw [exchange] at b
    refine ⟨?_,b⟩
    rcases h.1 with e|e
    · exact .inl e
    · exact .inr ((eraseFill s (lam n t)).trans (congrArg (sub _) e))

theorem step {q : T A} {t : M (Option A)} {u : M A} (h : records m (ren some q) t)
    (e : plain u = q) (d : records m q u) : records m q (fill (slot u) t) := by
  have a : sub (fun x => plain (slot u x)) (ren some q) = q := by
    rw [subRen]
    exact subId q
  have b : ∀ x, records m (sub (fun y => plain (slot u y)) (ren some q)) (slot u x) := by
    intro x
    rw [a]
    cases x with
    | some => trivial
    | none =>
      cases u with
      | var => trivial
      | app => exact d
      | lam => exact ⟨.inr e,d.2⟩
  have c := copy _ h b
  rw [a] at c
  exact c

end FrontierResearch.BareSeed.Origin
