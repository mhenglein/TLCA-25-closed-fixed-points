import FrontierResearch.SlotDepth.Carry

/-! The head of a slot is visible under complementary masks.
Three pending arguments force literal W W in the unmasked term. -/
namespace FrontierResearch.SlotDepth.Arches
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {f : B → A} {a b c d m n p r u v : T A} {x y : A}

theorem same (z : T B) (l : Mask x m (ren f z)) (r : Mask y m (ren f z))
    (ne : x ≠ y) (fx : ∀ j, f j ≠ x) (fy : ∀ j, f j ≠ y) : m = ren f z := by
  induction m generalizing B with
  | var j =>
    have k : ¬ Head x (var j) := fun h => noFreshHead z fx (visibleHead h r ne)
    cases z with
    | lam | app => rw [ren] at l; cases l with | hide h => exact (k h).elim
    | var =>
      rw [ren] at l ⊢
      cases l with
      | hide h => exact (k h).elim
      | var => rfl
  | app a b ih jh =>
    have k : ¬ Head x (a ·ₗ b) := fun h => noFreshHead z fx (visibleHead h r ne)
    cases z with
    | var | lam =>
      rw [ren] at l r ⊢
      cases l with
      | hide h => exact (k h).elim
    | app s t =>
      rw [ren] at l r ⊢
      have q : ¬ Head y (a ·ₗ b) := fun h => noFreshHead (s ·ₗ t) fy (visibleHead h l ne.symm)
      cases l with
      | hide h => exact (k h).elim
      | app i j =>
        cases r with
        | hide h => exact (q h).elim
        | app k u => rw [ih s i k ne fx fy,jh t j u ne fx fy]
  | lam a ih =>
    cases z with
    | var | app => rw [ren] at l; cases l with | hide h => cases h
    | lam z =>
      rw [ren] at l r ⊢
      cases l with
      | hide h => cases h
      | lam k =>
        cases r with
        | hide h => cases h
        | lam i => rw [ih z k i (fun e => ne (Option.some.inj e)) (avoidSome fx) (avoidSome fy)]

theorem literal (l : Mask x m w) (r : Mask y m w) (ne : x ≠ y) : m = w :=
  same (f := Empty.elim) (w : Closed) l r ne (fun j => nomatch j) (fun j => nomatch j)

theorem noHead (s : Shape a b m) : ¬ Head x m := by
  intro h
  cases s with
  | raw => cases h with | app g => cases g with | app u => cases u with | app v => cases v
  | both => cases h with | app g => cases g with | app u => cases u
  | one => cases h with | app g => cases g
  | layer => cases h

theorem takeApp (l : Mask x m (a ·ₗ b)) (k : ¬ Head x m) :
    ∃ u v, m = u ·ₗ v ∧ Mask x u a ∧ Mask x v b := by
  cases l with
  | hide h => exact (k h).elim
  | app u v => exact ⟨_,_,rfl,u,v⟩

theorem giveApp (l : Mask x (a ·ₗ b) m) (k : ¬ Head x (a ·ₗ b)) :
    ∃ u v, m = u ·ₗ v ∧ Mask x a u ∧ Mask x b v := by
  cases l with
  | hide h => exact (k h).elim
  | app u v => exact ⟨_,_,rfl,u,v⟩

theorem raw (l : Mask x m (enc a b)) (r : Mask y m n) (ne : x ≠ y) (s : Shape c d n) :
    ∃ u v, m = enc u v := by
  have f : ¬ Head x m := fun h => noHead s (visibleHead h r ne)
  have g : ¬ Head y m := fun h => noHead (.raw a b) (visibleHead h l ne.symm)
  obtain ⟨_,v,rfl,l,_⟩ := takeApp l f
  obtain ⟨_,u,rfl,l,_⟩ := takeApp l (fun h => f (.app h))
  obtain ⟨_,_,rfl,i,j⟩ := takeApp l (fun h => f (.app (.app h)))
  obtain ⟨_,_,rfl,r,_⟩ := giveApp r g
  obtain ⟨_,_,rfl,r,_⟩ := giveApp r (fun h => g (.app h))
  obtain ⟨_,_,rfl,t,p⟩ := giveApp r (fun h => g (.app (.app h)))
  cases s
  rw [literal i t ne,literal j p ne]
  exact ⟨_,_,rfl⟩

end FrontierResearch.SlotDepth.Arches
