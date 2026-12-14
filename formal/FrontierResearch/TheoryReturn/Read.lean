import FrontierResearch.TheoryReturn.Path

/-! Reading clear terms and literal tags through a chain. -/
namespace FrontierResearch.TheoryReturn.Read
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Edge Transport Path
local infixl:70 " ·ₗ " => T.app

open Injective (box)
open PairedReturn.Read (Clear clearHead clearNoLam boxClear boxRed)
variable {g : Frame} {k : Nat} {A : Type} {m n p q a b c d : T A} {X Y U V : Closed}

theorem next (e : Clear m) (t : Step g m n) : Clear n := by
  intro _ _ h
  obtain ⟨_,_,l,_⟩ := carry h t.symm
  exact e l

theorem apps (h : Chain g k (m ·ₗ n) q) (e : Clear (m ·ₗ n)) :
    ∃ u v, q = u ·ₗ v ∧ Chain g k m u ∧ Chain g k n v := by
  generalize a : m ·ₗ n = z at h
  induction h generalizing m n with
  | nil => exact ⟨_,_,a.symm,.nil,.nil⟩
  | cons t _ ih =>
    subst a
    obtain ⟨_,_,rfl,l,r⟩ := clearParts t e
    obtain ⟨_,_,rfl,i,j⟩ := ih (next e t) rfl
    exact ⟨_,_,rfl,.cons l i,.cons r j⟩

theorem parts (h : Chain g k (m ·ₗ n) (p ·ₗ q)) (e : Clear (m ·ₗ n)) :
    Chain g k m p ∧ Chain g k n q := by
  obtain ⟨_,_,eq,u,v⟩ := apps h e
  cases eq
  exact ⟨u,v⟩

theorem lambdas {s : T (Option A)} (h : Chain g k (lam s) q) (e : Clear (lam s)) :
    ∃ u, q = lam u ∧ Chain g k s u := by
  generalize a : lam s = z at h
  induction h generalizing s with
  | nil => exact ⟨_,a.symm,.nil⟩
  | cons t _ ih =>
    subst a
    obtain ⟨_,rfl,l⟩ := clearLam t e
    obtain ⟨_,rfl,i⟩ := ih (next e t) rfl
    exact ⟨_,rfl,.cons l i⟩

theorem bodies {s t : T (Option A)} (h : Chain g k (lam s) (lam t)) (e : Clear (lam s)) :
    Chain g k s t := by
  obtain ⟨_,eq,u⟩ := lambdas h e
  cases eq
  exact u

theorem impossible {s : T (Option A)} (h : Chain g k (lam s) (p ·ₗ q)) (e : Clear (lam s)) : False := by
  obtain ⟨_,eq,_⟩ := lambdas h e
  cases eq

theorem noHead {s : T (Option A)} (h : Chain g k m (lam s))
    (e : ∀ v, ¬ Red m (lam v)) : False := by
  have a : Clear m := clearNoLam e
  have b : Clear (lam s) := by
    intro _ _ v
    generalize l : lam s = y at h v
    clear l e
    induction h with
    | nil => exact a v
    | cons t _ ih => exact ih (next a t) v
  obtain ⟨_,rfl,_⟩ := lambdas h.symm b
  exact e _ .refl

theorem same (h : Chain g k m n) (r : normal m = true) : m = n := by
  induction h with
  | nil => rfl
  | cons t _ ih =>
    cases t.same r
    exact ih r

theorem witnessMeet {i : Nat} (h : Meet g k (witness i) X) : Beta X (witness i) := by
  obtain ⟨_,_,l,r,g⟩ := h
  have n : normal (witness i) = true := BohmSeed.tagNormal i
  have t : Rigid (witness i) := normalRigid n
  cases t.eq l
  cases same g n
  exact r.sound

theorem boxParts (h : Chain g k (box a b) (box c d)) : Chain g k a c ∧ Chain g k b d := by
  have s := bodies h (boxClear _ _)
  obtain ⟨k,t⟩ := parts s (by intro x y l; cases l)
  exact ⟨(parts k (clearHead _ _)).2.cancelShift,t.cancelShift⟩

theorem boxMeet (h : Meet g k (box X Y) (box U V)) : Meet g k X U ∧ Meet g k Y V := by
  obtain ⟨_,_,l,r,g⟩ := h
  obtain ⟨_,_,rfl,i,j⟩ := boxRed l
  obtain ⟨_,_,rfl,s,t⟩ := boxRed r
  exact ⟨⟨_,_,i,s,(boxParts g).1⟩,⟨_,_,j,t,(boxParts g).2⟩⟩

theorem visible {f u m n : Body}
    (h : Chain g k (f ·ₗ (Stages.a ·ₗ m)) (u ·ₗ (Stages.a ·ₗ n))) : Chain g k m n := by
  generalize eq : f ·ₗ (Stages.a ·ₗ m) = x at h
  generalize ey : u ·ₗ (Stages.a ·ₗ n) = y at h
  induction h generalizing f m with
  | nil => cases eq.trans ey.symm; exact .nil
  | cons t _ ih =>
    subst eq
    cases t with
    | mark l _ d =>
      obtain ⟨_,e⟩ := d.reverse.first
      cases l <;> exact e.notHead.elim
    | ap _ j =>
      obtain ⟨_,_,rfl,v,w⟩ := clearParts j (clearHead _ _)
      cases varSame v
      exact .cons w (ih rfl ey)

end FrontierResearch.TheoryReturn.Read
