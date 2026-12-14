import FrontierResearch.SlotReturns.Cancel

/-! A countably branching family with no way back by maps preserving the data, under quietness. -/
namespace FrontierResearch.SlotReturns.Branches
open T Factor Projection Slots SwapLabels Program Perturb Fiber Selector Reset
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr project)
variable {t a b : Closed} {f g : Closed → Closed}

def Preserves (C : Closed) (f : Closed → Closed) := ∀ X, InRange C X → InRange C (f X)

def node (C R : Closed) (i : Nat) (X : Closed) :=
  source C (side C (witness i) X (R ·ₗ X))

theorem sourceMap (C : Closed) (m : Maps f) : Maps fun X => source C (f X) :=
  fun _ v => Program.apply (lit (Slots.w ·ₗ Slots.w ·ₗ alpha C)) (m _ v)

theorem nodeMap (C R : Closed) (i : Nat) : Maps (node C R i) :=
  sourceMap (f := fun X => side C (witness i) X (R ·ₗ X)) C fun _ v =>
    tag C (Program.pair (lit _) v) (Program.pair (lit _) (Program.apply (lit _) v))

theorem diagonal (r : Realizes n C) (d : Retracts C R) (a : InRange C X) :
    Beta (node C R i X) (anchor C) :=
  encCongr .refl (Reset.same r (boxCongr .refl (d.2 _ a).symm) .refl)

theorem off (d : Retracts C R) (a : ¬ InRange C X) (i : Nat) :
    ¬ Beta (box (witness i) X) (box (witness i) (R ·ₗ X)) :=
  fun h => a ((d.1 _).transport (project h).2)

theorem outside (r : Realizes n C) (d : Retracts C R) (a : ¬ InRange C X) :
    ¬ InRange C (node C R i X) := by
  intro h
  have e := (Cancel.dataIff r).mp h
  rcases Reset.reflect r e (off d a i) with b|b <;> exact off d a i (b.1.trans b.2.symm)

theorem separate (r : Realizes n C) (d : Retracts C R) (a : ¬ InRange C X)
    (e : Beta (node C R i X) (node C R j Y)) : i = j ∧ Beta X Y := by
  rcases Reset.reflect r (recover e).2 (off d a i) with b|b
  · exact ⟨witnessDistinct _ _ (project b.1).1,(project b.1).2⟩
  exact (a ((d.1 Y).transport (project b.1).2)).elim

theorem noBack (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (node C R i X)) (m : Maps f) (p : Preserves C f)
    (e : Beta (f (node C R i X)) X) : InRange C X := by
  let a := fun Y => box (witness i) (R ·ₗ f Y)
  let b := fun Y => box (witness i) (f Y)
  have y : Maps a := fun _ v => Program.pair (lit _) (Program.apply (lit _) (m _ v))
  have z : Maps b := fun _ v => Program.pair (lit _) (m _ v)
  have l : Beta (node C R i X) (anchor C) :=
    encCongr .refl (selector r d u s y z (fun Y v => boxCongr .refl (d.2 _ (p _ v)))
      (.app .refl (boxCongr (boxCongr .refl e) (boxCongr .refl (.app .refl e)))))
  exact (p _ ((onRange _ _ _).transport l)).transport e.symm

theorem preserves (r : Realizes n C) (d : Retracts C R) (i : Nat) :
    Preserves C (node C R i) :=
  fun _ h => (onRange _ _ _).transport (diagonal r d h)

open Injective (it Periodic)

theorem periods (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : ∀ X, Quiet C (node C R i X)) (m : Maps f) (p : Preserves C f)
    (v : ∀ X, Beta (F ·ₗ X) (f (node C R i X))) :
    Periodic F X ↔ Beta X (f (anchor C)) := by
  have step (X) (e : InRange C X) : Beta (F ·ₗ X) (f (anchor C)) :=
    (v X).trans (respects m (diagonal r d e))
  have fix : Beta (F ·ₗ f (anchor C)) (f (anchor C)) :=
    step _ (p _ (onRange _ _ _))
  have each (k X) (e : InRange C X) : Beta (it F (k+1) X) (f (anchor C)) := by
    induction k with
    | zero => exact step _ e
    | succ k ih => exact (Beta.app .refl ih).trans fix
  constructor
  · rintro ⟨k,h⟩
    have loop (k) : Maps (fun Y => it F k (f Y)) ∧ Preserves C (fun Y => it F k (f Y)) := by
      induction k with
      | zero => exact ⟨m,p⟩
      | succ k ih =>
        exact ⟨fun _ e => Program.apply (lit _) (ih.1 _ e),fun Y w =>
          (p _ (onRange _ _ _)).transport (step _ (ih.2 Y w))⟩
    have rot (k) : Beta (it F k (f (node C R i X))) (it F (k+1) X) := by
      induction k with
      | zero => exact (v _).symm
      | succ k ih => exact .app .refl ih
    have x := noBack r d u (s X) (loop k).1 (loop k).2 ((rot k).trans h)
    exact h.symm.trans (each k X x)
  · exact fun e => ⟨0,(Beta.app .refl e).trans (fix.trans e.symm)⟩

theorem implement (C R : Closed) (i : Nat) (m : Maps f) :
    ∃ F : Closed, ∀ X, Beta (F ·ₗ X) (f (node C R i X)) := by
  obtain ⟨M,h⟩ := m _ (nodeMap C R i _ input)
  exact ⟨feed (lam M) ·ₗ ident,fun X => (feedAt _ _ _).trans (Beta.root.trans (h _ _))⟩

end FrontierResearch.SlotReturns.Branches
