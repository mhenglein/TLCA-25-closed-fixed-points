import FrontierResearch.FixedTraces.Bridge

/-! A term family of implementations with one common action on closed
    arguments. Two instances supply the templates in Bridge.split. -/
namespace FrontierResearch.FixedTraces.Variation
open T Stages Bohm Bridge Family Shell
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {c : Data} {k : Nat} {flip : Bool} {u v : T A}

def impl (c : Data) (k : Nat) (flip : Bool) (t : T A) : T A :=
  lam (K c k flip (var none) (Tag.z c (ren some t ·ₗ var none)))

theorem congrK (c : Data) (k : Nat) (flip : Bool) (x : T A) (h : Beta u v) :
    Beta (K c k flip x u) (K c k flip x v) := by
  have b : ∀ y, Beta (plug u y) (plug v y) := by
    intro y
    cases y with
    | none => exact h
    | some => exact .refl
  have q := betaSub b (K c k flip (ren some x) (var none))
  rw [subK,subK,cancel,cancel] at q
  exact q

theorem subImpl (c : Data) (k : Nat) (flip : Bool) (t : T A) (s : A → T B) :
    sub s (impl c k flip t) = impl c k flip (sub s t) := by
  rw [impl,sub,subK,Tag.zSub,sub,sub,BohmSeed.shift]
  rfl

theorem go (c : Data) (k : Nat) (flip : Bool) (t x : T A) :
    Beta (impl c k flip t ·ₗ x) (K c k flip x (Tag.z c (t ·ₗ x))) := by
  unfold impl
  apply Beta.trans Beta.root
  rw [subK,Tag.zSub,sub,sub,cancel]
  exact .refl

theorem sameOn (h : Common c k flip) (t : Closed) :
    Agrees (impl c k flip t) (classifier c) := by
  intro x
  have a := Shell.supply c k flip x
  have b := Put.supply (lam (body c)) x
  rw [outL,closedSelf] at b
  suffices f : Beta (Tag.z c (t ·ₗ x)) (if flip then Stage.twice c k else Stage.entry c k) from
    (go c k flip t x).trans ((congrK _ _ _ _ f).trans (a.sound.symm.trans b.sound.symm))
  have u (m : Closed) : (Stage.liftClosed m : Closed) = m := closedSelf m
  simpa only [Stage.twice,Stage.entry,Select.indexLift,u,
    closedSelf,twice,entry] using h (t ·ₗ x)

theorem constant (h : Common c k flip) :
    Beta (impl c k flip (const ident)) (classifier c) := by
  have i : Beta (ren some (const ident) ·ₗ (var none : Body)) (closedIn ident) := .root
  have j : Beta (Tag.z c (ren some (const ident) ·ₗ (var none : Body)))
      (if flip then Stage.twice c k else Stage.entry c k) := by
    apply Beta.trans (Beta.app Beta.refl i)
    have e := Demand.inst (fun x : Empty => var (Empty.elim x : Option Empty)) (h ident)
    rw [Tag.zSub,← BohmSeed.renAsSub,← BohmSeed.renAsSub] at e
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte,Stage.entry,Stage.twice,
      Select.indexLift] <;> exact e
  have a := Shell.supply c k flip (var none : Body)
  have u : L c (var none : Body) = lam (body c) := by
    have p : Put.arg (var none : Body) = var := by
      funext x
      cases x with
      | none => rfl
      | some u => cases u
    rw [← outL,Put.out,p,subId]
  rw [u] at a
  exact .lam ((congrK _ _ _ _ j).trans a.sound.symm)

theorem self (c : Data) (k : Nat) (flip : Bool) :
    Beta (impl c k flip ident) (Shorten.fn (alt c k flip)) :=
  .lam (congrK c k flip (var none) (.app .refl
    (show Beta (ren some ident ·ₗ (var none : Body)) (var none) from .root)))

theorem traces (h : Common c k flip) : Traces c (alt c k flip) :=
  ⟨impl c k flip (var none), const ident, ident,
    by rw [subImpl]; exact constant h,
    by rw [subImpl]; exact self c k flip,
    fun _ => by rw [subImpl]; exact sameOn h _⟩

end FrontierResearch.FixedTraces.Variation
