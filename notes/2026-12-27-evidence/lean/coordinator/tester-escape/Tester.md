# Tester.lean

Historical Lean input for coordinator/tester-escape. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.OpenLabels.Fill
import FrontierResearch.FiniteIterates
import FrontierResearch.Projection
/- Can tying the key to Q of the actual input still give fixed terms?
   Can a nonconstant Q lose every occurrence of its zero operand?
   This file checks those two implications only. -/
namespace FrontierResearch.B4T
open T Injective
local infixl:70 " ◇ " => T.app
set_option autoImplicit false
def pi : Closed := lam (lam (var (some none)))
def sg : Closed := lam (lam (var none))
def D : Closed := lam (lam
  (var (some none) ◇ var none ◇ const
    (var none ◇ ren some (ren some sg) ◇
      (var none ◇ ren some (ren some pi) ◇ var none))))
def C := D ◇ sg ◇ D
theorem back : Beta (D ◇ pi ◇ D) D := by
  exact (.trans (.app .root .refl) (.trans .root (.trans (.app .root .refl) .root)))
theorem emit : Beta C (const C) := by
  have a : Beta C (const (D ◇ sg ◇ (D ◇ pi ◇ D))) :=
    .trans (.app .root .refl) (.trans .root (.trans (.app .root .refl) .root))
  exact a.trans (.lam (Factor.weaken (.app (.refl (m := D ◇ sg)) back) some))
def l (x : Closed) := ren some (ren some x)
def R (F Q t : Closed) : Closed :=
  let v := (var none : T (Option (Option Empty))) ◇ l sg
  let c : T (Option (Option Empty)) := var (some none) ◇ var (some none)
  lam (lam (l F ◇ (l Q ◇ (c ◇ box (l t) v)) ◇ (c ◇ box (l t) (const v))))
def H (F Q t : Closed) := R F Q t ◇ R F Q t
def X (F Q t a : Closed) := H F Q t ◇ box t a
theorem opens (F Q t a : Closed) :
    Beta (X F Q t a) (F ◇ (Q ◇ X F Q t (box t a ◇ sg)) ◇
      X F Q t (const (box t a ◇ sg))) := by
  unfold X H
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [l,sub,subBox,up,plug,cancel,BohmSeed.shift,const]
  exact .refl
def coupled (F Q : Closed) := lam (ren some F ◇ (ren some Q ◇ var none) ◇ var none)
theorem fixed (F Q t : Closed) : Fixed (coupled F Q) (X F Q t C) := by
  have get : Beta (box t C ◇ sg) C := sndBox t C
  have shift : Beta (const (box t C ◇ sg)) C :=
    (Beta.lam (Factor.weaken get some)).trans emit.symm
  have e : Beta (F ◇ (Q ◇ X F Q t C) ◇ X F Q t C) (X F Q t C) :=
    ((opens F Q t C).trans (.app
      (.app .refl (.app .refl (.app .refl (boxCongr .refl get))))
      (.app .refl (boxCongr .refl shift)))).symm
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact e
#print axioms fixed

open Bohm Generator OpenLabels OpenLabels.Fill

/- Index occurrence by the open variable positions of a paired
   Fills derivation. This proves an ordinary closed-subtree assertion.
   Weight transport is a separate argument in the proof text. -/
variable {A B : Type} {s : A → Option Closed} {m n : T A}
inductive Carries (Z : Closed) : {A : Type} → {s : A → Option Closed} →
    {m n : T A} → Fills s m n → Prop where
  | hit {A : Type} {s : A → Option Closed} {i : A} {r : Closed}
      {e : s i = some Z} {k : Wait.Zero Z} {d : Red Z r} :
       Carries Z (Fills.atZero e k d)
  | left {A : Type} {s : A → Option Closed} {l r u v : T A}
      {h : Fills s l r} {g : Fills s u v} : Carries Z h → Carries Z (Fills.ap h g)
  | right {A : Type} {s : A → Option Closed} {l r u v : T A}
      {h : Fills s l r} {g : Fills s u v} : Carries Z g → Carries Z (Fills.ap h g)
  | body {A : Type} {s : A → Option Closed} {l r : T (Option A)}
      {h : Fills (Fill.lift s) l r} : Carries Z h → Carries Z (Fills.abs h)

theorem carrierPart {Z : Closed} {h : Fills s m n} (t : Carries Z h) :
    ∃ r : Closed, Red Z r ∧ Part r n := by
  induction t with
  | @hit _ _ _ r _ _ d => exact ⟨_,d,.here⟩
  | left _ ih =>
    obtain ⟨r,d,h⟩ := ih
    exact ⟨r,d,.left h⟩
  | right _ ih =>
    obtain ⟨r,d,h⟩ := ih
    exact ⟨r,d,.right h⟩
  | body _ ih =>
    obtain ⟨r,d,h⟩ := ih
    exact ⟨r,d,.under h⟩

theorem unused {Z : Closed} (h : Fills s m n) (no : ¬ Carries Z h)
    (all : ∀ i Y, s i = some Y → Y = Z)
    (f g : A → T B) (e : ∀ i, s i = none → f i = g i) :
    sub f m = sub g m := by
  induction h generalizing B with
  | v u => exact e _ u
  | @atZero _ _ i X Y eq k d =>
    have hk := all i X eq
    subst X
    exact False.elim (no (.hit (e := eq) (k := k) (d := d)))
  | ap u v l r =>
    rw [sub,sub,l (fun t => no (.left (g := v) t)) all f g e,r (fun t => no (.right (h := u) t)) all f g e]
  | abs _ ih =>
    rw [sub,sub]
    congr 1
    apply ih (fun t => no (.body t))
    · intro i Y p
      cases i with
      | none => cases p
      | some x => exact all x Y p
    · intro i p
      cases i with
      | none => rfl
      | some x => simp only [up,e x p]

theorem operand {Q Z Y : Closed}
    (dif : ∃ a b : Closed, ¬ Beta (Q ◇ a) (Q ◇ b))
    (hz : Wait.Zero Z) (r : Red (Q ◇ Z) Y) :
    ∃ w : Closed, Red Z w ∧ Part w Y := by
  let lab : Unit → Option Closed := fun _ => some Z
  have f : Fills lab (closedIn Q ◇ var ()) (closedIn (Q ◇ Z)) :=
    .ap (Fill.plain Q Empty.elim (fun x => nomatch x)) (.atZero rfl hz .refl)
  obtain ⟨q,h,g⟩ := Fill.pull f (r.map (f := closedIn) (fun u => u.rename Empty.elim))
  have keep : Carries Z g := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,b,ab⟩ := dif
    have same := unused g no (by intro i T e; exact (Option.some.inj e).symm)
      (fun _ => a) (fun _ => b) (by intro i e; cases e)
    have path (x : Closed) : Red (Q ◇ x) (sub (fun _ => x) q) := by
      have hh := h.map (f := sub (fun _ => x)) (fun k => k.subst (fun _ => .refl _))
      simpa only [sub,closedSub,closedSelf] using hh
    exact ab ((path a).sound.trans (by rw [same]; exact (path b).sound.symm))
  obtain ⟨w,d,k⟩ := carrierPart keep
  have hk := FiniteIterates.partSub k (fun _ => ident)
  rw [closedSub,closedSelf] at hk
  exact ⟨w,d,hk⟩
#print axioms carrierPart
#print axioms unused
#print axioms operand

end FrontierResearch.B4T

```
