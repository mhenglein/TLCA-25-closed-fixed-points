import FrontierResearch.ScalarReturn.Trace

/-! Distinguish the extra solutions in one extension from the beta count on all closed inputs. -/
namespace FrontierResearch.ScalarReturn.Count
open T Factor Slots Projection SwapLabels RawChange RawChange.Ground RawChange.Colors
open RawChange.Patterns RawChange.Single _root_.FrontierResearch.ScalarReturn.Stream Names Stop Raw Trace
local infixl:70 " ·ₗ " => T.app

variable {s : Bool} {C M X Y U V : Closed} {W x y : Nat → Closed} {D : Models}
  {r : Rel} {e : Pos → Pos → Prop}

def OnData (C U V : Closed) := First C U ∧ ∀ a b, Beta (V ·ₗ out C a b) (label C b a)

theorem onData (k : Realizes 1 C) (l : Laws C U V) : OnData C U V := by
  refine ⟨l.2,fun a b => ?_⟩
  obtain ⟨x,y,p,q⟩ := l.1 (out C a b)
  exact q.trans (SwapLabels.reverse k (p.symm.trans (l.2 a b)))

theorem direct (d : OnData C U V) (X : Closed) :
    Answer s C X (enc (U ·ₗ X) (V ·ₗ X)) := by
  refine .direct fun i j _ => ?_
  have t := generated (Equation X (color C i j))
  have h := insert X (color C i j)
  exact t.chain (slots t (context t U h) (context t V h))
    (t.base (encCongr (d.1 _ _) (d.2 _ _)))

theorem turnName (d : OnData C U V) (s : Bool) (W : Nat → Closed) (i : Nat) :
    Name s C W (.inl (i,true)) (after (assemble U V) ·ₗ W i) :=
  ⟨_,direct d _,(afterApply _ _).trans (Beta.app .refl (assembleApply _ _ _))⟩

theorem inputAction (d : OnData C U V) (h : Exact D s C M W r)
    (w : SlotsOnly W) (i j : Nat) :
    r (after (assemble U V) ·ₗ W i) (W j) ↔ Agree D (.inl (i,true)) (.inl (j,false)) :=
  h (turnName d _ W i) (inputName w _ _ (j,false)) false

theorem inputFixed (d : OnData C U V) (h : Exact (ByClasses e) s C M W (Principal X Y))
    (co : Compatible e) (w : SlotsOnly W) (i : Nat) :
    Principal X Y (after (assemble U V) ·ₗ W i) (W i) ↔ e (i,true) (i,false) :=
  (inputAction d h w i i).trans (classes co _ _)

theorem infinitelyMany (d : OnData C U V) (w : SlotsOnly W)
    (h : Exact (ByClasses forget) s C M W (Principal X Y)) :
    (∀ i, Principal X Y (after (assemble U V) ·ₗ W i) (W i)) ∧
    (∀ i j, Principal X Y (W i) (W j) → i = j) := by
  refine ⟨fun i => (inputFixed d h forgetCompatible w i).mpr rfl,fun i j t => ?_⟩
  exact (classes forgetCompatible (i,false) (j,false)).mp
    ((h (inputName w _ _ (i,false)) (inputName w _ _ (j,false)) false).mp t)

theorem outsideData (k : Realizes 1 C) (l : Laws C U V) (t : ¬ InRange C X) :
    ¬ Fixed (after (assemble U V)) X :=
  fun g => t (((afterIff (sufficient k l) X).mp g).1)

theorem allInputs (k : Realizes 1 C) (l : Laws C U V) :
    Exactly (Fixed (after (assemble U V))) 2 ∧
    ∀ t, Beta (after (assemble U V) ·ₗ (after (assemble U V) ·ₗ
        (after (assemble U V) ·ₗ t))) (after (assemble U V) ·ₗ t) :=
  ⟨unrestricted k (sufficient k l),cube (sufficient k l)⟩

theorem everyPalette (W : Nat → Closed) (l : Laws C U V) (s : Bool) :
    ∀ i, ∃ a b, Hit s C (W i) a b := by
  intro i
  obtain ⟨x,y,g,_⟩ := l.1 (W i)
  exact ⟨x,y,dataHit l.2 g⟩

theorem actualDatum (d : First C M) (s : Bool) (x y : Closed) :
    Hit s C (out C x y) x y := dataHit d (d x y)

theorem directObstruction (k : Realizes 1 C) (n : ∀ x y, ¬ Hit s C X x y) :
    ¬ Laws C U V := by
  intro h
  obtain ⟨x,y,a,_⟩ := h.1 X
  exact n x y (dataHit (onData k h).1 a)

theorem constantControl (k : Realizes 1 C) (X : Closed) :
    ¬ OnData C (const X) V := by
  intro e
  have v (i j : Bool) := (constApply X (color C i j)).symm.trans (e.1 _ _)
  exact Bool.false_ne_true (testLabels k false false true true
    ((v _ _).symm.trans (v _ _)))

end FrontierResearch.ScalarReturn.Count
