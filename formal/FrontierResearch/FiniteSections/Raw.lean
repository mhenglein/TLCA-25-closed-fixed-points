import FrontierResearch.FiniteSections.Ambient
import FrontierResearch.OpenLabels.Retention

/-! A classifier applied to a reconstructed pair cannot preserve two
different data if even one has a nondiagonal normal name. -/
namespace FrontierResearch.FiniteSections.Raw
open T Factor Generator SwapLabels Projection Slots OpenLabels.Parts OpenLabels.Retention
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (fst snd boxCongr)
variable {a b c d : Closed}

theorem rigid (h : normal W = true) (g : Beta (U ·ₗ enc a b) W) (c d : Closed) :
    Beta (U ·ₗ enc c d) W := by
  obtain ⟨_,r,v⟩ := churchRosser.mp g
  cases Rigid.eq (normalRigid h) v
  rcases changeInput r c d with t|p
  · exact t.sound
  cases normalPart p h

def arg (V u : Closed) : Closed := lam (ren some V ·ₗ var none ·ₗ ren some u)

theorem project (V u x : Closed) : Beta (arg V u ·ₗ x) (V ·ₗ x ·ₗ u) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]; exact .refl

theorem constant (h : normal W = true) (g : Beta (V ·ₗ enc a b ·ₗ u) W) (c d : Closed) :
    Beta (V ·ₗ enc c d ·ₗ u) (V ·ₗ enc a b ·ₗ u) :=
  (project _ _ _).symm.trans ((rigid h ((project _ _ _).trans g) c d).trans g.symm)

def HasNF (u : Closed) := ∃ w, normal w = true ∧ Beta u w

theorem forced (r : Realizes n C) (p : normal u = true) (q : normal v = true)
    (ne : ¬ Beta u v) (e : Beta (label C x y) (label C u v)) : HasNF x ∧ HasNF y := by
  rcases (r _ _ _ _).mp e with h|h|⟨i,s,_⟩
  · exact ⟨⟨_,p,h.1⟩,⟨_,q,h.2⟩⟩
  · exact (ne h.2).elim
  have nf (j : Nat) : normal (witness j) = true := BohmSeed.tagNormal j
  rcases s with l|l <;> exact ⟨⟨_,nf _,l.1⟩,⟨_,nf _,l.2⟩⟩

theorem freeze (r : Realizes n C) (p : normal u = true) (q : normal v = true)
    (ne : ¬ Beta u v) (e : Beta (P C ·ₗ (V ·ₗ enc a b)) (out C u v)) (c d : Closed) :
    Beta (P C ·ₗ (V ·ₗ enc c d)) (out C u v) := by
  have f := (applyP _ _).symm.trans e
  obtain ⟨⟨_,l,g⟩,⟨_,m,t⟩⟩ := forced r p q ne (Slots.recover f).1
  have x := constant (u := K) l g c d
  have y := constant (u := const I) m t c d
  exact (applyP _ _).trans ((encCongr (.app .refl (boxCongr x y))
    (.app .refl (boxCongr y x))).trans f)

def Chooses (C V X : Closed) := Beta (P C ·ₗ (V ·ₗ X)) X

theorem incompatible (r : Realizes n C)
    (f : Chooses C V (out C (witness 0) (witness 0)))
    (g : Chooses C V (out C (witness 0) (witness 1))) : False := by
  have e := freeze r (u := witness 0) (v := witness 1) (BohmSeed.tagNormal 0)
    (BohmSeed.tagNormal 1) (witnessNe (by decide)) g
  exact Labels.separates r (Slots.recover (f.symm.trans (e _ _))).1

end FrontierResearch.FiniteSections.Raw
