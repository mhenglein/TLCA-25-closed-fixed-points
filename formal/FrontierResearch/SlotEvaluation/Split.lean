import FrontierResearch.SlotEvaluation.Hide

/-! Classify a complete slot result as an unaltered input, a reversed
input, or two functions each receiving only the whole input. -/
namespace FrontierResearch.SlotEvaluation.Split
open T Factor BohmSeed Bohm Recurrence Probes Slots Replace Hide
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open PairedReturn.Read (noNormal clearHead)
variable {a b c d m n t f g : T A}

def Split (f g n : T A) := Beta n (enc f g) ∨ Beta n (enc g f) ∨
  ∃ U V : Closed, Beta n (enc (closedIn U ·ₗ enc f g) (closedIn V ·ₗ enc f g))

theorem move (e : Beta t n) (h : Split f g n) : Split f g t := by
  rcases h with h|h|⟨U,V,h⟩
  · exact .inl (e.trans h)
  · exact .inr (.inl (e.trans h))
  exact .inr (.inr ⟨U,V,e.trans h⟩)

theorem flip (h : Split f g n) : Split f g (wrap n) := by
  have j {x y : T A} (u : Beta n (enc x y)) : Beta (wrap n) (enc y x) :=
    (Beta.lam (.app .refl (weaken u some))).trans (unroll y x).sound.symm
  rcases h with h|h|⟨U,V,h⟩
  · exact .inr (.inl (j h))
  · exact .inl (j h)
  exact .inr (.inr ⟨V,U,j h⟩)

theorem normalEq (e : Link f g m n) (r : normal m = true) : n = m := by
  induction e with
  | v => rfl
  | tag h | flipped h => rw [noNormal h] at r; cases r
  | ap _ _ l u =>
    simp only [normal,Bool.and_eq_true] at r
    rw [l r.1.2,u r.2]
  | bind _ ih => rw [ih r]

def ground (a : T A) : T A := closedIn (sub (fun _ => omegaTerm) a)

theorem groundWrap (m : T A) : ground (wrap m) = wrap (ground m) := by
  rw [ground,wrapSub,closedIn,renAsSub,wrapSub,← renAsSub]; rfl

theorem raw (h : Link f g (enc a b) n) (d : ground (enc a b) = enc a b) :
    Split f g n := by
  cases h with
  | tag => exact .inl .refl
  | flipped => exact .inr (.inl .refl)
  | ap l r =>
    cases l with
    | tag h | flipped h => cases h
    | ap e q =>
      cases e with
      | tag h | flipped h => cases h
      | ap v u =>
        have z : enc (ground a) (ground b) = enc a b := d
        obtain ⟨x,y⟩ := (Shape.raw _ _).det (.raw _ _) z
        rw [← x] at q
        rw [← y] at r
        obtain ⟨U,p⟩ := mask q
        obtain ⟨V,t⟩ := mask r
        rw [normalEq v rfl,normalEq u rfl]
        exact .inr (.inr ⟨U,V,encCongr p.symm t.symm⟩)

theorem read (r : Ready m) (e : Link f g m n) (d : ground m = m) :
    Split f g n := by
  induction r generalizing n with
  | raw => exact raw e d
  | layer _ ih =>
    rw [groundWrap] at d
    cases e with
    | tag => exact .inl .refl
    | flipped => exact .inr (.inl .refl)
    | bind j =>
      cases j with
      | tag h | flipped h => cases h
      | ap l u =>
        have a := normalEq l rfl
        rw [a]
        obtain ⟨b,rfl,w⟩ := peel u
        exact flip (ih w (wrapInj d))

theorem atOne {D : Closed} (h : Beta (D ·ₗ enc X Y) (enc U V)) (f g : T A) :
    Split f g (closedIn D ·ₗ enc f g) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,_,_,_,e⟩ := (Shape.raw _ _).follow r
  obtain ⟨t,d,k⟩ := e.finish
  have u : Link f g (closedIn (D ·ₗ enc X Y)) (closedIn D ·ₗ enc f g) :=
    .ap (.refl _ _ _) (.tag (.raw _ _))
  obtain ⟨_,v,w⟩ := u.along (Generator.renameRed (l.trans d) Empty.elim)
  apply move v.sound
  apply read _ w
  · change ground (closedIn t : T A) = closedIn t
    rw [ground,closedSub,closedSelf]
  rw [renAsSub]; exact k.subst _


end FrontierResearch.SlotEvaluation.Split
