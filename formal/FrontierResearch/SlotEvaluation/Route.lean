import FrontierResearch.SlotEvaluation.Action
import FrontierResearch.SlotEvaluation.Observe

/-! Once slot fields are readable on a set of inputs, a successful finite
path of projections and closed contexts extends to that whole set. -/
namespace FrontierResearch.SlotEvaluation.Route
open T Factor BohmSeed Bohm Recurrence Probes Slots Action Observe
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {D : Closed} {S : Closed → Prop} {P : Closed → Closed → Prop}

def Readable (S : Closed → Prop) :=
  ∃ U V : Closed, ∀ X, S X → Beta X (enc (U ·ₗ X) (V ·ₗ X))

def Implement (P : Closed → Closed → Prop) (S : Closed → Prop) :=
  ∃ H : Closed, ∀ X, S X → P X (H ·ₗ X)

def compose (D U : Closed) := lam (ren some D ·ₗ (ren some U ·ₗ var none))

theorem comp (D U X : Closed) :
    Beta (compose D U ·ₗ X) (D ·ₗ (U ·ₗ X)) := by
  apply Beta.trans .root
  simp only [sub,cancel]; exact .refl

theorem lift (s : Readable S) (x : S X) (v : Slot (D ·ₗ X)) :
    ∃ A B : Closed, ∀ Z, S Z → Beta (D ·ₗ Z) (enc (A ·ₗ Z) (B ·ₗ Z)) := by
  obtain ⟨U,V,h⟩ := s
  obtain ⟨_,_,e⟩ := v
  have t : Slot (D ·ₗ enc (U ·ₗ X) (V ·ₗ X)) :=
    ⟨_,_,(Beta.app .refl (h _ x).symm).trans e⟩
  rcases casesAt t with c|c|⟨J,K,c⟩
  · exact ⟨U,V,fun z f => (Beta.app .refl (h z f)).trans (c _ _)⟩
  · exact ⟨V,U,fun z f => (Beta.app .refl (h z f)).trans (c _ _)⟩
  exact ⟨J,K,fun z f => (Beta.app .refl (h z f)).trans ((c _ _).trans
    (encCongr (.app .refl (h z f).symm) (.app .refl (h z f).symm)))⟩

theorem stable (p : Path P) (v : P X Y) (i : Beta X U) (j : Beta Y V) : P U V := by
  induction p generalizing Y V with
  | id => exact i.symm.trans (v.trans j)
  | map _ _ ih =>
    obtain ⟨_,h,t⟩ := v
    exact ⟨_,ih h .refl,t.trans j⟩
  | fst _ ih =>
    obtain ⟨_,h⟩ := v
    exact ⟨_,ih h (encCongr j .refl)⟩
  | snd _ ih =>
    obtain ⟨_,h⟩ := v
    exact ⟨_,ih h (encCongr .refl j)⟩

theorem unique (p : Path P) (a : P X Y) (b : P X Z) : Beta Y Z := by
  induction p generalizing Y Z with
  | id => exact a.symm.trans b
  | map _ _ ih =>
    obtain ⟨_,l,r⟩ := a
    obtain ⟨_,t,u⟩ := b
    exact r.symm.trans ((Beta.app .refl (ih l t)).trans u)
  | fst _ ih =>
    obtain ⟨_,l⟩ := a
    obtain ⟨_,t⟩ := b
    exact (Slots.recover (ih l t)).1
  | snd _ ih =>
    obtain ⟨_,l⟩ := a
    obtain ⟨_,t⟩ := b
    exact (Slots.recover (ih l t)).2

theorem extend (s : Readable S) (p : Path P) (x : S X) (v : P X Y) :
    Implement P S := by
  induction p generalizing Y with
  | id => exact ⟨ident,fun _ _ => (identFixed _).symm⟩
  | map C _ ih =>
    obtain ⟨_,j,_⟩ := v
    obtain ⟨D,h⟩ := ih j
    exact ⟨compose C D,fun z a => ⟨_,h z a,(comp _ _ _).symm⟩⟩
  | fst d ih =>
    obtain ⟨_,j⟩ := v
    obtain ⟨D,h⟩ := ih j
    obtain ⟨U,V,k⟩ := lift s x (D := D) ⟨_,_,unique d (h _ x) j⟩
    exact ⟨U,fun z a => ⟨_,stable d (h z a) .refl (k z a)⟩⟩
  | snd d ih =>
    obtain ⟨_,j⟩ := v
    obtain ⟨D,h⟩ := ih j
    obtain ⟨U,V,k⟩ := lift s x (D := D) ⟨_,_,unique d (h _ x) j⟩
    exact ⟨V,fun z a => ⟨_,stable d (h z a) .refl (k z a)⟩⟩


end FrontierResearch.SlotEvaluation.Route
