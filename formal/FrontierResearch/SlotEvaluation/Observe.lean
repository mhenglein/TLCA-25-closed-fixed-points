import FrontierResearch.SlotEvaluation.Pair

/-! Conditional projection for observations of an abstraction. Starting
with a slot at the constant Ω, follow any finite path of slot fields,
interleaving arbitrary closed operations. -/
namespace FrontierResearch.SlotEvaluation.Observe
open T Factor BohmSeed Bohm Recurrence Probes Slots Choice
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {D Z W : Closed} {P : Closed → Closed → Prop}

def Realizes (P : Closed → Closed → Prop) :=
  ∃ D : Closed, ∀ H : Choice.Body, ∀ X, P (lam H) X → Beta (D ·ₗ lam H) X

def Active (P : Closed → Closed → Prop) :=
  ∃ X, P (const omegaTerm) X

def left (P : Closed → Closed → Prop) (H X : Closed) := ∃ Y, P H (enc X Y)
def right (P : Closed → Closed → Prop) (H Y : Closed) := ∃ X, P H (enc X Y)

theorem recoverLeft (a : Active (left P)) (r : Realizes P) : Realizes (left P) := by
  obtain ⟨_,_,h⟩ := a
  obtain ⟨D,d⟩ := r
  obtain ⟨U,_,k⟩ := readers (d _ _ h)
  refine ⟨U,?_⟩
  rintro H X ⟨Y,m⟩
  exact (k _ X Y ((Beta.app .refl (abstraction H)).trans (d _ _ m))).1

theorem recoverRight (a : Active (right P)) (r : Realizes P) : Realizes (right P) := by
  obtain ⟨_,_,h⟩ := a
  obtain ⟨D,d⟩ := r
  obtain ⟨_,U,k⟩ := readers (d _ _ h)
  refine ⟨U,?_⟩
  rintro H X ⟨Y,m⟩
  exact (k _ Y X ((Beta.app .refl (abstraction H)).trans (d _ _ m))).2

def Field (C : Closed) (X Y : Closed) := Beta (C ·ₗ X) Y

inductive Path : (Closed → Closed → Prop) → Prop where
  | id : Path Beta
  | map (C : Closed) {p} : Path p → Path (fun x y => ∃ z, p x z ∧ Field C z y)
  | fst {p} : Path p → Path (left p)
  | snd {p} : Path p → Path (right p)

def observe (D : Closed) (P : Closed → Closed → Prop) (H : Closed) (X : Closed) :=
  P (D ·ₗ H) X

theorem follow (p : Path P) (a : Active (observe D P)) : Realizes (observe D P) := by
  induction p with
  | id => exact ⟨D,fun _ _ e => e⟩
  | @map C p _ ih =>
    obtain ⟨_,_,e,_⟩ := a
    obtain ⟨U,k⟩ := ih ⟨_,e⟩
    refine ⟨lam (ren some C ·ₗ (ren some U ·ₗ var none)),?_⟩
    rintro H X ⟨_,d,v⟩
    apply Beta.trans .root
    rw [sub,sub,cancel,cancel]
    exact (Beta.app .refl (k H _ d)).trans v
  | fst _ ih =>
    obtain ⟨_,_,h⟩ := a
    exact recoverLeft ⟨_,_,h⟩ (ih ⟨_,h⟩)
  | snd _ ih =>
    obtain ⟨_,_,h⟩ := a
    exact recoverRight ⟨_,_,h⟩ (ih ⟨_,h⟩)

theorem applyOnce (p : Path P) (h : observe D P (const omegaTerm) omegaTerm) :
    (∀ H : Choice.Body, ∀ a, observe D P (lam H) a → Beta a omegaTerm) ∨
    ∃ K : Closed, ∀ H : Choice.Body, ∀ a, observe D P (lam H) a →
      Beta a (lam H ·ₗ (K ·ₗ lam H)) := by
  obtain ⟨U,k⟩ := follow p (D := D) ⟨_,h⟩
  let w : Closed := lam (enc (ren some U ·ₗ var none) (closedIn ident))
  have t (H : Closed) : Beta (w ·ₗ H) (enc (U ·ₗ H) ident) := by
    apply Beta.trans .root
    rw [encSub,sub,cancel,closedSub,closedSelf]; exact .refl
  have r (H : Choice.Body) (a : Closed) (q : observe D P (lam H) a) :
      Beta (w ·ₗ expand (lam H)) (enc a ident) :=
    (Beta.app .refl (abstraction H)).trans ((t _).trans (encCongr (k H a q) .refl))
  rcases choose ((t _).trans (encCongr (k _ _ h) .refl)) with u|⟨K,u⟩
  · exact .inl fun H a q => u _ _ _ (r H a q)
  exact .inr ⟨K,fun H a q => u _ _ _ (r H a q)⟩


end FrontierResearch.SlotEvaluation.Observe
