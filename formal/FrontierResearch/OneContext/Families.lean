import FrontierResearch.OneContext.Directed

namespace FrontierResearch.OneContext.Families
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Paths
abbrev Set := Closed → Prop
def At (S : Set) (f a : Closed) := ∀ x, S x → Beta (f ·ₗ x) a
def Test (S T : Set) (a b : Closed) := ∃ f, At S f a ∧ At T f b
def Maps (C f : Closed) := ∀ x, InRange C (f ·ₗ x)
def Answer (C : Closed) (S T : Set) (a b : Closed) :=
  ∃ f, Maps C f ∧ At S f a ∧ At T f b

/-- Each edge must have one witness on the whole pair of sets.
    The witnesses for different edges can differ. -/
inductive Walk (S T : Set) : Rel where
  | base {x y} : Beta x y → Walk S T x y
  | edge {x y} : Test S T x y → Walk S T x y
  | chain {x y z} : Walk S T x y → Walk S T y z → Walk S T x z
  | apply {x y a b} : Walk S T x y → Walk S T a b → Walk S T (x ·ₗ a) (y ·ₗ b)

variable {S T : Set} {x y z u v C R f : Closed}

theorem useAt (l : At S f x) (p : Closed) (e : Beta (p ·ₗ x) u) :
    At S (plugArg p f) u := fun w i =>
  (argEq _ _ _).trans ((Beta.app .refl (l w i)).trans e)

theorem carry (e : Test S T x y) (p : Closed) (l : Beta (p ·ₗ x) u)
    (r : Beta (p ·ₗ y) v) : Test S T u v := by
  obtain ⟨g,a,b⟩ := e
  exact ⟨_,useAt a p l,useAt b p r⟩

theorem constant (e : Beta x y) : Test S T x y :=
  ⟨const x,fun _ _ => constApply _ _,fun _ _ => (constApply _ _).trans e⟩

theorem combine (k : Units C) (l : InRange C x) (j : InRange C y) (r : InRange C z)
    (p : Test S T x y) (q : Test S T y z) : Test S T x z := by
  obtain ⟨m,h⟩ := k y j
  obtain ⟨f,a,b⟩ := p
  obtain ⟨g,c,d⟩ := q
  exact ⟨glue m f g,fun w i => (glued _ _ _ _).trans
    ((Beta.app (.app .refl (a w i)) (c w i)).trans (h x l).1),
    fun w i => (glued _ _ _ _).trans
      ((Beta.app (.app .refl (b w i)) (d w i)).trans (h z r).2)⟩

theorem guard (d : Retracts C R) (l : InRange C x) (r : InRange C y)
    (p : Test S T x y) : Answer C S T x y := by
  obtain ⟨f,a,b⟩ := p
  exact ⟨_,fun _ => (d.1 _).transport (argEq _ _ _),useAt a R (d.2 _ l),useAt b R (d.2 _ r)⟩

theorem observe (d : Retracts C R) (k : Units C) (p : Walk S T x y) (f : Closed) :
    Test S T (R ·ₗ (f ·ₗ x)) (R ·ₗ (f ·ₗ y)) := by
  induction p generalizing f with
  | base e => exact constant (.app .refl (.app .refl e))
  | edge h => exact carry (carry h f .refl .refl) R .refl .refl
  | chain _ _ l r => exact combine k (d.1 _) (d.1 _) (d.1 _) (l f) (r f)
  | @apply a b u v _ _ l r =>
    have m (g A B : Closed) (w : Test S T (R ·ₗ (g ·ₗ A)) (R ·ₗ (g ·ₗ B)))
        {P Q} (j : Beta (g ·ₗ A) P) (i : Beta (g ·ₗ B) Q) :
        Test S T (R ·ₗ P) (R ·ₗ Q) := by
      obtain ⟨g',s,t⟩ := w
      exact ⟨g',fun x e => (s x e).trans (.app .refl j),fun y e => (t y e).trans (.app .refl i)⟩
    exact combine k (d.1 _) (d.1 _) (d.1 _)
      (m _ _ _ (l (plugFn f u)) (fnEq _ _ _) (fnEq _ _ _))
      (m _ _ _ (r (plugArg f b)) (argEq _ _ _) (argEq _ _ _))

theorem criterion (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y) :
    Walk S T x y ↔ Answer C S T x y := by
  constructor
  · intro p
    obtain ⟨f,a,b⟩ := observe d k p ident
    exact guard d l r ⟨f,fun w h => (a w h).trans
      ((Beta.app .refl (identFixed _)).trans (d.2 _ l)),fun w h => (b w h).trans
        ((Beta.app .refl (identFixed _)).trans (d.2 _ r))⟩
  · rintro ⟨f,_,a,b⟩
    exact .edge ⟨_,a,b⟩

end FrontierResearch.OneContext.Families
