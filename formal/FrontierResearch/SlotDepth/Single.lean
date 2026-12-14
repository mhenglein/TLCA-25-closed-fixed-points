import FrontierResearch.SlotDepth.Strip

/-! Two self-returning streams with identical head behavior. A literal
one-field stream never reaches the skeleton of the two-field stream. -/
namespace FrontierResearch.SlotDepth.Single
open Generator T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {m p : T A}

def node : T A := lam (lam (Slots.wrap (var (some none) ·ₗ var (some none) ·ₗ var none)))
def stream (u : T A) := node ·ₗ node ·ₗ u

theorem unroll (u : T A) : Red (stream u) (Slots.wrap (stream u)) := by
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  exact .refl

theorem fixed (u : Closed) : Fixed L (stream u) := by
  apply Beta.trans .root
  rw [wrapSub]
  exact (unroll u).sound.symm

inductive Shape : {A : Type} → T A → Prop where
  | raw {A : Type} (a : T A) : Shape (stream a)
  | pending {A : Type} {u : T (Option A)} (a : T A) :
      Shape u → Shape (lam (Slots.wrap u) ·ₗ a)
  | layer {A : Type} {u : T A} : Shape u → Shape (Slots.wrap u)

theorem Shape.subst (h : Shape m) (s : A → T B) : Shape (sub s m) := by
  induction h generalizing B with
  | raw => exact .raw _
  | pending _ _ ih =>
    rw [sub,sub,wrapSub]
    exact .pending _ (ih _)
  | layer _ ih => rw [wrapSub]; exact .layer (ih _)

theorem Shape.par (h : Shape m) (d : Par m p) : Shape p := by
  induction h with
  | @raw A a =>
    cases d with
    | app u _ =>
      cases u with
      | app v w =>
        have r : Rigid (node : T A) := normalRigid rfl
        rw [r v,r w]
        exact .raw _
      | root i j =>
        have r : Rigid (node : T A) := normalRigid rfl
        rw [r j,T.lam.inj (r (.lam i)),sub,wrapSub]
        exact .pending _ (.raw _)
  | pending _ _ ih =>
    cases d with
    | app a _ =>
      cases a with
      | lam t =>
        obtain ⟨_,p,rfl⟩ := wrapStep t
        exact .pending _ (ih p)
    | root t _ =>
      obtain ⟨_,p,rfl⟩ := wrapStep t
      rw [wrapSub]
      exact .layer ((ih p).subst _)
  | layer _ ih =>
    obtain ⟨_,p,rfl⟩ := wrapStep d
    exact .layer (ih p)

theorem Shape.red (h : Shape m) (d : Red m p) : Shape p := by
  induction d with
  | refl => exact h
  | step a _ ih => exact ih (h.par a)

theorem disjoint (s : Shape m) (p : Prefix m) : False := by
  induction p with
  | raw => cases s
  | layer _ ih =>
    cases s with
    | layer j =>
      apply ih
      rw [renAsSub]
      exact j.subst _

theorem outside (x : T A) : ¬ Reaches (stream x) := by
  rintro ⟨_,p,k⟩
  exact disjoint ((Shape.raw _).red p) k

theorem separated (u v x : T A) : ¬ Beta (stream x) (enc u v) :=
  fun h => outside x (ofSlot ⟨_,_,h⟩)

theorem many (a b : Closed) (u : Fixed F (enc a a)) (v : Fixed F (stream b)) :
    Infinite F :=
  Collision.fixed (c := var ()) u v (ofSlot ⟨_,_,.refl⟩) (outside b)

theorem control (a b : Closed) : Fixed L (enc a a) ∧ Fixed L (stream b) ∧
    ¬ Beta (stream b) (enc a a) ∧ Infinite L :=
  ⟨fixedControl _,fixed _,separated _ _ _,many a b (fixedControl _) (fixed _)⟩

end FrontierResearch.SlotDepth.Single
