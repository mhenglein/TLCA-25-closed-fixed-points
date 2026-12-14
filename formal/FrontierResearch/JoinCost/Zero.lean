import FrontierResearch.OpenLabels.Retention
import FrontierResearch.Directed.Criteria

/-! A zero input cannot be lost at a nonconstant application.
If its only possible surviving position is the whole output, then
the operator is the identity on every closed term. -/
namespace FrontierResearch.JoinCost.Zero
open T Bohm Generator OpenLabels.Fill
open OpenLabels.Wait (Zero)
open OpenLabels.Parts (normalPart nonnormal appPart)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F X Y U V : Closed} {m n : T A} {s : A → Option Closed}

def Genuine (F : Closed) :=
  (∃ x y, ¬ Beta (F ·ₗ x) (F ·ₗ y)) ∧ ∃ z, ¬ Fixed F z

theorem genuine (p : ¬ Unique F) (q : ¬ Infinite F) : Genuine F := by
  constructor
  · apply Classical.byContradiction
    intro h
    refine p ⟨_,pointFixed F,?_⟩
    intro X f
    have b : Beta (F ·ₗ X) (F ·ₗ point F) :=
      Classical.byContradiction (fun w => h ⟨X,_,w⟩)
    exact f.symm.trans (b.trans (pointFixed F))
  · apply Classical.byContradiction
    intro h
    refine q ⟨witness,?_,witnessDistinct⟩
    exact fun i => Classical.byContradiction (fun v => h ⟨_,v⟩)

def Clear (X : Closed) := ∀ z : Closed, Zero z → ¬ Part z X

theorem clean (a : Factor.normal X = true) : Clear X :=
  fun _ h t => nonnormal h (normalPart t a)

theorem combine (a : Clear X) (b : Clear Y) (h : ¬ Zero (X ·ₗ Y)) :
    Clear (X ·ₗ Y) := by
  intro z q p
  rcases appPart p with rfl|u|v
  · exact h q
  · exact a _ q u
  · exact b _ q v

theorem fixedOrPart (p : Fills s m n) : m = n ∨ ∃ z, Zero z ∧ Part z n := by
  induction p with
  | v => exact .inl rfl
  | atZero _ h r => exact .inr ⟨_,fun _ q => h _ (r.trans q),.here⟩
  | ap _ _ ih jh =>
    rcases ih with rfl|⟨_,q,h⟩
    · rcases jh with rfl|⟨_,q,h⟩
      · exact .inl rfl
      · exact .inr ⟨_,q,.right h⟩
    · exact .inr ⟨_,q,.left h⟩
  | abs _ ih =>
    rcases ih with rfl|⟨_,q,h⟩
    · exact .inl rfl
    · exact .inr ⟨_,q,.under h⟩

theorem noChange (p : Fills s m (closedIn X)) (a : Clear X) : m = closedIn X := by
  rcases fixedOrPart p with h|⟨z,q,h⟩
  · exact h
  · have d := FiniteIterates.partSub h (fun _ => ident)
    rw [closedSub,closedSelf] at d
    exact (a z q d).elim

theorem rootOrSame {M : T Unit} {f : Unit → Option Closed}
    (p : Fills f M (closedIn (U ·ₗ V))) (a : Clear U) (b : Clear V) :
    M = var () ∨ M = closedIn (U ·ₗ V) := by
  change Fills _ _ (closedIn U ·ₗ closedIn V) at p
  generalize e : closedIn U ·ₗ closedIn V = t at p
  cases p with
  | atZero => exact .inl rfl
  | ap r w =>
    cases e
    rw [noChange r a,noChange w b]
    exact .inr rfl
  | _ => cases e

theorem exclude (f : Genuine F) (x : Zero X) (a : Clear U) (b : Clear V)
    (r : Red (F ·ₗ X) (U ·ₗ V)) : False := by
  have z : Fills (fun _ : Unit => some X) (closedIn F ·ₗ var ())
      (closedIn (F ·ₗ X)) :=
    .ap (plain F Empty.elim (fun i => nomatch i)) (.atZero rfl x .refl)
  obtain ⟨t,w,p⟩ := pull z (renameRed r Empty.elim)
  rcases rootOrSame p a b with rfl|rfl
  · obtain ⟨y,g⟩ := f.2
    have k := Probes.subRed (fun _ => y) w
    simp only [sub,closedSub,closedSelf] at k
    exact g k.sound
  · obtain ⟨y,u,g⟩ := f.1
    have all (y : Closed) : Red (F ·ₗ y) (U ·ₗ V) := by
      have k := Probes.subRed (fun _ => y) w
      rw [sub,closedSub,closedSelf,sub,closedSub,closedSelf] at k
      exact k
    exact g ((all y).sound.trans (all u).sound.symm)

end FrontierResearch.JoinCost.Zero
