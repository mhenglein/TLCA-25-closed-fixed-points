import FrontierResearch.GuardedOccurrences.Control
import FrontierResearch.OpenLabels.Fill

/-! What a nonconstant observer of a zero must preserve. There is no fixed
    address assumption. Under the observer every reduct has some whole copy. -/
namespace FrontierResearch.GuardedOccurrences.Observers
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Generator AllPoints OpenLabels.Fill
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open OpenLabels.Wait (Zero)
variable {H R S V W : Closed} {s : A → Option Closed}

def Varies (H : Closed) := ∃ R S : Closed, ¬ Beta (H ·ₗ R) (H ·ₗ S)

theorem occurrence (a : Fills s m n) (d : ∀ j W, s j = some W → W = X) :
    (∃ Y, Red X Y ∧ Part Y n) ∨
    ∀ {B : Type} (f g : A → T B), (∀ j, s j = none → f j = g j) → sub f m = sub g m := by
  induction a with
  | v e => exact .inr (fun _ _ h => h _ e)
  | atZero e _ r =>
    rw [d _ _ e] at r
    exact .inl ⟨_,r,.here⟩
  | ap _ _ l r =>
    rcases l d with ⟨_,u,h⟩ | i
    · exact .inl ⟨_,u,.left h⟩
    rcases r d with ⟨_,v,h⟩ | j
    · exact .inl ⟨_,v,.right h⟩
    exact .inr (fun f g h => by rw [sub,sub,i f g h,j f g h])
  | abs _ ih =>
    rcases ih (by
      rintro (_ | j) W h
      · cases h
      · exact d j W h) with ⟨_,v,h⟩ | i
    · exact .inl ⟨_,v,.under h⟩
    right
    intro B f g h
    apply congrArg lam
    apply i
    rintro (_ | j) e
    · rfl
    · rw [up,up,h j e]

theorem survives (z : Zero X) (h : Varies H) (r : Red (H ·ₗ X) V) :
    ∃ Y, Red X Y ∧ Part Y V := by
  let s := fun _ : Unit => some X
  have a : Fills s (closedIn H ·ₗ var ()) (closedIn (H ·ₗ X)) :=
    .ap (plain H Empty.elim (fun x => nomatch x)) (.atZero rfl z .refl)
  obtain ⟨_,t,d⟩ := pull a (renameRed r Empty.elim)
  rcases occurrence (X := X) d (fun _ _ e => (Option.some.inj e).symm) with ⟨_,v,p⟩ | b
  · have u := partSub p (fun _ => I : Unit → Closed)
    change Part _ (sub _ (closedIn V)) at u
    rw [closedSub,closedSelf] at u
    exact ⟨_,v,u⟩
  obtain ⟨R,S,q⟩ := h
  have i := subRed (fun _ => R) t
  have j := subRed (fun _ => S) t
  rw [sub,closedSub,closedSelf,sub,b _ (fun _ => S) (by intro _ e; cases e)] at i
  rw [sub,closedSub,closedSelf,sub] at j
  exact (q (i.sound.trans j.sound.symm)).elim

def NoReturn (X : Closed) := ∀ Y, Red X Y → ¬ Recurrent Y

theorem NoReturn.follows (h : NoReturn X) (r : Red X Y) : NoReturn Y :=
  fun _ d => h _ (r.trans d)

/-- Pass beyond a single possible subterm. -/
theorem pass (h : NoReturn X) (m : T A) :
    ∃ Y, Red X Y ∧ ∀ V, Red Y V → m ≠ closedIn V := by
  by_cases e : ∃ W, Red X W ∧ m = closedIn W
  · obtain ⟨W,d,rfl⟩ := e
    have a := h _ d
    unfold Recurrent at a
    obtain ⟨V,b⟩ := Classical.not_forall.mp a
    refine ⟨V,d.trans (Classical.byContradiction (fun q => b (fun f => (q f).elim))),?_⟩
    intro R r eq
    have t : W = R := renInj Empty.elim (fun x => nomatch x) eq
    cases t
    exact b (fun _ => r)
  exact ⟨_,.refl,fun V g t => e ⟨V,g,t⟩⟩

/-- A fixed finite term cannot keep supplying copies of arbitrarily
    advanced reducts of X unless X has a recurrent representative. -/
theorem escape (h : NoReturn X) (m : T A) :
    ∃ Y, Red X Y ∧ ∀ V, Red Y V → ¬ Part V m := by
  induction m generalizing X with
  | var x =>
    obtain ⟨_,r,a⟩ := pass h (var x)
    refine ⟨_,r,?_⟩
    intro V t p
    generalize e : var x = z at p
    cases p with
    | here => exact a _ t e
    | _ => cases e
  | lam u ih =>
    obtain ⟨_,r,a⟩ := pass h (lam u)
    obtain ⟨_,s,b⟩ := ih (h.follows r)
    refine ⟨_,r.trans s,?_⟩
    intro V t p
    generalize e : lam u = z at p
    cases p with
    | here => exact a _ (s.trans t) e
    | under w => cases e; exact b _ t w
    | _ => cases e
  | app l r ih jh =>
    obtain ⟨_,f,a⟩ := pass h (app l r)
    obtain ⟨_,j,b⟩ := ih (h.follows f)
    obtain ⟨_,k,c⟩ := jh ((h.follows f).follows j)
    refine ⟨_,(f.trans j).trans k,?_⟩
    intro V t p
    generalize e : app l r = z at p
    cases p with
    | here => exact a _ (j.trans (k.trans t)) e
    | left w => cases e; exact b _ (k.trans t) w
    | right w => cases e; exact c _ t w
    | under => cases e

theorem nonrecurrent (z : Zero X) (h : Varies H) (a : NoReturn X)
    (d : Beta (H ·ₗ X) V) : ¬ Recurrent V := by
  intro q
  obtain ⟨Y,r,k⟩ := escape a V
  obtain ⟨_,u,w⟩ := churchRosser.mp ((Beta.app .refl r.sound.symm).trans d)
  obtain ⟨_,s,t⟩ := survives (fun _ p => z _ (r.trans p)) h (u.trans (q _ w))
  exact k _ s t

theorem test (i : Nat) (h : Varies H) (d : Beta (H ·ₗ Control.row U i) V) :
    Universal V ∧ ¬ Recurrent V := by
  have z : Zero (Control.row U i) := Address.inertApp (Address.inertApp Address.omegaInert _) _
  refine ⟨?_,nonrecurrent z h (fun _ r => (Control.every r.sound).2) d⟩
  obtain ⟨_,r,t⟩ := churchRosser.mp d
  obtain ⟨_,p,w⟩ := survives z h r
  exact fun D => generatesBack t (throughPart w ((Control.every p.sound).1 D))

end FrontierResearch.GuardedOccurrences.Observers
