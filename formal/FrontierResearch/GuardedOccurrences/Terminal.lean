import FrontierResearch.GuardedOccurrences.Observers
import FrontierResearch.ReturnedArguments.End
import FrontierResearch.LiteralCoverage.Spine

/-! A finite count with a zero solution forces every open reduct of F x to
    reach a term ending on the right in an abstraction. -/
namespace FrontierResearch.GuardedOccurrences.Terminal
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Generator OpenLabels.Fill ReturnedArguments.Read FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open OpenLabels.Wait (Zero)
open ReturnedArguments.End (endAt onFixed Carries)
variable {H R S V W : Closed} {s : A → Option Closed}
variable {a b : T Unit}

def tip {A : Type} : T A → T A
  | app _ r => tip r
  | t => t

theorem tipClosed (X : Closed) : tip (closedIn X : T A) = closedIn (endAt X) := by
  cases X with
  | var x => nomatch x
  | lam => simp [endAt,closedIn,ren,tip]
  | app l r => rw [endAt]; exact tipClosed r
termination_by X

theorem project (h : Fills s m n) (d : s x = some X) (e : tip m = var x) :
    ∃ Y, Red X Y ∧ tip n = closedIn (endAt Y) ∧ nodes Y ≤ nodes n ∧
      (m ≠ var x → nodes Y < nodes n) := by
  induction h with
  | v k =>
    cases e
    rw [d] at k
    cases k
  | atZero k _ g =>
    cases e
    rw [d] at k
    cases k
    exact ⟨_,g,tipClosed _,by rw [closedIn,nodesRen]; exact Nat.le_refl _,fun a => (a rfl).elim⟩
  | ap _ _ _ ih =>
    obtain ⟨_,r,u,v,_⟩ := ih d e
    exact ⟨_,r,u,by rw [nodes]; omega,fun _ => by rw [nodes]; omega⟩
  | abs => cases e

theorem fill {u v : B → T A} (d : ∀ j, Fills s (u j) (v j)) (t : T B) :
    Fills s (sub u t) (sub v t) := by
  induction t generalizing A with
  | var => exact d _
  | app _ _ l r => exact .ap (l d) (r d)
  | lam _ ih =>
    apply Fills.abs
    apply ih
    rintro (_ | j)
    · exact .v rfl
    · exact OpenLabels.Fill.rename (d j) some (fun _ => rfl)

theorem pullLast (z : Zero X) (d : ∀ b, Red a b → tip b = var () ∧ b ≠ var ()) :
    Carries (useAt a X) X := by
  intro V r
  have h : Fills (fun _ => some X) a (closedIn (useAt a X)) := by
    rw [closedIn,useAt,renSub]
    have t := fill (u := var) (v := fun _ : Unit => closedIn X) (s := fun _ => some X)
      (fun _ => Fills.atZero rfl z .refl) a
    rw [subId] at t
    exact t
  obtain ⟨_,u,w⟩ := pull h (renameRed r Empty.elim)
  obtain ⟨e,f⟩ := d _ u
  obtain ⟨Y,t,j,_,k⟩ := project w (x := ()) rfl e
  have y := k f
  change tip (closedIn V : T Unit) = _ at j
  rw [tipClosed] at j
  rw [nodesRen] at y
  exact ⟨Y,t,y,renInj Empty.elim (fun x => nomatch x) j.symm⟩

theorem zeros (fin : ¬ Infinite F) (x : Fixed F X) (z : Zero X) (y : Fixed F Y) :
    Zero Y := by
  intro b p
  have a : Reads Y (.abs .hole) := ⟨_,p,.abs .skip⟩
  apply fin
  apply distinctViews x y
  intro e
  obtain ⟨_,r,t⟩ := (e _).mpr a
  cases t with
  | abs => exact z _ r

def ActsOn (F : Closed) (a : T Unit) := ∀ X : Closed, Beta (F ·ₗ X) (useAt a X)

theorem ActsOn.after (h : ActsOn F a) (r : Red a b) : ActsOn F b :=
  fun X => (h X).trans (subRed (fun _ => X) r).sound

theorem ActsOn.notVar (h : ActsOn F a) (fin : ¬ Infinite F) : a ≠ var () := by
  rintro rfl
  exact fin ⟨witness,fun _ => h _,witnessDistinct⟩

def Starts (F : Closed) : T Unit := closedIn F ·ₗ var ()

theorem acts (F : Closed) : ActsOn F (Starts F) := by
  intro X
  rw [Starts,useAt,sub,closedSub,closedSelf]
  exact .refl

theorem tipForm (m : T A) : (∃ x, tip m = var x) ∨ (∃ u, tip m = lam u) := by
  induction m with
  | var => exact .inl ⟨_,rfl⟩
  | app _ _ _ ih => exact ih
  | lam => exact .inr ⟨_,rfl⟩

theorem lastBinder (fin : ¬ Infinite F) (x : Fixed F X) (z : Zero X)
    (h : ActsOn F a) : ∃ b u, Red a b ∧ tip b = lam u := by
  apply Classical.byContradiction
  intro no
  have d (b : T Unit) (r : Red a b) : tip b = var () ∧ b ≠ var () := by
    refine ⟨?_,(h.after r).notVar fin⟩
    obtain ⟨_,e⟩ := (tipForm b).resolve_right (fun ⟨_,e⟩ => no ⟨_,_,r,e⟩)
    exact e
  let body : FrontierResearch.Head.Body := ren (fun _ => none) a
  have out (R : Closed) : output body R = useAt a R := by
    unfold body output
    rw [subRen]
    rfl
  apply fin
  apply onFixed (a := body)
  · intro R
    rw [out]
    exact h R
  · intro R y
    rw [out]
    exact pullLast (zeros fin x z y) d

end FrontierResearch.GuardedOccurrences.Terminal
