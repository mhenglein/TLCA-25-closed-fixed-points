import FrontierResearch.OpenFixedEquations.Image

/-! Two raw names force an inverse at every open fixed point.
Use a name whose observation is Ω applied to the tagged solution. -/
namespace FrontierResearch.OpenFixedEquations.Section
open T Factor BohmSeed Bohm Probes Engine Image
set_option autoImplicit false
variable {p : Key}
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Generic (Solution)
open Recover (Edit Good)
open OpenFixedEquations.Choices
open ClosedChoices.Orbit (cancelArg)
open Address (inertRen omegaInert)
open UniformViews.Spine (pad)
variable {m : T Bool} {K : Closed}

def Inner (p : Key) (K : Closed) :=
  ∀ {D : Type} (x : T D), Solution p x → Beta (solve p (closedIn K ·ₗ x)) x

theorem suffice (u : Beta (solve p (closedIn K ·ₗ solve p (var (none : Option Empty))))
    (solve p (var none))) : Inner p K := by
  let a : T (Option Empty) := solve p (closedIn K ·ₗ var none)
  have h : Beta (Generic.test p a) (Generic.test p (var none)) := by
    simp only [Generic.test,a,solveSub,sub,closedSub,Generic.extend]
    exact u
  intro D x f
  have y := Generic.transfer h f (fun i => nomatch i)
  simp only [a,solveSub,sub,closedSub,Generic.extend] at y
  exact y

def argAt (m : T Bool) (V : Closed) (z : A) := sub (fill (closedIn V) (var z)) m

theorem decode (r : Red (body R) (var false ·ₗ m)) (w : In p (R ·ₗ omegaTerm)) (z : A) :
    ∃ H, Beta (loopZero ·ₗ argAt m omegaTerm z) (closedIn H ·ₗ solve p (var z)) := by
  obtain ⟨H,u⟩ := w
  have g := one r (closedIn omegaTerm) (var z)
  exact ⟨H,g.symm.trans ((Beta.app (weaken u Empty.elim) .refl).trans (applyItem _ _ _))⟩

theorem through (r : Red (body R) (var false ·ₗ m)) (w : In p (R ·ₗ omegaTerm))
    (V : Closed) (z : A) : Good (focus p) z (argAt m V z) := by
  obtain ⟨H,u⟩ := decode r w z
  have s : Edit (fill loopZero (var z)) (fill (closedIn V) (var z)) := by
    rintro (_|_)
    · exact .inr ⟨rfl,V,rfl⟩
    exact .inl ⟨⟨z,rfl⟩,rfl⟩
  exact Recover.recover (m := m) s u (.ap (Parse.closed H) (Parse.solver _ _ _))

theorem returned (r : Red (body R) (var false ·ₗ m)) (a : Fixed R (item p omegaTerm))
    (z : A) : Beta (solve p (argAt m (item p omegaTerm) z)) (solve p (var z)) := by
  apply cancelArg (inertRen omegaInert (Empty.elim : Empty → A))
  have v := one r (closedIn (item p omegaTerm)) (var z)
  exact (applyItem p omegaTerm _).symm.trans (v.symm.trans
    ((Beta.app (weaken a Empty.elim) .refl).trans (applyItem p omegaTerm _)))

theorem abs (b : T (Option Empty)) (x : T A) :
    Beta (closedIn (lam b) ·ₗ x) (sub (fun _ => x) b) := by
  rw [closedIn,ren]
  apply Beta.trans .root
  rw [subRen]
  have u : (fun i : Option Empty => plug x (Option.map Empty.elim i)) = fun _ => x := by
    funext i; cases i with | none => rfl | some j => cases j
  rw [u]; exact .refl

theorem change {a b : T A} (h : Beta a b) : Beta (solve p a) (solve p b) := by
  have w := betaSub (s := fun _ : Unit => a) (t := fun _ => b)
    (fun _ => h) (solve p (var ()))
  rw [solveSub,solveSub] at w
  exact w

theorem forceInner (a : Fixed R (item p omegaTerm)) (w : In p (R ·ₗ omegaTerm))
    (b : Fixed R (pad omegaTerm 2)) : ∃ K, Inner p K := by
  obtain ⟨m,r⟩ := force a b
  let z := (none : Option Empty)
  obtain ⟨y,c,v,g⟩ := through r w (item p omegaTerm) z
  have u := (change (p := p) v.symm).trans (returned r a z)
  have j := Parse.lift (solve p (var ())) (s := fun _ => y) (t := fun _ => c) (fun _ => g)
  rw [solveSub,solveSub,sub,sub] at j
  refine ⟨lam c,?_⟩
  intro D x f
  have e := Replay.reflect j (Parse.solver _ _ _) u (fun _ => x) (focusValid f)
  rw [solveSub,outSub,markSub,sub] at e
  exact (change (abs c x)).trans (e.trans (Generic.atFocus f))

theorem pair (a : Hit p R omegaTerm) (b : Hit p R (pad omegaTerm 2)) :
    ∃ K, Inner p K :=
  forceInner a.2 a.1 (stable (atConst p (pad omegaTerm 1)) b.2)

end FrontierResearch.OpenFixedEquations.Section
