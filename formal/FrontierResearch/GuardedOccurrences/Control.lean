import FrontierResearch.GuardedOccurrences.Relevant
import FrontierResearch.ReturnedArguments.Cycle
import FrontierResearch.ClosedChoices.Orbit

/-! A generator hidden in the first argument, a root-active loop in the
    second. The final numeral survives even when the loop consumes it. -/
namespace FrontierResearch.GuardedOccurrences.Control
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Exterior Separation Generator AllPoints ReturnedArguments
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open Address (Inert inertApp omegaInert)
open FrontierResearch.Relevant (Uses LambdaI)
variable {u : T A}

def row (X : Closed) (i : Nat) : Closed := loopZero ·ₗ X ·ₗ (Cycle.loop ·ₗ tag i)

theorem spineI (x : A) (i : Nat) : LambdaI (spine x i) ∧ Uses x (spine x i) := by
  induction i with
  | zero => exact ⟨True.intro,rfl⟩
  | succ _ ih => exact ⟨⟨True.intro,ih.1⟩,.inl rfl⟩

theorem tagI (i : Nat) : LambdaI (tag i : T A) := (spineI none i).symm

theorem loopI : LambdaI (Cycle.loop : T A) := by
  have a : LambdaI (Cycle.half : T A) :=
    ⟨.inl (.inl rfl),.inr rfl,⟨True.intro,True.intro⟩,True.intro⟩
  exact ⟨a,a⟩

theorem simple (i : Nat) : LambdaI (row I i) :=
  ⟨⟨⟨tagI 1,tagI 1⟩,rfl,True.intro⟩,loopI,tagI i⟩

theorem hidden (X Y : Closed) (i : Nat) : Agree loopZero (row X i) (row Y i) :=
  ⟨_,_,.refl,.refl,.app .skip (.refl _)⟩

theorem move (h : Cycle.Frame m) (r : Par (m ·ₗ u) n) :
    ∃ a b, n = a ·ₗ b ∧ Cycle.Frame a ∧ Par u b := by
  cases r with
  | app l r =>
    refine ⟨_,_,rfl,?_,r⟩
    cases h with
    | top => exact Cycle.topMoves _ l
    | next f => exact Cycle.nextMoves (Cycle.safe f) _ l
  | root l r =>
    cases h with
    | next f =>
      obtain ⟨_,d,e⟩ := Cycle.safe f _ l
      rw [e,Last.plugIn]
      exact ⟨_,_,rfl,d,r⟩

theorem run (h : Cycle.Frame m) (r : Red (m ·ₗ u) n) :
    ∃ a b, n = a ·ₗ b ∧ Cycle.Frame a ∧ Red u b := by
  generalize e : m ·ₗ u = t at r
  induction r generalizing m u with
  | refl => exact ⟨_,_,e.symm,h,.refl⟩
  | step q _ ih =>
    cases e
    obtain ⟨_,_,rfl,d,t⟩ := move h q
    obtain ⟨_,_,rfl,a,b⟩ := ih d rfl
    exact ⟨_,_,rfl,a,.step t b⟩

theorem split {Z : Closed} (p : Red (loopZero ·ₗ X ·ₗ Y) Z) :
    ∃ a b, Z = loopZero ·ₗ a ·ₗ b ∧ Red X a ∧ Red Y b := by
  obtain ⟨_,_,rfl,_,u,v⟩ := ClosedChoices.Orbit.separate (inertApp omegaInert _) p
  obtain ⟨_,_,rfl,_,w,t⟩ := ClosedChoices.Orbit.separate omegaInert u
  exact ⟨_,_,by rw [Rigid.eq zero.rigid w],t,v⟩

theorem shape (h : Red (row X i) Y) :
    ∃ a b, Y = loopZero ·ₗ a ·ₗ (b ·ₗ tag i) ∧ Red X a ∧ Cycle.Frame b := by
  obtain ⟨_,_,rfl,p,q⟩ := split h
  obtain ⟨_,_,rfl,f,b⟩ := run .top q
  exact ⟨_,_,by rw [Rigid.eq (normalRigid (tagNormal i)) b],p,f⟩

theorem arg {a b c d : T A} (p : Same loopZero (a ·ₗ b) (c ·ₗ d))
    (q : a ≠ closedIn loopZero) : Same loopZero b d := by
  cases p with
  | app _ k => exact k
  | skip => exact (q rfl).elim

theorem distinct (e : Agree loopZero (row X i) (row Y j)) : i = j := by
  obtain ⟨_,_,r,s,q⟩ := e
  obtain ⟨_,_,rfl,_,h⟩ := shape r
  obtain ⟨_,_,rfl,_,_⟩ := shape s
  have u := arg q (by intro t; cases t)
  have v := arg u (by cases h <;> intro t <;> cases t)
  exact tagInj i j (Change.normalEq zero v (tagNormal i))

theorem infinite (a : Fixed F (row X i)) (b : Fixed F (row Y j)) (d : i ≠ j) :
    Infinite F :=
  Relevant.fixed zero a b (hidden I X i) (simple i) (fun e => d (distinct e))

theorem generator (p : Red U X) (Y : Closed) :
    Universal (loopZero ·ₗ X ·ₗ Y) ∧ ¬ Recurrent (loopZero ·ₗ X ·ₗ Y) := by
  obtain ⟨u,a⟩ := allReducts p
  refine ⟨fun D => generatesLeft (generatesRight (u D)),?_⟩
  intro b
  apply a
  intro Z q
  have r := b _ (Red.app (Red.app .refl q) .refl)
  obtain ⟨_,_,e,t,_⟩ := split r
  cases (app.inj (app.inj e).1).2
  exact t

theorem every (p : Beta (row U i) X) : Universal X ∧ ¬ Recurrent X := by
  apply fromReducts p
  intro Z r
  obtain ⟨_,_,rfl,q,_⟩ := shape r
  exact generator q _

theorem hiddenDifferent (i : Nat) :
    Agree loopZero (row I i) (row K i) ∧ ¬ Beta (row I i) (row K i) := by
  refine ⟨hidden _ _ i,?_⟩
  intro h
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  obtain ⟨_,_,rfl,q,_⟩ := shape r
  obtain ⟨_,_,e,t,_⟩ := shape s
  have a := (app.inj (app.inj e).1).2
  rw [Rigid.eq (normalRigid (show normal (I : Closed) = true from rfl)) q,
    Rigid.eq (normalRigid (show normal (K : Closed) = true from rfl)) t] at a
  cases a

end FrontierResearch.GuardedOccurrences.Control
