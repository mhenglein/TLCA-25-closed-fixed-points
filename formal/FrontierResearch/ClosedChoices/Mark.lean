import FrontierResearch.ClosedChoices.Orbit
import FrontierResearch.ClosedChoices.Escape
import FrontierResearch.JointImages.Main

/-! Arbitrary searchable predicates on inert inputs are realizable
    as the fixedness and periodicity tests of one productive program. -/
namespace FrontierResearch.ClosedChoices.Mark
open T WeakHead Stages Choices Orbit
open Address (Inert inertApp inertRen omegaInert)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open Injective (it Periodic periodicCongr)
open DuplicationGroups.Unary (Productive)
variable {α : Type} {f x y g : T α}

def tag (f x y : T α) :=
  run f (Probes.loopZero ·ₗ x) (Stages.Y ·ₗ (Probes.loopZero ·ₗ y))

theorem zero (α : Type) : Inert (Probes.loopZero : T α) :=
  inertRen omegaInert Empty.elim

theorem good (f : T α) (e : Beta x y) : Beta (f ·ₗ tag f x y) (tag f x y) := by
  have d := (fixedUnroll (Probes.loopZero ·ₗ y)).red.sound
  apply Beta.trans _ (one f _ _).symm
  exact .app .refl (Orbit.congr f _ (d.trans (.app (.app .refl e.symm) .refl)))

theorem necessary (a : Inert f) (k : Nat)
    (e : Beta (it f (k+1) (tag f x y)) (tag f x y)) : Beta x y := by
  let g := Probes.loopZero ·ₗ x
  let h := Probes.loopZero ·ₗ y
  let t := Stages.Y ·ₗ h
  obtain ⟨n,d⟩ := (period (g := g) (x := t) a _).mp e
  rw [←after] at d
  have r := (cancelIter (inertApp (zero α) x) n).mp d
  exact cancelArg (zero α) (cancelOp (inertApp (zero α) x) (inertApp (zero α) y)
    (r.symm.trans (fixedUnroll h).red.sound))

theorem allSteps (g x : Body) : Productive (run fresh g x) := by
  intro i
  induction i generalizing x with
  | zero => exact ⟨_,.refl,.skip⟩
  | succ _ ih =>
    obtain ⟨_,r,v⟩ := ih (g ·ₗ x)
    exact BohmView.Observes.beta ⟨_,Red.app .refl r,.ap (.sym _) .sym v⟩ (one _ _ _).symm

theorem underBinder (p : Body) : Beta (call (lam p)) p := by
  apply Beta.trans Beta.root
  rw [subRen]
  have e : (fun x : Option Empty => plug fresh (Option.map some x)) = var := by
    funext x
    cases x with | none => rfl | some x => cases x
  rw [e,subId]
  exact .refl

def choose (p q : Body) := lam (tag fresh p q)

theorem works (p q : Body) : Productive (call (choose p q)) :=
  fun i => BohmView.Observes.beta (allSteps _ _ i) (underBinder _).symm

theorem mark (p q : Body) (C : Closed) :
    Beta (choose p q ·ₗ C) (tag C (sub (plug C) p) (sub (plug C) q)) := by
  apply Beta.trans Beta.root
  rw [tag,subRun,sub,sub,sub]
  exact .refl

theorem transfer (e : Beta X Y) (d : Fixed C X) : Fixed C Y :=
  (Beta.app .refl e.symm).trans (d.trans e)

theorem realizes {P : Closed → Prop}
    (s : Histories.Search P) (t : DeedBox.Missed.ClosedUnder P) :
    ∃ Y : Closed, Productive (call Y) ∧ (∀ c, P c → Fixed c (Y ·ₗ c)) ∧
      ∀ c, Inert c → (Periodic c (Y ·ₗ c) → P c) := by
  obtain ⟨a,b,h⟩ := JointImages.Main.equation s t
  let Y := choose (call a) (call b)
  have w (c : Closed) : Beta (Y ·ₗ c) (tag c (a ·ₗ c) (b ·ₗ c)) := by
    simpa only [Y,call,sub,cancel,fresh,plug] using mark (call a) (call b) c
  refine ⟨Y,works _ _,fun c v => transfer (w c).symm (good _ ((h c).mp v)),?_⟩
  intro c z v
  obtain ⟨k,e⟩ := periodicCongr .refl (w c) v
  exact (h c).mpr (necessary z k e)

end FrontierResearch.ClosedChoices.Mark
