import FrontierResearch.OpenFixedEquations.Kernel

/-! Application at a chosen value is well defined on the image. Realization
by a closed term is equivalent to interpolation at two named points. -/
namespace FrontierResearch.OpenFixedEquations.Evaluate
open T Factor BohmSeed Bohm Probes Engine Image UniformViews.Spine UniformViews.Expose
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ClosedChoices.Orbit (cancelArg)
open Address (omegaInert)
variable {p : Key} {D : Closed}

def At (p : Key) (X D H : Closed) :=
  Beta (D ·ₗ item p H) (H ·ₗ X)

def Admits (p : Key) (X : Closed) := ∃ t : Closed, Beta (solve p t) X

theorem wellDefined (v : Generic.Solution p X) (h : Beta (item p H) (item p G)) :
    Beta (H ·ₗ X) (G ·ₗ X) := by
  let c (a : Closed) : T (Option Empty) := closedIn a ·ₗ var none
  have e (a : Closed) : Beta (Generic.test p (c a)) (closedIn (item p a) ·ₗ var none) := by
    simp only [Generic.test,c,sub,closedSub,Generic.extend]
    exact (applyItem _ _ _).symm
  have d := Generic.transfer ((e H).trans ((Beta.app (weaken h Empty.elim) .refl).trans
    (e G).symm)) v (fun i => nomatch i)
  simp only [c,sub,closedSub,Generic.extend,closedSelf] at d
  exact d

def body (D : Closed) := closedIn D ·ₗ var ()

theorem actAt (D H : Closed) : sub (fun _ => H) (body D) = D ·ₗ H := by
  rw [body,sub,closedSub,closedSelf]; rfl

theorem extract (a : At p X D omegaTerm) (b : At p X D (pad omegaTerm 2)) :
    Admits p X := by
  have s : Shows (sub (fun _ => pad omegaTerm 2) (body D)) := by
    rw [actAt]
    change Shows (D ·ₗ const (pad omegaTerm 1))
    rw [beta ((Beta.app .refl (atConst p (pad omegaTerm 1)).symm).trans
      (b.trans (constApply _ _)))]
    exact ⟨_,.refl⟩
  have t : ¬ Shows (sub (fun _ => item p omegaTerm) (body D)) := by
    rw [actAt,beta a]
    rintro ⟨_,v⟩
    exact OpenLabels.Wait.slotZero UniformViews.Spine.omega _ _ v
  obtain ⟨_,k,h⟩ := varied s t
  have w := (count (j := 2) h (fun _ => pad omegaTerm 2) rfl).mp s
  obtain ⟨_,r,g⟩ := h
  have j : k = 0 ∨ k = 1 := by omega
  rcases j with rfl|rfl
  · cases g
    exact (t ⟨_,subRed _ r⟩).elim
  cases g with
  | @push _ _ m f =>
    cases f
    let u := sub (fun _ => item p omegaTerm) m
    have z := (subRed (fun _ => item p omegaTerm) r).sound
    rw [actAt] at z
    exact ⟨u,cancelArg omegaInert ((atClosed p omegaTerm u).symm.trans (z.symm.trans a))⟩

theorem realize (h : Admits p X) : ∃ D, ∀ H, At p X D H := by
  obtain ⟨u,w⟩ := h
  refine ⟨lam (var none ·ₗ ren some u),?_⟩
  intro H
  apply Beta.trans .root
  rw [sub,cancel]
  exact (atClosed p H _).trans (.app .refl w)

theorem pair :
    (∃ D, At p X D omegaTerm ∧ At p X D (pad omegaTerm 2)) ↔ ∃ D, ∀ H, At p X D H :=
  ⟨fun ⟨_,a,b⟩ => realize (extract a b),fun ⟨_,h⟩ => ⟨_,h _,h _⟩⟩

theorem criterion : (∃ D, ∀ H, At p X D H) ↔ Admits p X :=
  ⟨fun ⟨_,h⟩ => extract (h _) (h _),realize⟩


end FrontierResearch.OpenFixedEquations.Evaluate
