import FrontierResearch.OpenFixedEquations.Recover
import FrontierResearch.UniformViews.Expose

/-! The image of precomposition by a tagged fixed point. Two known
values of a candidate return determine its open head and arity. -/
namespace FrontierResearch.OpenFixedEquations.Image
open T Factor BohmSeed Bohm Probes Engine UniformViews.Spine UniformViews.Expose
set_option autoImplicit false
variable {p : Key}
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open OpenLabels.Wait (slotZero)

def item (p : Key) (H : Closed) : Closed :=
  lam (closedIn H ·ₗ solve p (var none))

def param (p : Key) : Closed :=
  lam (lam (var (some none) ·ₗ solve p (var none)))

theorem applyParam (p : Key) (H : Closed) : Beta (param p ·ₗ H) (item p H) := by
  apply Beta.trans .root
  simp only [sub,solveSub,up,plug,item]
  have e : ren some H = (closedIn H : T (Option Empty)) := by
    rw [closedIn]; congr 1; funext x; cases x
  rw [e]; exact .refl

theorem applyItem (p : Key) (H : Closed) (x : T A) :
    Beta (closedIn (item p H) ·ₗ x) (closedIn H ·ₗ solve p x) := by
  rw [closedIn,item,ren,renAsSub,sub,closedSub,solveSub]
  apply Beta.trans .root
  simp only [sub,closedSub,solveSub,Option.map_none,plug]
  exact .refl

theorem atClosed (p : Key) (H x : Closed) :
    Beta (item p H ·ₗ x) (H ·ₗ solve p x) := by
  have g := applyItem p H x
  rw [closedSelf,closedSelf] at g
  exact g

theorem atConst (p : Key) (H : Closed) : Beta (item p (const H)) (const H) := by
  have p : closedIn (const H) = ren some (const H) := by
    rw [closedIn]; congr 1; funext x; cases x
  have v : ren some (const H) = const (ren some H) := by
    rw [renAsSub,const,sub,shift,← renAsSub]; rfl
  rw [item,p,v]
  exact .lam (constApply _ _)

def In (p : Key) (X : Closed) := ∃ H, Beta X (item p H)

def Hit (p : Key) (R H : Closed) := In p (R ·ₗ H) ∧ Fixed R (item p H)

def Return (p : Key) (R : Closed) :=
  (∀ H, In p (R ·ₗ H)) ∧ ∀ X, In p X → Fixed R X

theorem stable (e : Beta X Y) (a : Fixed R X) : Fixed R Y :=
  (Beta.app .refl e.symm).trans (a.trans e)

theorem full : Return p R ↔ ∀ H, Hit p R H := by
  constructor
  · exact fun r h => ⟨r.1 h,r.2 _ ⟨_,.refl⟩⟩
  exact fun h => ⟨fun x => (h x).1,fun _ ⟨y,e⟩ => stable e.symm (h y).2⟩

def body (R : Closed) := closedIn R ·ₗ var false ·ₗ var true

theorem bodySub (R : Closed) (x y : T A) :
    sub (fill x y) (body R) = closedIn R ·ₗ x ·ₗ y := by
  simp only [body,sub,closedSub]; rfl

theorem atBody (R X : Closed) :
    Beta (sub (fill X omegaTerm) (body R)) (R ·ₗ X ·ₗ omegaTerm) := by
  rw [bodySub,closedSelf]; exact .refl

theorem marked (p : Key) : ¬ Shows (item p omegaTerm ·ₗ omegaTerm) := by
  rw [beta (atClosed _ _ _)]
  rintro ⟨_,r⟩
  exact slotZero UniformViews.Spine.omega _ _ r

theorem force (a : Fixed R (item p omegaTerm)) (b : Fixed R (pad omegaTerm 2)) :
    ∃ m : T Bool, Red (body R) (var false ·ₗ m) := by
  have s : Shows (sub (fill (pad omegaTerm 2) omegaTerm) (body R)) := by
    rw [beta ((atBody _ _).trans ((Beta.app b .refl).trans (constApply _ _)))]
    exact ⟨_,.refl⟩
  have u : ¬ Shows (sub (fill (item p omegaTerm) omegaTerm) (body R)) := by
    rw [beta ((atBody _ _).trans (Beta.app a .refl))]
    exact marked _
  obtain ⟨i,k,h⟩ := varied s u
  cases i with
  | true =>
    have t := (count (j := 0) h (fill (pad omegaTerm 2) omegaTerm) rfl).mp s
    omega
  | false =>
    have t := (count (j := 2) h (fill (pad omegaTerm 2) omegaTerm) rfl).mp s
    obtain ⟨_,r,g⟩ := h
    have d : k = 0 ∨ k = 1 := by omega
    rcases d with rfl|rfl
    · cases g
      exact (u ⟨_,subRed _ r⟩).elim
    cases g with
    | push f => cases f; exact ⟨_,r⟩

theorem one {m : T Bool} (r : Red (body R) (var false ·ₗ m)) (x y : T A) :
    Beta (closedIn R ·ₗ x ·ₗ y) (x ·ₗ sub (fill x y) m) := by
  rw [← bodySub]; exact (subRed _ r).sound

end FrontierResearch.OpenFixedEquations.Image
