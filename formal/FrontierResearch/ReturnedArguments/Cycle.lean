import FrontierResearch.ReturnedArguments.Last

/-! A root-active return. The loop applied to an argument consumes it every
two head contractions, yet it remains in the final position on every reduct. -/
namespace FrontierResearch.ReturnedArguments.Cycle
open T Last Recurrence Factor
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {m p x y : T A}
local infixl:70 " ·ₗ " => T.app

def half : T A := lam (lam (var (some none) ·ₗ var (some none) ·ₗ var none))

def loop : T A := half ·ₗ half

inductive Frame : T A → Prop where
  | top : Frame loop
  | next {m : T A} : Frame m → Frame (lam (expose m))

def Safe (m : T A) := ∀ t, Par (expose m) t → ∃ p, Frame p ∧ t = expose p

theorem side {u : T (Option A)} (h : ∀ t, Par m t → Frame t)
    (r : Par (ren some m) u) : ∃ p, Frame p ∧ u = ren some p := by
  obtain ⟨_,a,b⟩ := unrenameStep m r
  exact ⟨_,h _ a,b⟩

theorem freshBody (b : T (Option A)) :
    sub (plug (var none)) (ren (Option.map some) b) = b := by
  rw [subRen]
  have f : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
    funext x
    cases x <;> rfl
  rw [f,subId]

theorem topMoves (p : T A) (r : Par loop p) : Frame p := by
  have d : normal (half : T A) = true := rfl
  cases r with
  | app a b =>
    rw [normalRigid d a,normalRigid d b]
    exact .top
  | root a b =>
    rw [normalRigid d b]
    cases T.lam.inj (normalRigid d (.lam a))
    exact Frame.next Frame.top

theorem nextMoves (h : Safe m) (p : T A) (r : Par (lam (expose m)) p) : Frame p := by
  cases r with
  | lam a =>
    obtain ⟨_,g,rfl⟩ := h _ a
    exact .next g

theorem safe (h : Frame m) : Safe m := by
  induction h with
  | top =>
    intro t r
    cases r with
    | app a b =>
      cases b
      obtain ⟨_,d,rfl⟩ := side topMoves a
      exact ⟨_,d,rfl⟩
  | @next m _ ih =>
    intro t r
    cases r with
    | app a b =>
      cases b
      obtain ⟨_,d,rfl⟩ := side (nextMoves ih) a
      exact ⟨_,d,rfl⟩
    | root a b =>
      cases b
      obtain ⟨_,g,rfl⟩ := unrenameStep (expose m) a
      rw [freshBody]
      exact ih _ g

theorem keeps (h : Frame m) : Returns m := by
  intro t r
  generalize e : expose m = u at r
  induction r generalizing m with
  | refl => exact ⟨_,e.symm⟩
  | step a _ ih =>
    cases e
    obtain ⟨_,g,rfl⟩ := safe h _ a
    exact ih g rfl

theorem returns : Returns (loop : T A) := keeps .top

theorem first (x : T A) : WeakHead.Head (loop ·ₗ x) (lam (expose loop) ·ₗ x) :=
  .left .root

theorem second (x : T A) : WeakHead.Head (lam (expose loop) ·ₗ x) (loop ·ₗ x) := by
  have r : WeakHead.Head (lam (expose loop) ·ₗ x) (sub (plug x) (expose loop)) := .root
  rw [plugIn] at r
  exact r

theorem reflects (e : Beta (loop ·ₗ x) (loop ·ₗ y)) : Beta x y :=
  reflect returns returns e


end FrontierResearch.ReturnedArguments.Cycle
