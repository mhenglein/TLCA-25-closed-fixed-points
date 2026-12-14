import FrontierResearch.HiddenDemand.Slot

/-! Use a fresh variable to recognize functions that keep returning the last
argument in exactly that position, possibly after consuming it. -/
namespace FrontierResearch.ReturnedArguments.Last
open T WeakHead
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {m p x y u v z : T A} {a : T (Option A)}
local infixl:70 " ·ₗ " => T.app

def expose (m : T A) := ren some m ·ₗ var none

def Returns (m : T A) := ∀ t, Red (expose m) t → ∃ p, t = expose p

theorem preserve (h : Returns m) (r : Red (expose m) (expose p)) : Returns p :=
  fun t g => h t (r.trans g)

theorem forward (h : Returns m) (r : Red m p) : Returns p :=
  preserve h (Red.app (r.map (fun j => j.rename some)) .refl)

theorem fresh (a : T (Option A)) : Red (expose (lam a)) a := by
  have e : sub (plug (var none)) (ren (Option.map some) a) = a := by
    rw [subRen]
    have f : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
      funext x
      cases x <;> rfl
    rw [f, subId]
  have t : Red (expose (lam a)) (sub (plug (var none)) (ren (Option.map some) a)) :=
    .step (.root (.refl _) (.refl _)) .refl
  rw [e] at t
  exact t

theorem body (h : Returns (lam a)) {b : T (Option A)} (g : Red a b) :
    ∃ p, b = expose p ∧ Returns p := by
  have r := (fresh a).trans g
  obtain ⟨p,e⟩ := h _ r
  subst b
  exact ⟨_,rfl,preserve h r⟩

theorem plugIn (m x : T A) : sub (plug x) (expose m) = m ·ₗ x := by
  rw [expose, sub, cancel]
  rfl

theorem par (h : Returns m) (r : Par (m ·ₗ x) u) :
    ∃ p y, u = p ·ₗ y ∧ Returns p ∧ Par x y := by
  cases r with
  | app l r => exact ⟨_,_,rfl,forward h (.step l .refl),r⟩
  | root l r =>
    obtain ⟨p,e,g⟩ := body h (.step l .refl)
    rw [e, plugIn]
    exact ⟨_,_,rfl,g,r⟩

theorem red (h : Returns m) (r : Red (m ·ₗ x) u) :
    ∃ p y, u = p ·ₗ y ∧ Returns p ∧ Red x y := by
  generalize e : m ·ₗ x = t at r
  induction r generalizing m x with
  | refl => exact ⟨_,_,e.symm,h,.refl⟩
  | step l _ ih =>
    cases e
    obtain ⟨_,_,rfl,g,f⟩ := par h l
    obtain ⟨_,_,k,i,j⟩ := ih g rfl
    exact ⟨_,_,k,i,.step f j⟩


theorem head (h : Returns m) (r : WeakHead.Head (m ·ₗ x) u) :
    ∃ p, u = p ·ₗ x ∧ Returns p := by
  cases r with
  | left l => exact ⟨_,rfl,forward h (.step l.par .refl)⟩
  | root =>
    obtain ⟨_,e,g⟩ := body h .refl
    rw [e, plugIn]
    exact ⟨_,rfl,g⟩

theorem path (h : Returns m) (r : Path (m ·ₗ x) u) :
    ∃ p, u = p ·ₗ x ∧ Returns p := by
  generalize e : m ·ₗ x = t at r
  induction r generalizing m with
  | refl => exact ⟨_,e.symm,h⟩
  | step l _ ih =>
    cases e
    obtain ⟨_,rfl,g⟩ := head h l
    exact ih g rfl

theorem meet (a : Returns m) (b : Returns p) (l : Red (m ·ₗ x) u) (r : Red (p ·ₗ y) v)
    (g : Path z u) (f : Path z v) :
    ∃ j k w, u = j ·ₗ w ∧ v = k ·ₗ w ∧ Red x w ∧ Red y w := by
  obtain ⟨j,t,rfl,h,s⟩ := red a l
  obtain ⟨k,w,rfl,d,q⟩ := red b r
  have e : t = w := by
    rcases HiddenDemand.Slot.compare g f with e | e
    · obtain ⟨_,i,_⟩ := path h e
      exact (app.inj i).2.symm
    · obtain ⟨_,i,_⟩ := path d e
      exact (app.inj i).2
  cases e
  exact ⟨_,_,_,rfl,rfl,s,q⟩

theorem reflect (a : Returns m) (b : Returns p) (e : Beta (m ·ₗ x) (p ·ₗ y)) :
    Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,_,s⟩ := red a l
  obtain ⟨_,_,i,_,q⟩ := red b r
  cases (app.inj i).2
  exact s.sound.trans q.sound.symm


end FrontierResearch.ReturnedArguments.Last
