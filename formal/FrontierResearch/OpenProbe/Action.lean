import FrontierResearch.OpenProbe.Cut

/-! The closed operator λh x. F (h (R x)). A fixed function
    must equal an abstraction in β, not just satisfy its instances. -/
namespace FrontierResearch.OpenProbe.Action
open T Factor BohmSeed Bohm Cancel
open Injective (it itSub)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n : T A} {F R U : Closed}

theorem closedRen (X : Closed) (f : A → B) : ren f (closedIn X) = closedIn X := by
  rw [renAsSub,closedSub]

theorem stepRight (f x : T A) (n : Nat) :
    it f n (f ·ₗ x) = it f (n+1) x := by
  induction n with
  | zero => rfl
  | succ _ h => exact congrArg (app f) h

theorem itArg (f : T A) (k : Nat) (h : Beta m n) : Beta (it f k m) (it f k n) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .app .refl ih

def action (F R : Closed) : Closed :=
  lam (lam (closedIn F ·ₗ (var (some none) ·ₗ (closedIn R ·ₗ var none))))

def body (F R : Closed) (u : T A) :=
  closedIn F ·ₗ (ren some u ·ₗ (closedIn R ·ₗ var none))

theorem first (F R : Closed) (u : T A) :
    Beta (closedIn (action F R) ·ₗ u) (lam (body F R u)) := by
  rw [closedIn,action]
  simp only [ren,closedRen,Option.map_none,Option.map_some]
  apply Beta.trans Beta.root
  simp only [sub,closedSub,body,up,plug]
  exact .refl

theorem firstClosed (F R U : Closed) :
    Beta (action F R ·ₗ U) (lam (body F R U)) := by
  have h := first F R U
  rw [closedSelf] at h
  exact h

theorem both (F R : Closed) (u x : T A) :
    Beta (closedIn (action F R) ·ₗ u ·ₗ x)
      (closedIn F ·ₗ (u ·ₗ (closedIn R ·ₗ x))) := by
  apply (Beta.app (first F R u) .refl).trans
  apply Beta.trans Beta.root
  simp only [body,sub,closedSub,plug,cancel]
  exact .refl

theorem power (F R : Closed) (u x : T A) (k : Nat) :
    Beta (it (closedIn (action F R)) k u ·ₗ x)
      (it (closedIn F) k (u ·ₗ it (closedIn R) k x)) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    apply (both F R _ x).trans
    have t := ih (closedIn R ·ₗ x)
    rw [stepRight] at t
    exact .app .refl t

theorem openAt (p : Fixed (action F R) U) (x : T A) (k : Nat) :
    Beta (closedIn U ·ₗ x)
      (it (closedIn F) k (closedIn U ·ₗ it (closedIn R) k x)) := by
  have h := weaken (Tail.fixedIter p k) (Empty.elim : Empty → A)
  change Beta (closedIn (it (action F R) k U)) (closedIn U) at h
  rw [liftIt] at h
  exact (Beta.app h.symm .refl).trans (power F R _ _ k)

end FrontierResearch.OpenProbe.Action
