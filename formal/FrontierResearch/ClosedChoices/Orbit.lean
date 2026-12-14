import FrontierResearch.Address
import FrontierResearch.ClosedChoices.Peel

/-! For an inert operator equality of two tagged outputs is exactly
    merging of the tag orbits at a common iteration. -/
namespace FrontierResearch.ClosedChoices.Orbit
open T WeakHead Stages Choices Address Recurrence
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open Injective (it)
variable {α δ : Type} {f g x y m n : T α}

def core (f g u : T α) :=
  lam (w f ·ₗ (w u ·ₗ w u ·ₗ (w g ·ₗ var none)))
def half (f g : T α) := lam (core (w f) (w g) (var none))
def run (f g x : T α) := half f g ·ₗ half f g ·ₗ x

theorem subRun (s : α → T δ) (f g x : T α) :
    sub s (run f g x) = run (sub s f) (sub s g) (sub s x) := by
  simp only [run,half,core,w,sub,BohmSeed.shift,up]

theorem enter (f g : T α) :
    WeakHead.Head (half f g ·ₗ half f g) (core f g (half f g)) := by
  apply fire
  simp only [core,sub,w,BohmSeed.shift,up,plug,cancel]

theorem leave (f g x : T α) : WeakHead.Head (core f g (half f g) ·ₗ x)
    (f ·ₗ run f g (g ·ₗ x)) := by
  apply fire
  simp only [sub,w,plug,cancel]
  rfl

theorem one (f g x : T α) : Beta (run f g x) (f ·ₗ run f g (g ·ₗ x)) :=
  (Beta.app (enter f g).par.sound .refl).trans (leave f g x).par.sound

theorem congr (f g : T α) (e : Beta x y) : Beta (run f g x) (run f g y) := .app .refl e

theorem separate (a : Inert f) (h : Red (f ·ₗ x) m) :
    ∃ u v, m = u ·ₗ v ∧ Inert u ∧ Red f u ∧ Red x v := by
  generalize e : f ·ₗ x = t at h
  induction h generalizing f x with
  | refl => exact ⟨_,_,e.symm,a,.refl,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | root => exact (a _ .refl).elim
    | app l r =>
      obtain ⟨_,_,b,d,t,s⟩ := ih (inertStep a l) rfl
      exact ⟨_,_,b,d,.step l t,.step r s⟩

theorem cancelArg (a : Inert f) (b : Beta (f ·ₗ x) (f ·ₗ y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  obtain ⟨_,_,rfl,_,_,u⟩ := separate a l
  obtain ⟨_,_,e,_,_,v⟩ := separate a r
  cases (app.inj e).2
  exact u.sound.trans v.sound.symm

theorem active {b : T (Option α)} (p : Red m (lam b)) (r : Red m n) : ¬ Inert n := by
  intro h
  obtain ⟨_,l,t⟩ := churchRosser.mp (p.sound.symm.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  exact h _ t
theorem split (z : Inert f) (h : Red (run f g x) m) :
    ∃ u v, m = u ·ₗ v ∧ ((¬ Inert u) ∧ Red x v ∨ Inert u ∧ Red (run f g (g ·ₗ x)) v) := by
  rcases Shorten.expose (.left (enter f g)) h with k|k
  · cases k with
    | app d r => exact ⟨_,_,rfl,.inl ⟨active (.step (enter f g).par .refl) d.red,r⟩⟩
  rcases Shorten.expose (leave f g x) k with j|j
  · cases j with
    | app d r => exact ⟨_,_,rfl,.inl ⟨active (m := core f g (half f g)) .refl d.red,r⟩⟩
  obtain ⟨_,_,e,u,_,v⟩ := separate z j
  exact ⟨_,_,e,.inr ⟨u,v⟩⟩

theorem liftStep (g x : T α) (i : Nat) : it g i (g ·ₗ x) = it g (i+1) x := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg (T.app g) ih

theorem earlier {x y m : T α} (a : Inert f)
    (l : Red (run f g x) m) (r : Red (run f g y) m) :
    ∃ n, Beta (it g n x) (it g n y) := by
  obtain ⟨u,v,e₀,b⟩ := split a l
  have lt : nodes v < nodes m := by rw [e₀,nodes]; omega
  obtain ⟨_,_,e,d⟩ := split a r
  obtain ⟨rfl,rfl⟩ := app.inj (e₀.symm.trans e)
  rcases b with ⟨j,p⟩|⟨j,p⟩ <;> rcases d with ⟨k,q⟩|⟨k,q⟩
  · exact ⟨0,p.sound.trans q.sound.symm⟩
  · exact (j k).elim
  · exact (k j).elim
  obtain ⟨n,t⟩ := earlier a p q
  rw [liftStep,liftStep] at t
  exact ⟨_,t⟩
termination_by nodes m
decreasing_by exact lt

theorem merge (a : Inert f) : Beta (run f g x) (run f g y) ↔
    ∃ n, Beta (it g n x) (it g n y) := by
  constructor
  · intro b
    obtain ⟨_,l,r⟩ := churchRosser.mp b
    exact earlier a l r
  rintro ⟨n,e⟩
  induction n generalizing x y with
  | zero => exact congr f g e
  | succ n ih =>
    rw [← liftStep,← liftStep] at e
    exact (one _ _ _).trans ((Beta.app .refl (ih e)).trans (one _ _ _).symm)

theorem expand (f g x : T α) (k : Nat) :
    Beta (run f g x) (it f k (run f g (it g k x))) := by
  induction k generalizing x with
  | zero => exact .refl
  | succ k ih =>
    have e := ih (g ·ₗ x)
    rw [liftStep] at e
    exact (one _ _ _).trans (.app .refl e)

theorem cancelIter (z : Inert f) (k : Nat) :
    Beta (it f k x) (it f k y) ↔ Beta x y := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ⟨fun h => ih.mp (cancelArg z h),fun h => .app .refl (ih.mpr h)⟩

theorem after (f x : T α) (i k : Nat) : it f i (it f k x) = it f (i+k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [it,liftStep,it,ih]
    rfl

theorem period (z : Inert f) (k : Nat) :
    Beta (it f k (run f g x)) (run f g x) ↔
    ∃ n, Beta (it g n x) (it g (n+k) x) := by
  have b := expand f g x k
  have e := merge (g := g) (x := x) (y := it g k x) z
  simp only [after] at e
  exact ⟨fun h => e.mp ((cancelIter z k).mp (h.trans b)),
    fun h => ((cancelIter z k).mpr (e.mpr h)).trans b.symm⟩

theorem periodic (z : Inert C) : Injective.Periodic C (run C Y X) ↔ Histories.Repeats Y X := by
  constructor
  · rintro ⟨j,p⟩
    obtain ⟨i,d⟩ := (period z _).mp p
    exact ⟨i,j,d⟩
  rintro ⟨i,j,d⟩
  exact ⟨j,(period z _).mpr ⟨i,d⟩⟩

theorem fixed (z : Inert C) : Fixed C (run C Y X) ↔ Histories.Ends Y X := by
  rw [Histories.endsIff]
  exact (period (x := X) (g := Y) z 1).trans
    ⟨fun ⟨i,e⟩ => ⟨i,e.symm⟩,fun ⟨i,e⟩ => ⟨i,e.symm⟩⟩
theorem cancelOp (a : Inert f) (b : Inert g) (h : Beta (f ·ₗ x) (g ·ₗ y)) : Beta f g := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,_,rfl,_,u,_⟩ := separate a l
  obtain ⟨_,_,e,_,v,_⟩ := separate b r
  cases (app.inj e).1
  exact u.sound.trans v.sound.symm

end FrontierResearch.ClosedChoices.Orbit
