import FrontierResearch.ClosedChoices.Mark

/-! A rigid head, three free arguments and the two exceptional forms
    of a template. The guard index is chosen before tying the list. -/
namespace FrontierResearch.FiniteTemplates.Guard
open T WeakHead Bohm BohmSeed Recurrence Address ClosedChoices.Orbit
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

def guard (i : Nat) : T α := Probes.loopZero ·ₗ tag i

theorem guardRen (i : Nat) (g : α → δ) : ren g (guard i) = guard i := by
  simp only [guard,Probes.loopZero,ren,tagRen]

theorem guardSub (i : Nat) (s : α → T δ) : sub s (guard i) = guard i := by
  simp only [guard,Probes.loopZero,sub,tagSub]

theorem inert (i : Nat) : Inert (guard i : T α) :=
  inertApp (ClosedChoices.Mark.zero _) _

theorem rigid (i : Nat) : Rigid (guard i : T α) := by
  have a : Rigid (Probes.loopZero : T α) :=
    Probes.inertRigid (s := fun _ : Unit => Probes.loopZero)
      (fun _ => .inr rfl) ()
  intro _ r
  cases r with
  | app l u => rw [a l,(rigidLam (rigidSpine _ i)) u]; rfl

theorem parts (h : Red (guard i ·ₗ m) n) : ∃ y, n = guard i ·ₗ y ∧ Red m y := by
  obtain ⟨_,y,rfl,_,a,b⟩ := separate (inert _) h
  exact ⟨y,by rw [Rigid.eq (rigid _) a],b⟩

inductive Name where | op | first | second
abbrev Body := T Name
def f : Body := var .op
def a : Body := var .first
def b : Body := var .second

def args (C A B : Closed) : Name → Closed
  | .op => C
  | .first => A
  | .second => B

def call (Y : Closed) := (closedIn Y ·ₗ f ·ₗ a ·ₗ b : Body)

theorem fill (Y C A B : Closed) :
    sub (args C A B) (call Y) = Y ·ₗ C ·ₗ A ·ₗ B := by
  rw [call,sub,sub,sub,closedSub,closedSelf]
  rfl

def High (p : Body) := ∃ k, Beta p (it f k b)
def Bad (i : Nat) (p : Body) := ∃ k u, Beta p (it f k (guard i ·ₗ u))
def Safe (i : Nat) (p : Body) := ¬ High p ∧ ¬ Bad i p

variable {p q : Body}

theorem safeBeta (h : Safe i p) (e : Beta p q) : Safe i q := by
  constructor
  · rintro ⟨k,u⟩; exact h.1 ⟨k,e.trans u⟩
  · rintro ⟨k,x,u⟩; exact h.2 ⟨k,x,e.trans u⟩

theorem tail (h : Safe i (f ·ₗ q)) : Safe i q := by
  constructor
  · rintro ⟨k,u⟩; exact h.1 ⟨k+1,.app .refl u⟩
  · rintro ⟨k,x,u⟩; exact h.2 ⟨k+1,x,.app .refl u⟩

theorem fv : Inert f := by
  intro _ d
  cases Rigid.eq (rigidSpine Name.op 0) d

theorem mismatch {x y : Body} : ¬ Beta (f ·ₗ x) (guard i ·ₗ y) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := parts r
  obtain ⟨_,_,d,_,u,_⟩ := separate fv l
  rw [Rigid.eq (rigidSpine Name.op 0) u] at d
  cases d

theorem unique (h : Bad i p) (g : Bad j p) : i = j := by
  obtain ⟨k,x,u⟩ := h
  obtain ⟨l,y,v⟩ := g
  have e := u.symm.trans v
  clear u v
  induction k generalizing l with
  | zero =>
    cases l with
    | zero =>
      obtain ⟨_,a,d⟩ := churchRosser.mp e
      obtain ⟨_,rfl,_⟩ := parts a
      obtain ⟨_,w,_⟩ := parts d
      exact tagInj _ _ (T.app.inj (T.app.inj w).1).2
    | succ _ => exact (mismatch e.symm).elim
  | succ k ih =>
    cases l with
    | zero => exact (mismatch e).elim
    | succ l => exact ih l (cancelArg fv e)

theorem bound (p : Body) : ∃ n, ∀ i, n ≤ i → ¬ Bad i p := by
  by_cases h : ∃ j, Bad j p
  · obtain ⟨j,t⟩ := h
    exact ⟨j+1,fun _ e u => Nat.not_succ_le_self _ (unique u t ▸ e)⟩
  · exact ⟨0,fun i _ u => h ⟨i,u⟩⟩

theorem fresh (l : List Closed) : ∃ i, ∀ y ∈ l, ¬ Bad i (call y) := by
  suffices ∃ n, ∀ i, n ≤ i → ∀ y ∈ l, ¬ Bad i (call y) by
    obtain ⟨n,u⟩ := this
    exact ⟨n,u n (Nat.le_refl _)⟩
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons y t ih =>
    obtain ⟨n,r⟩ := ih
    obtain ⟨m,h⟩ := bound (call y)
    refine ⟨max n m,fun i w x e => ?_⟩
    rcases List.mem_cons.mp e with rfl|d
    · exact h i (Nat.le_trans (Nat.le_max_right _ _) w)
    · exact r i (Nat.le_trans (Nat.le_max_left _ _) w) _ d

end FrontierResearch.FiniteTemplates.Guard
