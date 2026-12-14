import FrontierResearch.Shorten

/-! Arguments behind operators that cannot reach a binder. The index counts
exterior arguments, and the chosen term may be open. -/
namespace FrontierResearch.HiddenDemand.Slot
open T WeakHead
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {m p x y z u v : T A}

def Stuck (m : T A) := ∀ a, ¬ Red m (lam a)

theorem later (h : Stuck m) (r : Red m p) : Stuck p :=
  fun a k => h a (r.trans k)

theorem change (h : Stuck m) (r : Beta m p) : Stuck p := by
  intro a e
  obtain ⟨_,l,b⟩ := churchRosser.mp (r.trans e.sound)
  obtain ⟨_,eq,_⟩ := Shorten.binder b
  cases eq
  exact h _ l

inductive At : Nat → T A → T A → Prop where
  | here {f a : T A} : Stuck f → At 0 (app f a) a
  | out {k : Nat} {f a b : T A} : At k f a → At (k+1) (app f b) a

theorem unique (h : At i m x) (g : At i m y) : x = y := by
  induction h with
  | here => cases g; rfl
  | out _ ih => cases g with | out e => exact ih e

theorem par (h : At i m x) (g : Par m p) : ∃ y, At i p y ∧ Par x y := by
  induction h generalizing p with
  | here b =>
    cases g with
    | root => exact (b _ .refl).elim
    | app l r => exact ⟨_,.here (later b (.step l .refl)), r⟩
  | out b ih =>
    cases g with
    | root => cases b
    | app l _ =>
      obtain ⟨_,d,e⟩ := ih l
      exact ⟨_,.out d,e⟩

theorem red (h : At i m x) (g : Red m p) : ∃ y, At i p y ∧ Red x y := by
  induction g generalizing x with
  | refl => exact ⟨_,h,.refl⟩
  | step a _ ih =>
    obtain ⟨_,d,e⟩ := par h a
    obtain ⟨_,s,t⟩ := ih d
    exact ⟨_,s,.step e t⟩

theorem head (h : At i m x) (g : WeakHead.Head m p) : At i p x := by
  induction h generalizing p with
  | here b =>
    cases g with
    | root => exact (b _ .refl).elim
    | left l => exact .here (later b (.step l.par .refl))
  | out b ih =>
    cases g with
    | root => cases b
    | left l => exact .out (ih l)

theorem path (h : At i m x) (g : Path m p) : At i p x := by
  induction g with
  | refl => exact h
  | step a _ ih => exact ih (head h a)

theorem compare (g : Path z u) (f : Path z v) : Path u v ∨ Path v u := by
  induction g with
  | refl => exact .inl f
  | step a t ih =>
    cases f with
    | refl => exact .inr (.step a t)
    | step b s =>
      cases a.det b
      exact ih s

/-- The endpoints of the projected prefixes can differ. At the selected
    position their terms are literally equal. The two residual paths
    restrict to reductions of the original arguments to that very term. -/
theorem meet (a : At i m x) (b : At i p y) (l : Red m u) (r : Red p v)
    (g : Path z u) (f : Path z v) :
    ∃ w, At i u w ∧ At i v w ∧ Red x w ∧ Red y w := by
  obtain ⟨j,h,s⟩ := red a l
  obtain ⟨k,d,t⟩ := red b r
  have eq : j = k := by
    rcases compare g f with e | e
    · exact unique (path h e) d
    · exact unique h (path d e)
  cases eq
  exact ⟨_,h,d,s,t⟩


end FrontierResearch.HiddenDemand.Slot
