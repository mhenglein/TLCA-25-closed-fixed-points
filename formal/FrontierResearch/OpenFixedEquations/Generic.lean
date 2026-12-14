import FrontierResearch.OpenFixedEquations.Replay

/-! Testing an equation at a fresh tag transfers to arbitrary solutions.
Distinct keys can be read simultaneously, subject to validity at the argument. -/
namespace FrontierResearch.OpenFixedEquations.Generic
open T Factor BohmSeed Bohm Recurrence Probes Engine Parse FiniteSections.Live OpenFixedEquations.Choices
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B D : Type} {a b : T A} {z : A} {e : Reading} {p q : Key}

def Solution (p : Key) (x : T A) := Beta (act p x) x

theorem interpret (p : Key) {x : T B} (h : Valid e x) :
    Beta (out p (mark e p p x)) (useAt (e p) x) :=
  (read p _).trans ((actCongr (q := p) ⟨.refl,.refl⟩ (h.1 p)).trans (h.1 p))

theorem atFocus (h : Solution p a) :
    Beta (out p (mark (focus p) p p a)) a := by
  have g := interpret p (focusValid h)
  rw [here (p := p) (q := p) ⟨.refl,.refl⟩] at g
  exact g

theorem simultaneous (u : A → Key) (a b : T A)
    (h : Beta (sub (fun i => solve (u i) (var ())) a) (sub (fun i => solve (u i) (var ())) b))
    {x : T B} (f : Valid e x) :
    Beta (sub (fun i => useAt (e (u i)) x) a) (sub (fun i => useAt (e (u i)) x) b) := by
  have g (m : T A) := Parse.lift m (s := fun i => solve (u i) (var ()))
    (t := fun i => out (u i) (mark e (u i) (u i) (var ()))) (fun i => solver _ _ _)
  have w := Replay.reflect (g a) (g b) h (fun _ => x) f
  simp only [subSub,outSub,markSub,sub] at w
  have j (m : T A) := betaSub (s := fun i => out (u i) (mark e (u i) (u i) x))
    (t := fun i => useAt (e (u i)) x) (fun i => interpret (u i) f) m
  exact (j a).symm.trans (w.trans (j b))

def extend (x : T B) (f : A → T B) : Option A → T B
  | none => x
  | some j => f j

def test (p : Key) (a : T (Option A)) :=
  sub (extend (solve p (var none)) (fun j => var (some j))) a

noncomputable def script (p : Key) (a : T (Option A)) :=
  sub (extend (out p (mark (focus p) p p (var none))) (fun j => var (some j))) a

theorem readTest (p : Key) (a : T (Option A)) :
    Read (focus p) none (test p a) (script p a) := by
  apply Parse.lift
  rintro (_|j)
  · exact solver _ _ _
  exact .raw (by simp)

theorem replace (a : T (Option A)) {x : T B} (h : Solution p x) (r : A → T B) :
    Beta (sub (extend x r) (script p a)) (sub (extend x r) a) := by
  rw [script,subSub]
  apply betaSub
  rintro (_|j)
  · rw [extend,outSub,markSub]
    exact atFocus h
  exact .refl

theorem transfer {a b : T (Option A)} (h : Beta (test p a) (test p b))
    {x : T B} (f : Solution p x) (r : A → T B) :
    Beta (sub (extend x r) a) (sub (extend x r) b) := by
  have w := Replay.reflect (readTest p a) (readTest p b) h (extend x r) (focusValid f)
  exact (replace a f r).symm.trans (w.trans (replace b f r))

theorem universal (p : Key) (a b : T (Option A)) :
    Beta (test p a) (test p b) ↔ ∀ {D : Type} (x : T D), Solution p x →
      ∀ r : A → T D, Beta (sub (extend x r) a) (sub (extend x r) b) := by
  constructor
  · exact fun h _ _ f r => transfer h f r
  exact fun h => h _ (fixes p (var none)) (fun j => var (some j))


end FrontierResearch.OpenFixedEquations.Generic
