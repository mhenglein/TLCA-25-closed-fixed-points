import FrontierResearch.FixedTraces.Listed
import FrontierResearch.ClosedChoices.Peel

/-! Connect the open comparison to a count of closed fixed classes.
    Uses the proved finite-family theorem for terms in DeedBox.Missed. -/
namespace FrontierResearch.FixedTraces.Family
open T Stages Demand Descent Choices
open ClosedChoices.Peel (Pass Both)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {Y X F G : Closed} {p : Body} {d : Shorten.Template}

def Agrees (F G : Closed) := ∀ u, Beta (F ·ₗ u) (G ·ₗ u)

def Traces (c : Data) (d : Shorten.Template) :=
  ∃ (h : Body) (a b : Closed),
    Beta (sub (plug a) h) (classifier c) ∧
    Beta (sub (plug b) h) (Shorten.fn d) ∧
    ∀ t, Agrees (sub (plug t) h) (classifier c)

def Chooses (C Y : Closed) :=
  ∀ F, Agrees F C → Fixed F (Y ·ₗ F)

theorem answers (h : Agrees F G) (p : Fixed F X) : Fixed G X :=
  (h _).symm.trans p

theorem actual (h : Traces c d) : Agrees (Shorten.fn d) (classifier c) := by
  obtain ⟨_,_,_,_,b,k⟩ := h
  exact fun u => (Beta.app b.symm .refl).trans (k _ u)

theorem across (fin : ¬ Infinite (classifier c)) (h : Traces c d)
    (choice : Chooses (classifier c) Y) :
    Beta (Y ·ₗ Shorten.fn d) (Y ·ₗ classifier c) := by
  obtain ⟨t,a,b,e,j,u⟩ := h
  have atAll (x) := answers (u x) (choice _ (u x))
  have repr (x) :
      Beta (sub (plug x) (ren some Y ·ₗ t)) (Y ·ₗ sub (plug x) t) := by
    rw [sub,cancel]; exact .refl
  exact (Beta.app .refl j.symm).trans
    ((Listed.same fin repr atAll b a).trans (.app .refl e))

theorem ok (h : Pass Y) : Live (call Y) := by
  refine ⟨Both,ClosedChoices.Peel.toBody h,?_⟩
  intro m a
  obtain ⟨_,l,r⟩ := ClosedChoices.Peel.peel a
  exact ⟨_,r,l.red.sound⟩

theorem run (Y : Closed) (w : Body) : Ans w (call Y) = Y ·ₗ lam w := by
  rw [Ans,call,sub,cancel]; rfl

theorem avoid (f : Fixed (classifier c) X) (off : ¬ Stages.Listed c X)
    (h : Agrees (Shorten.fn d) (classifier c)) (cut : Split (lam (body c)) (lam d) X)
    {p q : Body} (l : Live p) (r : Live q)
    (a : Beta (Ans (lam (body c)) p) X) (b : Beta (Ans (lam d) q) X) : False := by
  have u := Listed.unique f off
  have v : Back (lam d) X := fun y e => u _ ((h y).symm.trans e)
  exact separate u v cut (Listed.binder f) l r a b

theorem force (fin : ¬ Infinite (classifier c)) (h : Traces c d)
    (cut : ∀ u, Fixed (classifier c) u → ¬ Stages.Listed c u →
      Split (lam (body c)) (lam d) u)
    (p : Live (call Y)) (choice : Chooses (classifier c) Y) :
    Stages.Listed c (Y ·ₗ classifier c) := by
  have f := choice (classifier c) (fun _ => .refl)
  apply Classical.byContradiction
  intro off
  exact avoid f off (actual h) (cut _ f off) p p (by rw [run]; exact .refl)
    (by rw [run]; exact across fin h choice)

end FrontierResearch.FixedTraces.Family
