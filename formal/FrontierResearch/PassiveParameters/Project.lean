import FrontierResearch.PassiveParameters.Preserve

namespace FrontierResearch.PassiveParameters.Project
open T Relevant Bohm OpenLabels.Wait Frames Preserve
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

theorem closeInj (e : (closedIn U : T A) = closedIn V) : U = V := by
  have q := congrArg (sub fun _ => ident) e
  rw [closedSub,closedSub,closedSelf,closedSelf] at q
  exact q

theorem tagInj (e : (tag U : T A) = tag V) : U = V := by
  have q := lam.inj (app.inj e).2
  change ren some (closedIn U : T A) = ren some (closedIn V) at q
  rw [closeRen,closeRen] at q
  exact closeInj q

theorem noSplit (s : Zeros S) (g : Frame S X n c) (e : m ·ₗ n = tag V) : False := by
  have u : n = lam (ren some (closedIn V : T A)) := (app.inj e).2
  rw [u] at g
  have v := (lamView s g).1
  rw [closeRen] at v
  exact closedUnused _ _ v

theorem read (s : Zeros S) (f : Frame S X m b) (k : b) (e : m = tag V) :
    Beta X V := by
  cases f with
  | leaf | slot => exact k.elim
  | ink h => rw [← tagInj e]; exact h
  | ap _ g => exact (noSplit s g e).elim
  | bind => cases e

/-- At the first opposing parameter boundary, the entire marked
subframe is a presentation of the opposing closed parameter. -/
theorem project (s : Zeros S) (r : Zeros R) (ne : ¬ Beta X Y)
    (f : Frame S X m b) (k : b) (g : Frame R Y n c) (e : m = n) :
    ∃ U, R U ∧ Visible S X U := by
  induction f generalizing c with
  | leaf | slot => exact k.elim
  | @ink A W h =>
    cases g with
    | slot a => exact ⟨_,a,A,_,e ▸ Frame.ink h,k⟩
    | ink a =>
      have q := tagInj e
      subst W
      exact (ne (h.trans a.symm)).elim
    | ap _ t => exact (noSplit r t e.symm).elim
    | leaf | bind => cases e
  | @ap A l t i j a d ih jh =>
    cases g with
    | slot z => exact ⟨_,z,A,_,e ▸ Frame.ap a d,k⟩
    | ap p q =>
      exact k.elim (fun u => ih u p (app.inj e).1) (fun u => jh u q (app.inj e).2)
    | ink => exact (noSplit s d e).elim
    | leaf | bind => cases e
  | @bind A l i a d ih =>
    cases g with
    | slot z => exact ⟨_,z,A,_,e ▸ Frame.bind a d,k⟩
    | bind _ v => exact ih k v (lam.inj e)
    | leaf | ap | ink => cases e

end FrontierResearch.PassiveParameters.Project
