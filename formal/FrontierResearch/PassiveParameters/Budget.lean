import FrontierResearch.PassiveParameters.Collapse
import FrontierResearch.FastestPoint.Development

namespace FrontierResearch.PassiveParameters.Budget
open T Relevant Bohm OpenLabels.Wait Frames Preserve Project Collapse Directed.Budget FastestPoint.Development
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

variable {i j : Nat}

/-- States are written terms. Only the surrounding pool is closed under reduction. -/
def closure (S : Closed → Prop) (V : Closed) := ∃ U, S U ∧ Red U V
def after (S : Closed → Prop) (i : Nat) (V : Closed) := ∃ U, S U ∧ Rounds i U V

theorem pool (s : Zeros S) : Pool (closure S) where
  zero := by
    rintro _ ⟨U,h,r⟩ t q
    exact s h t (r.trans q)
  stays := by
    rintro _ _ ⟨U,h,r⟩ q
    exact ⟨U,h,r.trans q⟩

theorem atRound (s : Zeros S) (i : Nat) : Zeros (after S i) := by
  rintro _ ⟨U,h,r⟩
  exact (pool s).zero ⟨U,h,erase r⟩

theorem track (s : Zeros S) (f : Frame S X m b) (p : Rounds i m n) :
    ∃ d, Frame (after S i) X n d := by
  induction p generalizing b S with
  | done =>
    have e : after S 0 = S := by
      funext w
      apply propext
      constructor
      · rintro ⟨_,h,q⟩; cases q; exact h
      · intro h; exact ⟨w,h,.done⟩
    rw [e]
    exact ⟨_,f⟩
  | @more i u v w a p ih =>
    obtain ⟨d,g,_⟩ := advance (atRound s 1)
      (fun h q => ⟨_,h,.more q .done⟩) f a
    obtain ⟨d',g'⟩ := ih (atRound s 1) g
    have e : after (after S 1) i = after S (i+1) := by
      funext z
      apply propext
      constructor
      · rintro ⟨_,⟨_,h,q⟩,r⟩
        exact ⟨_,h,by rw [Nat.add_comm]; exact append q r⟩
      · rintro ⟨_,h,q⟩
        cases q with
        | more a l => exact ⟨_,⟨_,h,.more a .done⟩,l⟩
    rw [e] at g'
    exact ⟨_,g'⟩

/-- At any stage advance to a presentation over the original written states.
The label Y may differ from one return to the next. -/
def Returns (S : Closed → Prop) (U : Closed) (Y : Closed) :=
  ∃ W b, Red (dev U) W ∧ Frame S Y W b

def Hit (S : Closed → Prop) (X : Closed) (i : Nat) :=
  ∃ V, after S i V ∧ Visible (closure S) X V

theorem cheaper (s : Zeros S)
    (back : ∀ U, S U → ∃ Y, ¬ Beta X Y ∧ Returns S U Y)
    (h : Hit S X (i+1)) : Hit S X i := by
  obtain ⟨V,⟨U,u,r⟩,A,b,f,k⟩ := h
  obtain ⟨Y,ne,W,c,d,g⟩ := back U u
  cases r with
  | more a t =>
    obtain ⟨Z,q,l⟩ := rectangle t (.step (finish a) d)
    obtain ⟨_,j⟩ := track s g q
    obtain ⟨_,z,y⟩ := follow (pool s) (Generator.renameRed l Empty.elim) f k
    exact project (pool s).zero (atRound s i) ne z y (rename j Empty.elim) rfl

theorem immediate (s : Zeros S)
    (back : ∀ U, S U → ∃ Y, ¬ Beta X Y ∧ Returns S U Y)
    (h : Seen (closure S) X) : ∃ U, S U ∧ Visible (closure S) X U := by
  obtain ⟨V,⟨U,u,r⟩,v⟩ := h
  obtain ⟨i,p⟩ := count r
  suffices ∀ j, Hit S X j → ∃ Z, S Z ∧ Visible (closure S) X Z from
    this i ⟨V,⟨U,u,p⟩,v⟩
  intro j
  induction j with
  | zero =>
    rintro ⟨_,⟨Z,z,t⟩,w⟩
    cases t
    exact ⟨_,z,w⟩
  | succ j ih => exact fun t => ih (cheaper s back t)

end FrontierResearch.PassiveParameters.Budget
