# TwoFare.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Peaks.lean and Fare.lean. §36.
   Both arms have a price bound. Do two possible weak head stops on
   the same selected focus lead to one endpoint within BOTH bounds? -/
namespace Geometry.TwoFare
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Recurrence FrontierResearch.Factor
open Geometry.Split Geometry.Tags Geometry.Budget Geometry.Peaks Geometry.Fare
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {Q a b X Y Z U V W : Closed} {m k n : Nat} {s t : One}

inductive Free (U : Closed) : Closed → Closed → Prop where
  | refl {X : Closed} : Free U X X
  | step {X Y Z : Closed} :
      Head X Y → Toll U X Y 0 → Free U Y Z → Free U X Z

theorem Free.path (p : Free U X Y) : Path X Y := by
  induction p with
  | refl => exact .refl
  | step h _ _ ih => exact .step h ih

theorem Free.zero (p : Free U X Y) : Paid U 0 X Y := by
  induction p with
  | refl => exact .stop
  | step _ h _ ih => exact .more h ih (by omega)

theorem Free.comparable (p : Free U X Y) (q : Free V X Z) :
    Free U Z Y ∨ Free V Y Z := by
  induction p with
  | refl => exact .inr q
  | step h e r ih =>
    cases q with
    | refl => exact .inl (.step h e r)
    | step g _ t =>
      cases h.det g
      exact ih t

theorem protect (u : Target U) (v : Target V) (h : Head s t)
    (p : Put (Allow V m) s X) (c : Can (fill s ident)) :
    ∃ Y, Head X Y ∧ Toll U X Y 0 ∧ Put (Allow V m) t Y := by
  induction h generalizing X with
  | root =>
    cases p with
    | app l r =>
      have d : clean (Allow V m) some var := by
        rintro (_|i) w g
        · apply slotClean (v := V) (f := var) (by rw [subId]; exact v.zero) none w
          exact Paid.red g
        · cases i
      have n : ∀ x y, U = x ◇ y → normal (sub var x) = true ∧ normal (sub var y) = true := by
        intro x y e
        rw [subId,subId]
        exact u.halves _ _ e
      cases l with
      | lam a =>
        refine ⟨_,.root,.root ?_,a.beta r⟩
        intro e
        rw [codeSelf] at e
        have g := n _ _ e.symm
        have il := cleanRigid (Put.lam a) d g.1
        have ir := cleanRigid r d g.2
        unfold fill at c
        rw [il,ir,sub,cancel,cancel,e] at c
        exact (u.zero c).elim
  | left _ ih =>
    cases p with
    | app l r =>
      obtain ⟨_,a,b,d⟩ := ih l (canLeft c)
      exact ⟨_,.left a,.left b,.app d r⟩

theorem resume (u : Target U) (v : Target V) (h : Path s t)
    (p : Put (Allow V m) s X) (c : Can (fill s ident)) :
    ∃ Y, Free U X Y ∧ Put (Allow V m) t Y := by
  induction h generalizing X with
  | refl => exact ⟨_,.refl,p⟩
  | step a _ ih =>
    obtain ⟨_,j,k,f⟩ := protect u v a p c
    obtain ⟨_,l,q⟩ := ih f (canEq (sb (Red.step a.par .refl).sound (plug ident)) c)
    exact ⟨_,.step j k l,q⟩

theorem getStop (u : Target U) (v : Target V)
    (h : Red s name) (p : Put (Allow V m) s X) :
    ∃ Y, Free U X Y ∧ Paid V m V Y := by
  have c : Can (fill s ident) := ⟨_,sr h _⟩
  obtain ⟨_,q,d⟩ := factor h
  cases d
  obtain ⟨_,l,r⟩ := resume u v q p c
  cases r with
  | var k => exact ⟨_,l,k⟩

theorem meet (u : Target U) (v : Target V)
    (h : Red s name) (g : Red t name)
    (p : Put (Allow U n) s X) (q : Put (Allow V m) t X) :
    ∃ Y, Path X Y ∧ Paid U n U Y ∧ Paid V m V Y := by
  obtain ⟨_,a,r⟩ := getStop v u h p
  obtain ⟨_,b,l⟩ := getStop u v g q
  rcases a.comparable b with k | k
  · exact ⟨_,a.path,r,l.free k.zero⟩
  · exact ⟨_,b.path,r.free k.zero,l⟩

theorem compare (u : Target U) (v : Target V) (path : Seek s t)
    (p : Put (Allow U n) s X) (q : Put (Allow V m) t X) :
    ∃ Y, Paid U n U Y ∧ Paid V m V Y := by
  induction path generalizing X with
  | done a b =>
    obtain ⟨_,_,r,w⟩ := meet u v a b p q
    exact ⟨_,r,w⟩
  | step a b _ ih =>
    obtain ⟨_,j,k⟩ := Put.head a p
    obtain ⟨_,l,r⟩ := Put.head b q
    cases j.det l
    exact ih k r
  | left _ ih =>
    cases p with
    | app f _ =>
      cases q with
      | app g _ => exact ih f g
  | right _ ih =>
    cases p with
    | app _ f =>
      cases q with
      | app _ g => exact ih f g
  | body _ ih =>
    cases p with
    | lam f =>
      cases q with
      | lam g => exact ih (closeOne f) (closeOne g)

#print axioms Free.comparable
#print axioms meet
#print axioms compare
end Geometry.TwoFare

```
