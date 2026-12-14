import FrontierResearch.PassiveParameters.Finite
import FrontierResearch.AllPoints

namespace FrontierResearch.PassiveParameters.Controls
open T Relevant Bohm OpenLabels.Wait Frames Preserve Project Collapse Budget Recurrence FastestPoint.Development
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S R : Closed → Prop} {X Y U V F G : Closed}
variable {m n : T A} {b c : Prop}

theorem recurrent (l : List Closed) (s : Zeros (· ∈ l))
    (r : ∀ U ∈ l, Recurrent U)
    (p : Plain (closure (· ∈ l)) G) (e : Beta F G) : Infinite F := by
  apply Finite.infiniteOfReturns l s _ p e
  intro U u
  refine ⟨ident,U,False,r _ u _ (.step (all _) .refl),?_⟩
  exact closedSelf U ▸ (Frame.slot (S := (· ∈ l)) (X := ident) (A := Empty) u)

theorem tagRed (h : Red (tag X : T A) m) :
    ∃ Y, Red X Y ∧ m = tag Y := by
  generalize e : (tag X : T A) = t at h
  induction h generalizing X with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step p _ ih =>
    subst_vars
    obtain ⟨_,a,c⟩ := tagStep p
    obtain ⟨Y,g,d⟩ := ih c.symm
    exact ⟨Y,.step a g,d⟩

theorem tagReturn (S : Closed → Prop) (X : Closed) :
    ∃ Y, Returns S (tag X) Y := by
  obtain ⟨Y,_,e⟩ := tagStep (all (tag X : Closed))
  exact ⟨Y,_,True,.refl,by rw [e]; exact .ink .refl⟩

theorem arbitraryContents (l : List Closed)
    (p : Plain (closure (· ∈ l.map tag)) G) (e : Beta F G) : Infinite F := by
  refine Finite.infiniteOfReturns (l.map tag) ?_ ?_ p e
  · intro U h
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp h
    exact tagZero X
  · intro U h
    obtain ⟨X,_,rfl⟩ := List.mem_map.mp h
    exact tagReturn _ X

/-- The parameter is used in function position. -/
def exampleOp (X : Closed) : Closed :=
  lam (var none ·ₗ var none ·ₗ (tag X ·ₗ var none))

theorem exampleInfinite (X : Closed) : Infinite (exampleOp X) := by
  apply arbitraryContents [X] _ (Beta.refl : Beta (exampleOp X) (exampleOp X))
  intro Y
  have p : closure (· ∈ ([X].map tag)) (tag X) := ⟨_,.head _,.refl⟩
  have h : Frame (closure (· ∈ ([X].map tag))) Y (tag X : T (Option Empty)) False := by
    rw [← tagRen X (Empty.elim : Empty → Option Empty)]
    exact .slot p
  exact ⟨_,.bind (.inl (.inl rfl)) (.ap (.ap (.leaf _) (.leaf _)) (.ap h (.leaf _)))⟩

theorem exampleRed (h : Red (exampleOp X) F) :
    ∃ Y, Red X Y ∧ F = exampleOp Y := by
  generalize e : exampleOp X = t at h
  induction h generalizing X with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step p _ ih =>
    subst_vars
    cases p with
    | lam q =>
      cases q with
      | app l r =>
        cases l with
        | app a b =>
          cases a; cases b
          cases r with
          | app d g =>
            cases g
            obtain ⟨_,v,rfl⟩ := tagStep d
            obtain ⟨Y,t,eq⟩ := ih rfl
            exact ⟨_,.step v t,eq⟩

theorem noExampleI (e : Beta (exampleOp X) F) : ¬ LambdaI F := by
  intro h
  obtain ⟨W,a,b⟩ := churchRosser.mp e
  have k : LambdaI W := by
    clear a e
    induction b with
    | refl => exact h
    | step p _ ih => exact ih (Relevant.preserve p h).1
  obtain ⟨Y,_,rfl⟩ := exampleRed a
  have u : Uses none (ren some (closedIn Y : T (Option Empty))) := k.2.2.1.2.1
  rw [closeRen] at u
  exact closedUnused _ _ u

theorem universalExample (e : Beta (exampleOp AllPoints.U) F) :
    Generator.Universal F ∧ ¬ LambdaI F ∧ Infinite F := by
  refine ⟨?_,noExampleI e,?_⟩
  · obtain ⟨W,a,b⟩ := churchRosser.mp e
    obtain ⟨Y,r,rfl⟩ := exampleRed a
    intro Z
    have g := (AllPoints.allReducts r).1 Z
    open Generator in
      exact generatesBack b (generatesUnder (generatesRight (generatesLeft
        (generatesRight (generatesUnder (generatesRen (generatesRen g Empty.elim) some))))))
  · obtain ⟨x,k,d⟩ := exampleInfinite AllPoints.U
    exact ⟨x,fun i => (Beta.app e.symm .refl).trans (k i),d⟩

end FrontierResearch.PassiveParameters.Controls
