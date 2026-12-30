# Grid.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

theorem Hit.more (a : Hit m n o) (s : Step m u) (e : Step n v) :
    ∃ t, Hit u v t ∧ Step o t := by
  induction a with
  | fire =>
    cases s with
    | under h =>
      refine ⟨_, .fire _ _, h.supplied id ?_⟩
      intro i;cases i with
      | none => exact e
      | some => exact .atom _
  | relay i _ ih =>
    cases s with
    | use _ h =>
      obtain ⟨_,k,p⟩ := ih h (.use i e)
      exact ⟨_,.relay i k,.use i p⟩
  | cross i l r _ ih =>
    cases s with
    | region _ _ _ h =>
      obtain ⟨_,k,p⟩ := ih h (e.renamed id some)
      exact ⟨_,.cross i l r k,.region i false r p⟩

theorem Step.diamond (s : Step m n) (k : Step m o) : ∃ t, Step n t ∧ Step o t := by
  induction s with
  | atom => cases k;exact ⟨_,.atom _,.atom _⟩
  | under _ ih =>
    cases k with
    | under t => obtain ⟨_,a,b⟩ := ih t;exact ⟨_,.under a,.under b⟩
  | use i _ ih =>
    cases k with
    | use _ t => obtain ⟨_,a,b⟩ := ih t;exact ⟨_,.use i a,.use i b⟩
  | region i l r _ ih =>
    cases k with
    | region _ _ _ t =>
      obtain ⟨_,a,b⟩ := ih t
      exact ⟨_,.region i l r a,.region i l r b⟩
  | pair ls rs il ir =>
    cases k with
    | pair l r =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      exact ⟨_,.pair a c,.pair b d⟩
    | root e l r f =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,g,_⟩ := e.more ls rs
      obtain ⟨_,z,t⟩ := f.more b d
      exact ⟨_,.root g a c z,t⟩
  | root e _ _ f il ir =>
    cases k with
    | pair l r =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,g,_⟩ := e.more l r
      obtain ⟨_,z,t⟩ := f.more a c
      exact ⟨_,t,.root g b d z⟩
    | root _ l r g =>
      obtain ⟨_,a,b⟩ := il l
      obtain ⟨_,c,d⟩ := ir r
      obtain ⟨_,z,t⟩ := f.more a c
      obtain ⟨_,w,h⟩ := g.more b d
      rw [w.det z] at h
      exact ⟨_,t,h⟩

inductive Path {A B : Type} : D A B → D A B → Prop
 | refl (a : D A B) : Path a a
 | cons {x y z : D A B} : Step x y → Path y z → Path x z

theorem Path.cross (s : Path m n) (k : Step m o) : ∃ t, Step n t ∧ Path o t := by
  induction s generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons s _ ih =>
    obtain ⟨_,a,b⟩ := s.diamond k
    obtain ⟨_,p,q⟩ := ih a
    exact ⟨_,p,.cons b q⟩
theorem Path.grid (s : Path m n) (k : Path m o) : ∃ t, Path n t ∧ Path o t := by
  induction s generalizing o with
  | refl => exact ⟨_,k,.refl _⟩
  | cons s _ ih =>
    obtain ⟨_,a,b⟩ := k.cross s
    obtain ⟨_,p,q⟩ := ih b
    exact ⟨_,p,.cons a q⟩

#print axioms Step.plain
#print axioms Hit.more
#print axioms Step.diamond
#print axioms Path.grid

```
