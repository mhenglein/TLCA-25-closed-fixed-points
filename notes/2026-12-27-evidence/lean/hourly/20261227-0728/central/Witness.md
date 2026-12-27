# Witness.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

inductive Reaches : {A B : Type} → Nat → (B → Nat) → (B → Nat) → D A B → Prop
 | here {A B : Type} {p q : B → Nat} {n i : Nat} {r : List B} {d : D A (Option B)} :
    n ≤ best p r + 1 → Reaches n p q (box i true r d)
 | deeper {A B : Type} {p q : B → Nat} {n i : Nat} {r : List B}
      {l : Bool} {d : D A (Option B)} :
    Reaches n (extend p 0) (extend q (level p l r)) d → Reaches n p q (box i l r d)
 | through {A B : Type} {p q : B → Nat} {n : Nat} {i : B} {d : D A B} :
    Reaches n p q d → Reaches n p q (tag i d)
 | body {A B : Type} {p q : B → Nat} {n : Nat} {d : D (Option A) B} :
    Reaches n p q d → Reaches n p q (lam d)
 | left {A B : Type} {p q : B → Nat} {n : Nat} {f a : D A B} :
    Reaches n p q f → Reaches n p q (app f a)
 | right {A B : Type} {p q : B → Nat} {n : Nat} {f a : D A B} :
    Reaches n q q a → Reaches n p q (app f a)

theorem Reaches.lower {i : Nat} (s : Reaches i p q m) (b : OKR k p q m) : i ≤ k := by
  induction s with
  | here le => exact Nat.le_trans le b.1
  | deeper _ ih => exact ih b.2
  | through _ ih | body _ ih => exact ih b
  | left _ ih => exact ih b.1
  | right _ ih => exact ih b.2

theorem extract (m : D A B) (h : ¬ OKR k p q m) : Reaches (k+1) p q m := by
  induction m with
  | var => exact (h trivial).elim
  | lam _ ih => exact .body (ih h)
  | tag _ _ ih => exact .through (ih h)
  | app f _ l r =>
    by_cases g : OKR k p q f
    · exact .right (r (fun z => h ⟨g,z⟩))
    · exact .left (l g)
  | box i l r _ ih =>
    by_cases g : level p l r ≤ k
    · exact .deeper (ih (fun z => h ⟨g,z⟩))
    · cases l with
      | false => exact (g (Nat.zero_le _)).elim
      | true => exact .here (Nat.lt_of_not_ge g)

theorem backward {i : Nat} (s : Path m n)
    (visible : Reaches (i+1) (zeroR B) (zeroR B) n) :
    Reaches (i+1) (zeroR B) (zeroR B) m := by
  apply extract
  intro small
  have := visible.lower (s.keepsR (belowRefl _) small)
  omega

theorem permanent {i : Nat} (s : Path m n)
    (visible : ∀ a, Path n a → Reaches (i+1) (zeroR B) (zeroR B) a)
    {t : T A} (h : Red (drop m) t) :
    ∃ o, Path m o ∧ drop o=t ∧ Reaches (i+1) (zeroR B) (zeroR B) o ∧
      i+1 ≤ htR t := by
  obtain ⟨o,k,e⟩ := liftPath m h
  obtain ⟨a,l,r⟩ := s.grid k
  have found := backward r (visible a l)
  exact ⟨o,k,e,found,e ▸ found.lower (boundedR o)⟩

#print axioms backward
#print axioms permanent
end Link

```
