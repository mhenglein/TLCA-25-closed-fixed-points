# Lift.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

theorem ready (m : D A B) (h : drop m = T.lam z) (u : D A B) :
    ∃ t, Hit m u t := by
  induction m with
  | var | app => cases h
  | lam => exact ⟨_,.fire ..⟩
  | tag b _ ih =>
    obtain ⟨_,a⟩ := ih h (tag b u)
    exact ⟨_,.relay b a⟩
  | box i l r _ ih =>
    obtain ⟨_,a⟩ := ih h (rn id some u)
    exact ⟨_,.cross i l r a⟩

theorem liftStep (m : D A B) {t : T A} (h : Par (drop m) t) :
    ∃ y, Step m y ∧ drop y = t := by
  induction m with
  | var i =>
    rw [drop] at h;cases h
    exact ⟨_,.atom _,rfl⟩
  | lam a ih =>
    rw [drop] at h
    cases h with
    | lam k =>
      obtain ⟨_,p,r⟩ := ih k
      exact ⟨_,.under p, by rw [drop,r]⟩
  | tag b _ ih =>
    obtain ⟨_,p,r⟩ := ih h
    exact ⟨_,.use b p,r⟩
  | box i l r _ ih =>
    obtain ⟨_,p,e⟩ := ih h
    exact ⟨_,.region i l r p,e⟩
  | app f a l r =>
    rw [drop] at h
    generalize e : drop f = x at h
    cases h with
    | app k j =>
      rw [← e] at k
      obtain ⟨_,a1,b1⟩ := l k
      obtain ⟨_,a2,b2⟩ := r j
      exact ⟨_,.pair a1 a2,by rw [drop,b1,b2]⟩
    | root body arg =>
      obtain ⟨_,a1,b1⟩ := l (e.symm ▸ Par.lam body)
      obtain ⟨_,a2,b2⟩ := r arg
      obtain ⟨_,start⟩ := ready f e a
      obtain ⟨_,fin,_⟩ := start.more a1 a2
      obtain ⟨_,head,v⟩ := fin.plain
      rw [b1] at head
      cases head
      exact ⟨_,.root start a1 a2 fin,by rw [v,b2]⟩

theorem liftPath (m : D A B) {t : T A} (h : Red (drop m) t) :
    ∃ y, Path m y ∧ drop y = t := by
  generalize e : drop m = x at h
  induction h generalizing m with
  | refl => exact ⟨_,.refl _,e⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨y,s,f⟩ := liftStep m a
    obtain ⟨_,l,r⟩ := ih y f
    exact ⟨_,.cons s l,r⟩

theorem allReducts {u' : Nat} (s : Path m n)
    (demand : ∀ a, Path n a → ∀ k, CoversR k a → u' ≤ k)
    {t : T A} (h : Red (drop m) t) : u' ≤ htR t := by
  obtain ⟨_,l,r⟩ := liftPath m h
  rw [← r];exact coneR s demand l

#print axioms liftStep
#print axioms allReducts

```
