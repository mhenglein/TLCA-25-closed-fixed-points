# Rank.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

-- p measures accessible links strictly above a position, q includes this level.
def extend (p : B → Nat) (k : Nat) : Option B → Nat
 | none => k
 | some b => p b

def best (p : B → Nat) : List B → Nat
 | [] => 0
 | b::u => max (p b) (best p u)

def level (p : B → Nat) (live : Bool) (ref : List B) :=
   if live then best p ref + 1 else 0

def OK {A B : Type} (k : Nat) (p q : B → Nat) : D A B → Prop
 | var _ => True
 | lam t => OK k q q t
 | app f t => OK k q q f ∧ OK k q q t
 | tag _ t => OK k p q t
 | box _ l r t =>
   level p l r ≤ k ∧ OK k (extend p 0) (extend q (level p l r)) t

def Below (p q : B → Nat) := ∀ b, p b ≤ q b
theorem belowRefl (p : B → Nat) : Below p p := fun _ => Nat.le_refl _
theorem belowExt {p q : B → Nat} {n y : Nat} (e : Below p q) (h : n ≤ y) :
    Below (extend p n) (extend q y) := by
  intro i;cases i with
  | none => exact h
  | some b => exact e b

theorem bmono (r : List B) {p : B → Nat} {q : E → Nat} {h : B → E}
    (m : ∀ i, q (h i) ≤ p i) : best q (r.map h) ≤ best p r := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons b r ih => simp only [List.map_cons,best];have := m b;omega

theorem lmono (l : Bool) (r : List B) {p : B → Nat} {q : E → Nat} {h : B → E}
    (m : ∀ i, q (h i) ≤ p i) : level q l (r.map h) ≤ level p l r := by
  have := bmono r m
  cases l <;> simp only [level, Bool.false_eq_true, if_true, if_false] <;> omega

variable {k : Nat} {p q : B → Nat}
theorem safeRn (x : D A B) (ok : OK k p q x) (f : A → C) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i) :
    OK k r s (rn f g x) := by
  induction x generalizing C E with
  | var => trivial
  | lam _ ih => exact ih ok _ _ b b
  | app _ _ l h => exact ⟨l ok.1 _ _ b b,h ok.2 _ _ b b⟩
  | tag _ _ ih => exact ih ok _ _ a b
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v

theorem rid (x : D A B) : rn id id x = x := by
  induction x <;> simp only [rn,oid,List.map_id,id_eq, *]

theorem weaken (x : D A B) (ok : OK k p q x) {r s : B → Nat}
    (a : Below r p) (b : Below s q) : OK k r s x := by
  have := safeRn x ok id id a b
  rwa [rid] at this

theorem safePs (x : D A B) (ok : OK k p q x) (f : A → D C E) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i)
    (rs : Below r s) (h : ∀ i, OK k s s (f i)) : OK k r s (ps f g x) := by
  induction x generalizing C E with
  | var i => exact weaken (f i) (h i) rs (belowRefl _)
  | lam _ ih =>
    apply ih ok _ _ b b (belowRefl _)
    intro i;cases i with
    | none => trivial
    | some j => exact safeRn _ (h j) some id (belowRefl _) (belowRefl _)
  | app _ _ l t => exact ⟨l ok.1 _ _ b b (belowRefl _) h,t ok.2 _ _ b b (belowRefl _) h⟩
  | tag _ _ ih => exact ih ok _ _ a b rs h
  | box _ live ref _ ih =>
    have w := lmono live ref a
    refine ⟨Nat.le_trans w ok.1, ih ok.2 _ _ ?_ ?_ (belowExt rs (Nat.zero_le _)) ?_⟩
    · intro i;cases i with
      | none => exact Nat.le_refl _
      | some v => exact a v
    · intro i;cases i with
      | none => exact w
      | some v => exact b v
    · intro i
      exact safeRn _ (h i) id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

```
