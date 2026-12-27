# Right.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
def OKR {A B : Type} (k : Nat) (p q : B → Nat) : D A B → Prop
 | var _ => True
 | lam t => OKR k p q t
 | app f t => OKR k p q f ∧ OKR k q q t
 | tag _ t => OKR k p q t
 | box _ l r t =>
   level p l r ≤ k ∧ OKR k (extend p 0) (extend q (level p l r)) t

theorem safeRnR (x : D A B) (ok : OKR k p q x) (f : A → C) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i) :
    OKR k r s (rn f g x) := by
  induction x generalizing C E with
  | var => trivial
  | lam _ ih => exact ih ok _ _ a b
  | app _ _ l h => exact ⟨l ok.1 _ _ a b,h ok.2 _ _ b b⟩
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

theorem ridR (x : D A B) : rn id id x = x := by
  induction x <;> simp only [rn,oid,List.map_id,id_eq, *]

theorem weakenR (x : D A B) (ok : OKR k p q x) {r s : B → Nat}
    (a : Below r p) (b : Below s q) : OKR k r s x := by
  have := safeRnR x ok id id a b
  rwa [ridR] at this

theorem safePsR (x : D A B) (ok : OKR k p q x) (f : A → D C E) (g : B → E)
    {r s : E → Nat} (a : ∀ i, r (g i) ≤ p i) (b : ∀ i, s (g i) ≤ q i)
    (rs : Below r s) (h : ∀ i, OKR k s s (f i)) : OKR k r s (ps f g x) := by
  induction x generalizing C E with
  | var i => exact weakenR (f i) (h i) rs (belowRefl _)
  | lam _ ih =>
    apply ih ok _ _ a b rs
    intro i;cases i with
    | none => trivial
    | some j => exact safeRnR _ (h j) some id (belowRefl _) (belowRefl _)
  | app _ _ l t => exact ⟨l ok.1 _ _ a b rs h,t ok.2 _ _ b b (belowRefl _) h⟩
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
      exact safeRnR _ (h i) id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Hit.keepsR (s : Hit m n o) (d : Below p q)
    (l : OKR k p q m) (r : OKR k q q n) : OKR k p q o := by
  induction s with
  | fire body a =>
    apply safePsR body l (give a) id (belowRefl _) (belowRefl _) d
    intro i;cases i with
    | none => exact r
    | some => trivial
  | relay _ _ ih => exact ih d l r
  | cross _ _ _ _ ih =>
    refine ⟨Nat.zero_le _, ih (belowExt d (Nat.le_refl 0)) ?_ ?_⟩
    · exact weakenR _ l.2 (belowRefl _) (belowExt (belowRefl _) (Nat.zero_le _))
    · exact safeRnR _ r id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Step.keepsR (s : Step m n) (d : Below p q) (ok : OKR k p q m) : OKR k p q n := by
  induction s with
  | atom => trivial
  | under _ ih => exact ih d ok
  | pair _ _ l r => exact ⟨l d ok.1,r (belowRefl _) ok.2⟩
  | use _ _ ih => exact ih d ok
  | region _ _ _ _ ih => exact ⟨ok.1,ih (belowExt d (Nat.zero_le _)) ok.2⟩
  | root _ _ _ b l r => exact b.keepsR d (l d ok.1) (r (belowRefl _) ok.2)

theorem Path.keepsR (s : Path m n) (d : Below p q) (ok : OKR k p q m) : OKR k p q n := by
  induction s with
  | refl => exact ok
  | cons u _ ih => exact ih (u.keepsR d ok)

def htR {A : Type} : T A → Nat
 | .var _ => 1
 | .lam t => htR t
 | .app f x => max (htR f) (htR x + 1)
def zeroR (B : Type) : B → Nat := fun _ => 0
def CoversR (k : Nat) (t : D A B) := OKR k (zeroR B) (zeroR B) t

theorem bestBoundR (r : List B) {d : Nat} (a : ∀ i, p i ≤ d) : best p r ≤ d := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons i _ ih => simp only [best];have := a i;omega

theorem initialR (x : D A B) {d : Nat} (lim : d + htR (drop x) ≤ k)
    (a : ∀ i, p i ≤ d) (b : ∀ i, q i ≤ d+1) : OKR k p q x := by
  induction x generalizing d with
  | var => trivial
  | lam _ ih =>
    exact ih lim a b
  | app _ _ l r =>
    simp only [drop,htR] at lim
    exact ⟨l (d:=d) (by omega) a b,
      r (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))⟩
  | tag _ _ ih => exact ih lim a b
  | box i l r t ih =>
    have h : level p l r ≤ d+1 := by
      have := bestBoundR r a
      cases l <;> simp [level] <;> omega
    have pos : 1 ≤ htR (drop t) := by
      suffices tpos : ∀ {A : Type}, ∀ u : T A, 1 ≤ htR u from tpos _
      intro A u;induction u <;> simp [htR] <;> omega
    change d + htR (drop t) ≤ k at lim
    refine ⟨by omega, ih lim ?_ ?_⟩
    · intro j;cases j with
      | none => exact Nat.zero_le _
      | some v => exact a v
    · intro j;cases j with
      | none => exact h
      | some v => exact b v

theorem boundedR (m : D A B) : CoversR (htR (drop m)) m :=
  initialR m (d:=0) (by omega) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem geometryR {u' : Nat} (s : Path m n) (demand : ∀ k, CoversR k n → u' ≤ k) :
    u' ≤ htR (drop m) :=
  demand _ (s.keepsR (belowRefl _) (boundedR m))

theorem coneR {u' : Nat} (s : Path m n) (demand : ∀ a, Path n a → ∀ k, CoversR k a → u' ≤ k)
    (t : Path m o) : u' ≤ htR (drop o) := by
  obtain ⟨z,l,r⟩ := s.grid t
  exact geometryR r (demand z l)

#print axioms Step.keepsR
#print axioms Path.keepsR
#print axioms boundedR
#print axioms geometryR
#print axioms coneR

```
