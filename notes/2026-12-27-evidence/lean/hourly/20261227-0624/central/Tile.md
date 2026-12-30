# Tile.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
def event (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A) :=
  wrap k (val (T.lam (strip f))) (val (strip x)) b
def fire (a b : W A) (f : Tree (Option A)) (x : Tree A) :=
  pre (a ++ event false b f x) (put (fill (pre (event true b f x) x)) f)

theorem stripFire (a b : W A) (f : Tree (Option A)) (x : Tree A) :
    strip (fire a b f x) = sub (plug (strip x)) (strip f) := by
  simp only [fire,stripPre,stripPut,baseFill]

theorem renameFill (f : Tree (Option A)) (x : Tree A) (r : A → B) :
    rename r (put (fill x) f) = put (fill (rename r x)) (rename (Option.map r) f) := by
  rw [renamePut,putRename]
  congr 1
  funext i;cases i <;> rfl

theorem renameEvent (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → B) :
    onW (rv r) (event k b f x) =
    event k (onW (rv r) b) (rename (Option.map r) f) (rename r x) := by
  simp only [event,w_wrap,stripRen];rfl
theorem substEvent (k : Bool) (b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → Tree B) :
    onW (sv (base r)) (event k b f x) =
    event k (onW (sv (base r)) b) (put (inc r) f) (put r x) := by
  simp only [event,w_wrap,stripPut,baseInc];rfl
theorem renameFire (a b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → B) :
    rename r (fire a b f x) =
    fire (onW (rv r) a) (onW (rv r) b) (rename (Option.map r) f) (rename r x) := by
  simp only [fire,renamePre,w_add,renameEvent,renameFill]
theorem substFire (a b : W A) (f : Tree (Option A)) (x : Tree A)
    (r : A → Tree B) :
    put r (fire a b f x) =
    fire (onW (sv (base r)) a) (onW (sv (base r)) b) (put (inc r) f) (put r x) := by
  simp only [fire,putPre,w_add,substEvent,substFill]

inductive Step : {A : Type} → Tree A → Tree A → Prop
 | atom {A : Type} (w : W A) (i : A) : Step (var w i) (var w i)
 | under {A : Type} {f g : Tree (Option A)} (w : W A) :
       Step f g → Step (lam w f) (lam w g)
 | pair {A : Type} {f g x y : Tree A} (w : W A) :
       Step f g → Step x y → Step (app w f x) (app w g y)
 | root {A : Type} {f g : Tree (Option A)} {x y : Tree A} (a b : W A) :
       Step f g → Step x y → Step (app a (lam b f) x) (fire a b g y)

variable {m n o : Tree A}
theorem Step.plain (s : Step m n) : Par (strip m) (strip n) := by
  induction s with
  | atom => exact .var _
  | under _ _ ih => exact .lam ih
  | pair _ _ _ l r => exact .app l r
  | root _ _ _ _ l r => rw [stripFire];exact .root l r

theorem Step.refl (m : Tree A) : Step m m := by
  induction m with
  | var => exact .atom _ _
  | lam _ _ ih => exact .under _ ih
  | app _ _ _ l r => exact .pair _ l r

theorem Step.pref (s : Step m n) (w : W A) : Step (pre w m) (pre w n) := by
  cases s with
  | atom => exact .atom _ _
  | under _ h => exact .under _ h
  | pair _ l r => exact .pair _ l r
  | root a b l r =>
    rw [fire,prePre,← List.append_assoc]
    exact .root (w++a) b l r

theorem Step.renamed (s : Step m n) (r : A → B) : Step (rename r m) (rename r n) := by
  induction s generalizing B with
  | atom => exact .atom _ _
  | under _ _ ih => exact .under _ (ih _)
  | pair _ _ _ l k => exact .pair _ (l r) (k r)
  | root _ _ _ _ l k => rw [renameFire];exact .root _ _ (l _) (k r)

theorem incStep {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    ∀ i, Step (inc r i) (inc t i)
 | none => .atom _ _
 | some i => (h i).renamed some
theorem envStep {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    sv (base r) = sv (base t) :=
  svEnv (fun i => (h i).plain.sound)

theorem Step.substituted (s : Step m n) {r t : A → Tree B} (h : ∀ i, Step (r i) (t i)) :
    Step (put r m) (put t n) := by
  induction s generalizing B with
  | atom w i => rw [put,put,envStep h];exact (h i).pref _
  | under _ _ ih => rw [put,put,envStep h];exact .under _ (ih (incStep h))
  | pair _ _ _ l k => rw [put,put,envStep h];exact .pair _ (l h) (k h)
  | root _ _ _ _ l k =>
    rw [put,put,substFire,envStep h]
    exact .root _ _ (l (incStep h)) (k h)

theorem eventEq {f g : Tree (Option A)} (h : Step f g) (e : Step m n)
    (k : Bool) (b : W A) : event k b f m = event k b g n := by
  rw [event,event,val_eq (Beta.lam h.plain.sound),val_eq e.plain.sound]

theorem contract {f g : Tree (Option A)} (h : Step f g) (e : Step m n)
    (a b : W A) : Step (fire a b f m) (fire a b g n) := by
  rw [fire,fire,eventEq h e false,eventEq h e true]
  apply Step.pref
  apply Step.substituted h
  intro i
  cases i with
  | none => exact e.pref _
  | some => exact .atom _ _

-- The overlap cases use the selected residuals, including cancellation.
theorem Step.diamond (h : Step m n) (k : Step m o) : ∃ t, Step n t ∧ Step o t := by
  induction h with
  | atom => cases k;exact ⟨_,.atom _ _,.atom _ _⟩
  | under _ _ ih =>
    cases k with
    | under _ g =>
      obtain ⟨_,l,r⟩ := ih g
      exact ⟨_,.under _ l,.under _ r⟩
  | pair w hleft _ il ir =>
    cases k with
    | pair _ a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,.pair w l r,.pair w l' r'⟩
    | root _ u a b =>
      cases hleft
      obtain ⟨_,l,l'⟩ := il (.under _ a)
      obtain ⟨_,r,r'⟩ := ir b
      cases l' with
      | under _ v =>
        cases l with
        | under _ t => exact ⟨_,.root _ _ t r, contract v r' w u⟩
  | root w u _ _ il ir =>
    cases k with
    | pair _ a b =>
      cases a with
      | under _ v =>
        obtain ⟨_,l,l'⟩ := il v
        obtain ⟨_,r,r'⟩ := ir b
        exact ⟨_,contract l r w u,.root w u l' r'⟩
    | root _ _ a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,contract l r w u,contract l' r' w u⟩

#print axioms Step.plain
#print axioms substFire
#print axioms Step.substituted
#print axioms Step.diamond

```
