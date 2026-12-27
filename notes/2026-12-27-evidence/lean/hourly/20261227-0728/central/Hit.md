# Hit.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

theorem dropRn (x : D A B) (f : A → C) (g : B → E) :
    drop (rn f g x) = ren f (drop x) := by
  induction x generalizing C E <;> simp only [rn,drop,ren, *]

theorem trivialRen (x : T A) : ren id x = x := by
  induction x <;> simp [ren, *]

theorem dropPs (x : D A B) (f : A → D C E) (g : B → E) :
    drop (ps f g x) = sub (drop ∘ f) (drop x) := by
  induction x generalizing C E with
  | var => rfl
  | tag _ _ ih => exact ih _ _
  | app _ _ l r => simp only [ps,drop,sub,l,r]
  | lam _ ih =>
    simp only [ps,drop,sub,ih]
    congr 2
    funext a
    cases a with
    | none => rfl
    | some a => simp only [Function.comp_apply,inc,dropRn];rfl
  | box _ _ _ _ ih =>
    simp only [ps,drop,ih]
    congr 1
    funext a
    simp only [Function.comp_apply,wk,dropRn,trivialRen]

inductive Hit : {A B : Type} → D A B → D A B → D A B → Prop
 | fire {A B : Type} (b : D (Option A) B) (n : D A B) :
     Hit (lam b) n (ps (give n) id b)
 | relay {A B : Type} {m n o : D A B} (b : B) : Hit m (tag b n) o →
     Hit (tag b m) n (tag b o)
 | cross {A B : Type} {m o : D A (Option B)} {n : D A B}
     (i : Nat) (live : Bool) (ref : List B) : Hit m (rn id some n) o →
     Hit (box i live ref m) n (box i false ref o)

variable {m n o u v x y : D A B}
theorem Hit.plain (s : Hit m n o) :
    ∃ b, drop m = T.lam b ∧ drop o = sub (plug (drop n)) b := by
  induction s with
  | fire b a =>
    refine ⟨_,rfl,?_⟩
    rw [dropPs]
    congr 1
    funext i;cases i <;> rfl
  | relay _ _ ih => exact ih
  | cross _ _ _ _ ih => simpa only [drop,dropRn,trivialRen] using ih

theorem Hit.det (s : Hit m n o) (t : Hit m n u) : o=u := by
  induction s with
  | fire => cases t;rfl
  | relay _ _ ih =>
    cases t with
    | relay _ h => rw [ih h]
  | cross _ _ _ _ ih =>
    cases t with
    | cross _ _ _ h => rw [ih h]

theorem Hit.rename (s : Hit m n o) (f : A → C) (g : B → E) :
    Hit (rn f g m) (rn f g n) (rn f g o) := by
  induction s generalizing C E with
  | fire => rw [Link.rename];exact .fire ..
  | relay _ _ ih => exact .relay _ (ih _ _)
  | cross _ _ _ _ ih =>
    simp only [rn]
    apply Hit.cross
    rw [rn_rn]
    specialize ih f (Option.map g)
    rw [rn_rn] at ih
    exact ih

theorem Hit.subst (s : Hit m n o) (f : A → D C E) (g : B → E) :
    Hit (ps f g m) (ps f g n) (ps f g o) := by
  induction s generalizing C E with
  | fire => rw [Link.subst];exact .fire ..
  | relay _ _ ih => exact .relay _ (ih _ _)
  | cross _ _ _ _ ih =>
    simp only [ps]
    apply Hit.cross
    rw [rn_ps]
    specialize ih (wk f) (Option.map g)
    rw [ps_rn] at ih
    exact ih

```
