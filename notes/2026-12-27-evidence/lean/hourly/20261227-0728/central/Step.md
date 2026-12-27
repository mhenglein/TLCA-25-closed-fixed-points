# Step.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

inductive Step : {A B : Type} → D A B → D A B → Prop
 | atom {A B : Type} (a : A) : Step (var a : D A B) (var a)
 | under {A B : Type} {f g : D (Option A) B} : Step f g → Step (lam f) (lam g)
 | pair {A B : Type} {f g x y : D A B} : Step f g → Step x y → Step (app f x) (app g y)
 | use {A B : Type} {f g : D A B} (b : B) : Step f g → Step (tag b f) (tag b g)
 | region {A B : Type} {f g : D A (Option B)} (i : Nat) (l : Bool) (r : List B) :
     Step f g → Step (box i l r f) (box i l r g)
 | root {A B : Type} {f g x y a t : D A B} : Hit f x a → Step f g → Step x y → Hit g y t →
     Step (app f x) t

theorem Step.refl (m : D A B) : Step m m := by
  induction m with
  | var => exact .atom _
  | lam _ ih => exact .under ih
  | app _ _ l r => exact .pair l r
  | tag _ _ ih => exact .use _ ih
  | box _ _ _ _ ih => exact .region _ _ _ ih

theorem Step.plain (s : Step m n) : Par (drop m) (drop n) := by
  induction s with
  | atom => exact .var _
  | under _ ih => exact .lam ih
  | pair _ _ l r => exact .app l r
  | use _ _ ih | region _ _ _ _ ih => exact ih
  | root a _ _ b l r =>
    obtain ⟨w,ew,_⟩ := a.plain
    obtain ⟨z,ez,o⟩ := b.plain
    rw [ew,ez] at l
    cases l with
    | lam h => rw [drop,ew,o]; exact .root h r

theorem Step.renamed (s : Step m n) (f : A → C) (g : B → E) :
    Step (rn f g m) (rn f g n) := by
  induction s generalizing C E with
  | atom => exact .atom _
  | under _ ih => exact .under (ih _ _)
  | pair _ _ l r => exact .pair (l _ _) (r _ _)
  | use _ _ ih => exact .use _ (ih _ _)
  | region _ _ _ _ ih => exact .region _ _ _ (ih _ _)
  | root a _ _ b l r => exact .root (a.rename f g) (l _ _) (r _ _) (b.rename f g)

theorem Step.supplied (s : Step m n) {f k : A → D C E} (g : B → E)
    (e : ∀ i, Step (f i) (k i)) : Step (ps f g m) (ps k g n) := by
  induction s generalizing C E with
  | atom => exact e _
  | under _ ih =>
    apply Step.under
    apply ih
    intro i;cases i with
    | none => exact .atom _
    | some i => exact (e i).renamed some id
  | pair _ _ l r => exact .pair (l g e) (r g e)
  | use _ _ ih => exact .use _ (ih g e)
  | region _ _ _ _ ih =>
    apply Step.region
    apply ih
    exact fun i => (e i).renamed id some
  | root a _ _ b l r => exact .root (a.subst f g) (l g e) (r g e) (b.subst k g)

```
