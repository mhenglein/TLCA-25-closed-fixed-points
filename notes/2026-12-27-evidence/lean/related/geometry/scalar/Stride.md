# Stride.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- §36.4. Algebra of comparing finite lists of histories via
   truncations at arbitrarily late positions. All hypotheses
   about the underlying histories are explicit fields of Rule. -/
namespace Geometry.Stride
set_option autoImplicit false

structure Choice where
  many : (Nat → Prop) → Prop
  all : ∀ {P}, (∀ i, P i) → many P
  hit : ∀ {P}, many P → ∃ i, P i
  both : ∀ {P Q}, many P → many Q → many (fun i => P i ∧ Q i)
  grow : ∀ {P Q}, (∀ i, P i → Q i) → many P → many Q
  pick : ∀ P, many P ∨ many (fun i => ¬P i)

variable {A : Type}
structure Rule (A : Type) where
  c : Choice
  index : A → Int
  go : A → Nat → A
  same : A → A → A → A → Prop
  cut : A → A → Prop
  cost : A → Nat
  offset : ∀ {x y u v}, same x y u v → index x - index y = index u - index v
  below : ∀ {x y u v}, same x y u v → index x = index y →
    c.many (fun i => same (go x i) (go y i) (go u i) (go v i))
  paid : ∀ {x y}, cut x y → 0 < min (cost x) (cost y)
  down : ∀ {x y}, cut x y → index x = index y →
    c.many (fun i => cut (go x i) (go y i) ∧ cost (go x i) < cost x ∧ cost (go y i) < cost y)

variable (r : Rule A) {x y z u v : A} {n k : Nat}

def stage : Nat → A → A → Prop
  | 0, _, _ => True
  | n+1, x, y => r.index x < r.index y ∨
    (r.index x = r.index y ∧ r.c.many (fun i => stage n (r.go x i) (r.go y i)))

def le (x y : A) := ∀ n, stage r n x y

theorem refl (n : Nat) (x : A) : stage r n x x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [stage]
    exact .inr ⟨rfl,r.c.all (fun _ => ih _)⟩

theorem chain (a : stage r n x y) (b : stage r n y z) : stage r n x z := by
  induction n generalizing x y z with
  | zero => trivial
  | succ n ih =>
    rw [stage] at a b ⊢
    rcases a with h|⟨h,p⟩ <;> rcases b with g|⟨g,q⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨h.trans g,r.c.grow (fun _ w => ih w.1 w.2) (r.c.both p q)⟩

theorem total (n : Nat) (x y : A) : stage r n x y ∨ stage r n y x := by
  induction n generalizing x y with
  | zero => exact .inl trivial
  | succ n ih =>
    rw [stage,stage]
    by_cases h : r.index x = r.index y
    · rcases r.c.pick (fun i => stage r n (r.go x i) (r.go y i)) with p|p
      · exact .inl (.inr ⟨h,p⟩)
      · exact .inr (.inr ⟨h.symm,r.c.grow (fun _ w => (ih _ _).resolve_left w) p⟩)
    · omega

theorem weaker (a : stage r (n+1) x y) : stage r n x y := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [stage] at a ⊢
    rcases a with p|⟨h,p⟩
    · exact .inl p
    · exact .inr ⟨h,r.c.grow (fun _ w => ih w) p⟩

theorem drop (h : k ≤ n) (p : stage r n x y) : stage r k x y := by
  induction h with
  | refl => exact p
  | step _ ih => exact ih (weaker r p)

theorem relabel (e : r.same x y u v) (n : Nat) :
    stage r n x y ↔ stage r n u v := by
  induction n generalizing x y u v with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [stage,stage]
    have w := r.offset e
    by_cases h : r.index x = r.index y
    · have l := r.below e h
      constructor
      · rintro (g|⟨_,p⟩)
        · omega
        · exact .inr ⟨by omega,r.c.grow (fun _ a => (ih a.1).mp a.2) (r.c.both l p)⟩
      · rintro (g|⟨_,p⟩)
        · omega
        · exact .inr ⟨h,r.c.grow (fun _ a => (ih a.1).mpr a.2) (r.c.both l p)⟩
    · omega

theorem separate (p : r.cut x y) (b : min (r.cost x) (r.cost y) ≤ n) :
    ¬ (stage r n x y ∧ stage r n y x) := by
  induction n generalizing x y with
  | zero =>
    have g := r.paid p
    omega
  | succ n ih =>
    rintro ⟨l,m⟩
    rw [stage] at l m
    have h : r.index x = r.index y := by omega
    obtain ⟨_,q⟩ := l.resolve_left (by omega)
    obtain ⟨_,t⟩ := m.resolve_left (by omega)
    obtain ⟨_,⟨w,u,v⟩,j⟩ := r.c.hit (r.c.both (r.down p h) (r.c.both q t))
    exact ih w (by omega) j

theorem preorder :
    (∀ x, le r x x) ∧ (∀ x y z, le r x y → le r y z → le r x z) ∧
    (∀ x y, le r x y ∨ le r y x) := by
  refine ⟨fun x n => refl r n x,fun _ _ _ a b n => chain r (a n) (b n),?_⟩
  intro x y
  by_cases a : le r x y
  · exact .inl a
  · apply Or.inr
    unfold le at a ⊢
    have b := Classical.not_forall.mp a
    obtain ⟨n,h⟩ := b
    intro k
    rcases total r (max n k) x y with p|q
    · exact (h (drop r (Nat.le_max_left n k) p)).elim
    · exact drop r (Nat.le_max_right n k) q

theorem preserve (e : r.same x y u v) : le r x y ↔ le r u v :=
  forall_congr' (relabel r e)

#print axioms separate
#print axioms preorder
#print axioms preserve
end Geometry.Stride

```
