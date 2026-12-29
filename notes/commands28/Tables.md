# Weak finite controls · Lean input

28 December 2026 · [Reproduction](tree-replay.md) · [Scope](systems.md)

[Review](../../reviews/commands28/controls.md). The finite examples test exactness at the marker only. The no-dispatch implication over abstract functions is supplemented with [a genuine closed reading](Dispatch.md).

SHA-256 `3dd0473b5ce54ecebbe4ebf7303d53a900b90c073936cb394333a4685cac1ee4`

```lean
/- Question: what follows from a failed marker lift on live inputs?

This is deliberately an abstract pair model.  It tests the semantic
equations, not a quotation or a computation on syntax.  The classifier's
only used property is the sound direction: a fixed H-input has marker k.
-/

namespace FailedLift

def Fixed {α : Type} (f : α → α) (x : α) : Prop := f x = x

def lift {A B : Type} (V : B → A → A) (c : A × B → B) (x : A × B) : A × B :=
  (V x.2 x.1, c x)

theorem fixed_shape {A B : Type} {V : B → A → A} {c : A × B → B} {k : B}
    (marker : ∀ x, Fixed (lift V c) x → c x = k)
    {x : A × B} (hx : Fixed (lift V c) x) :
    x = (x.1, k) ∧ Fixed (V k) x.1 := by
  have h := hx
  unfold Fixed lift at h
  have hright : c x = x.2 := congrArg Prod.snd h
  have hmarker : c x = k := marker x hx
  have hx2 : x.2 = k := hright.symm.trans hmarker
  have hleft : V x.2 x.1 = x.1 := congrArg Prod.fst h
  have hv : V k x.1 = x.1 := by simpa [hx2] using hleft
  exact ⟨Prod.ext (by rfl) hx2, hv⟩

def cmdLift {A B U : Type} (V : B → A → A) (D : U → A → A)
    (c : U → A × B → B) (u : U) (x : A × B) : A × B :=
  (V x.2 (D u x.1), c u x)

theorem cmd_fixed_shape {A B U : Type} {V : B → A → A} {D : U → A → A}
    {c : U → A × B → B} {k : B}
    (marker : ∀ u x, Fixed (cmdLift V D c u) x → c u x = k)
    {u : U} {x : A × B} (hx : Fixed (cmdLift V D c u) x) :
    x = (x.1, k) ∧ V k (D u x.1) = x.1 := by
  have h := hx
  unfold Fixed cmdLift at h
  have hright : c u x = x.2 := congrArg Prod.snd h
  have hmarker : c u x = k := marker u x hx
  have hx2 : x.2 = k := hright.symm.trans hmarker
  have hleft : V x.2 (D u x.1) = x.1 := congrArg Prod.fst h
  have hv : V k (D u x.1) = x.1 := by simpa [hx2] using hleft
  exact ⟨Prod.ext (by rfl) hx2, hv⟩

/- A miss forces every solution of the residual second equation to fail the
   first equation.  This is the live-input core of the latest J28 update. -/
theorem bad_parameter
    {A B : Type} {V : B → A → A} {c : A × B → B} {k : B}
    {s : B → A}
    (marker : ∀ x, Fixed (lift V c) x → c x = k)
    (miss : ¬ Fixed (lift V c) (s k, k))
    {w : B} (second : c (s w, w) = w) :
    ¬ V w (s w) = s w := by
  intro first
  have fixed : Fixed (lift V c) (s w, w) := by
    unfold Fixed lift
    exact Prod.ext first second
  have wk : w = k := second.symm.trans (marker _ fixed)
  apply miss
  simpa [wk] using fixed

theorem singleton_of_failed_two
    {A B : Type} {V : B → A → A} {c : A × B → B} {k : B}
    {a b : A}
    (marker : ∀ x, Fixed (lift V c) x → c x = k)
    (two : ∀ q, Fixed (V k) q ↔ q = a ∨ q = b)
    (hne : a ≠ b)
    (failed : ¬ Fixed (lift V c) (a, k))
    (inhabited : ∃ x, Fixed (lift V c) x) :
    ∀ x, Fixed (lift V c) x ↔ x = (b, k) := by
  have pair_ne : (a, k) ≠ (b, k) := by
    intro e
    exact hne (congrArg Prod.fst e)
  obtain ⟨x0, hx0⟩ := inhabited
  have shape0 := fixed_shape marker hx0
  have bfixed : Fixed (lift V c) (b, k) := by
    rcases (two x0.1).mp shape0.2 with ha | hb
    · have : x0 = (a, k) := by
        calc x0 = (x0.1, k) := shape0.1
             _ = (a, k) := by rw [ha]
      exact (failed (this ▸ hx0)).elim
    · have ex : x0 = (b, k) := by
        calc x0 = (x0.1, k) := shape0.1
             _ = (b, k) := by rw [hb]
      exact ex ▸ hx0
  intro x
  constructor
  · intro hx
    have shape := fixed_shape marker hx
    rcases (two x.1).mp shape.2 with ha | hb
    · have ex : x = (a, k) := by
        calc x = (x.1, k) := shape.1
             _ = (a, k) := by rw [ha]
      exact (failed (ex ▸ hx)).elim
    · calc x = (x.1, k) := shape.1
         _ = (b, k) := by rw [hb]
  · intro ex
    exact ex ▸ bfixed

/- The equalRead obstruction from the J28 normal/recurrent branch, abstracted
   to live functions.  It does not inspect syntax or invoke a beta tester. -/
theorem no_dispatch_of_equalRead
    {T : Type} {A B b t : T} {Rec : T → Prop}
    (equalRead : ∀ P : T → T, ∀ X, P A = X → Rec X → P B = X)
    (recurrent : Rec t) (different : t ≠ b)
    (D : T → T → T) (atA : D A t = t) (atB : D B t = b) : False := by
  have p := equalRead (fun u => D u t) t atA recurrent
  exact different (p.symm.trans atB)

/- A finite live-equation model showing why V k z = z does not imply that
   the pair (z,k) is fixed.  The classifier is exact here:
   c x = k iff lift V c x = x. -/
inductive A
  | a | b
deriving DecidableEq

inductive B
  | k | d
deriving DecidableEq

def V₀ : B → A → A
  | .k, .a => .a
  | .k, .b => .b
  | .d, .a => .b
  | .d, .b => .a

def c₀ : A × B → B
  | (.a, .k) => .d
  | (.b, .k) => .k
  | (_, .d) => .d

def H₀ := lift V₀ c₀

theorem exact_model : ∀ x, c₀ x = B.k ↔ Fixed H₀ x := by
  intro x
  cases x with
  | mk aa w =>
    cases aa <;> cases w <;> simp [Fixed, H₀, lift, V₀, c₀]

theorem model_failed :
    Fixed (V₀ B.k) A.a ∧ ¬ Fixed H₀ (A.a, B.k) ∧ Fixed H₀ (A.b, B.k) := by
  simp [Fixed, H₀, lift, V₀, c₀]

theorem model_two : ∀ q, Fixed (V₀ B.k) q ↔ q = A.a ∨ q = A.b := by
  intro q
  cases q <;> simp [Fixed, V₀]

/- Removing the exact-two bound leaves all unfailed classes available. -/
inductive A3
  | a | b | c
deriving DecidableEq

def V₁ : B → A3 → A3
  | .k, .a => .a
  | .k, .b => .b
  | .k, .c => .c
  | .d, .a => .b
  | .d, .b => .a
  | .d, .c => .a

def c₁ : A3 × B → B
  | (.a, .k) => .d
  | (.b, .k) => .k
  | (.c, .k) => .k
  | (_, .d) => .d

def H₁ := lift V₁ c₁

theorem exact_model_three : ∀ x, c₁ x = B.k ↔ Fixed H₁ x := by
  intro x
  cases x with
  | mk aa w =>
    cases aa <;> cases w <;> simp [Fixed, H₁, lift, V₁, c₁]

theorem model_three :
    Fixed (V₁ B.k) A3.a ∧ ¬ Fixed H₁ (A3.a, B.k) ∧
      Fixed H₁ (A3.b, B.k) ∧ Fixed H₁ (A3.c, B.k) := by
  simp [Fixed, H₁, lift, V₁, c₁]

end FailedLift

#print axioms FailedLift.fixed_shape
#print axioms FailedLift.cmd_fixed_shape
#print axioms FailedLift.bad_parameter
#print axioms FailedLift.singleton_of_failed_two
#print axioms FailedLift.no_dispatch_of_equalRead
#print axioms FailedLift.exact_model
#print axioms FailedLift.model_three
```
