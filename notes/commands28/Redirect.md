# Simultaneous redirection · Lean input

28 December 2026 · [Reproduction](tree-replay.md) · [Scope](systems.md)

Here compare tests for a D label with equal second and third first-coordinate fields. The graph operation redirects every site with equivalent second and third subtrees. See [the full calculation](comparisons.md).

SHA-256 `0fc5870451fe33f64a8a64947b0a55f63a9dded7f58031e4cf03e5a1a4967c96`

```lean
/- A simultaneous pass on a constructor graph with comparisons.
Take the label of an eligible comparison to include the first components
and require the last two to agree. Missing children may be padded by a
fixed noncomparison node. The argument does not assert lambda definability. -/
namespace Redirect
structure Graph (S A : Type) where
  label : S → A
  child : S → Nat → S

variable {S A : Type} (g : Graph S A)
def observe (x : S) : List Nat → A
  | [] => g.label x
  | i :: is => observe (g.child x i) is

def Eqv (x y : S) := ∀ is, observe g x is = observe g y is

theorem down {x y : S} (e : Eqv g x y) (i : Nat) :
    Eqv g (g.child x i) (g.child y i) :=
  fun is => e (i :: is)

variable (compare : A → Prop) (k : S)
def eligible (x : S) :=
  compare (g.label x) ∧ Eqv g (g.child x 1) (g.child x 2)

theorem agree {x y : S} (e : Eqv g x y) :
    eligible g compare x ↔ eligible g compare y := by
  have lab : g.label x = g.label y := e []
  have children : Eqv g (g.child x 1) (g.child x 2) ↔
      Eqv g (g.child y 1) (g.child y 2) :=
    ⟨fun h w => (down g e 1 w).symm.trans ((h w).trans (down g e 2 w)),
     fun h w => (down g e 1 w).trans ((h w).trans (down g e 2 w).symm)⟩
  simp only [eligible, lab, children]

noncomputable def target (x : S) : S := by
  classical
  exact if eligible g compare x then k else x

noncomputable def step : Graph S A :=
  ⟨fun x => g.label (target g compare k x), fun x => g.child (target g compare k x)⟩

theorem preserve {x y : S} (e : Eqv g x y) : Eqv (step g compare k) x y := by
  intro is
  induction is generalizing x y with
  | nil =>
    classical
    change g.label (target g compare k x) = g.label (target g compare k y)
    simp only [target, agree g compare e]
    split
    · rfl
    · exact e []
  | cons i is ih =>
    classical
    change observe (step g compare k) (g.child (target g compare k x) i) is =
           observe (step g compare k) (g.child (target g compare k y) i) is
    apply ih
    apply down
    simp only [target, agree g compare e]
    split
    · exact fun _ => rfl
    · exact e

theorem redirected {x : S} (e : eligible g compare x) :
    Eqv (step g compare k) x k := by
  classical
  have hx : target g compare k x = k := by simp [target, e]
  have h : target g compare k k = k := by simp [target]
  intro w
  cases w with
  | nil => exact congrArg g.label (hx.trans h.symm)
  | cons i is =>
    exact congrArg (fun z => observe (step g compare k) (g.child z i) is) (hx.trans h.symm)

noncomputable def after : Nat → Graph S A
  | 0 => g
  | n + 1 => step (after n) compare k

theorem forever {x y : S} (e : Eqv g x y) (n : Nat) :
    Eqv (after g compare k n) x y := by
  induction n with
  | zero => exact e
  | succ _ ih => exact preserve _ _ _ ih

#print axioms preserve
#print axioms redirected
#print axioms forever
end Redirect
```
