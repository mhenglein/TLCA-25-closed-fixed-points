# A tagged readback control · Lean input

28 December 2026 · [Reproduction](replay.md)

Names and tags in an abstract algebra. See the [review](../../reviews/interior28/readback.md) for the exact fragment it realizes.

SHA-256 `ab759ef1e61e6a93e5c2f5a0357ca180e9b461a33ed1d85898f58e585870e86f`

```lean
import FrontierResearch

/- Abstract control for the one-row question.
   This is intentionally not a lambda model.  It records only the algebraic
   laws used by path-retracts: time-shifted raw images, a tagged injectivity
   domain, and an endpoint-fixing observation.  The observation may create a
   shadow value outside the tagged domain; that shadow is a fixed point of F.
   Thus raw P_i disjointness does not control the generated closure. -/
namespace OneRowControl

inductive End where
  | a | b
deriving DecidableEq

inductive State where
  | endp (e : End)
  | tag (u : Nat)
  | raw (i : Int) (u : Nat)
  | shadow (u : Nat)
deriving DecidableEq

def code : State → Nat
  | .endp .a => 0
  | .endp .b => 1
  | .tag u => u + 2
  | .raw _ u => u
  | .shadow u => u

def P (i : Int) (x : State) : State := .raw i (code x)

def F : State → State
  | .endp e => .endp e
  | .tag u => .tag u
  | .raw i u => .raw (i + 1) u
  | .shadow u => .shadow u

def H : State → State
  | .endp e => .endp e
  | x => .shadow (code x)

def Internal (x : State) : Prop :=
  (∃ i u, x = .raw i u) ∨ (∃ u, x = .shadow u)

theorem internal_P (i : Int) (x : State) : Internal (P i x) := by
  exact .inl ⟨i, code x, rfl⟩

theorem internal_F {x : State} (h : Internal x) : Internal (F x) := by
  rcases h with ⟨i,u,rfl⟩ | ⟨u,rfl⟩
  · exact .inl ⟨i+1,u,rfl⟩
  · exact .inr ⟨u,rfl⟩

theorem internal_H {x : State} (h : Internal x) : Internal (H x) := by
  rcases h with ⟨i,u,rfl⟩ | ⟨u,rfl⟩ <;> exact .inr ⟨_,rfl⟩

theorem shift (i : Int) (x : State) : F (P i x) = P (i + 1) x := by
  cases x <;> rfl

theorem readback (i j : Int) (x : State) : P i (H (P j x)) = P i x := by
  cases x <;> rfl

theorem global_injective_would_cancel (i j : Int) (x : State)
    (inj : ∀ u v, P i u = P i v → u = v) : H (P j x) = x := by
  exact inj _ _ (readback i j x)

theorem endpoints_fixed (e : End) : H (.endp e) = .endp e := by
  rfl

theorem raw_times_disjoint {i j : Int} (h : i ≠ j) (x y : State) :
    P i x ≠ P j y := by
  intro e
  have q := congrArg (fun s => match s with
      | .raw k _ => some k
      | _ => none) e
  simp [P] at q
  exact h q

def Tagged (x : State) : Prop :=
  (∃ e, x = .endp e) ∨ (∃ u, x = .tag u)

theorem code_tagged_injective {x y : State} (hx : Tagged x) (hy : Tagged y)
    (h : code x = code y) : x = y := by
  rcases hx with ⟨e, rfl⟩ | ⟨u, rfl⟩
  · rcases hy with ⟨f, rfl⟩ | ⟨v, rfl⟩
    · cases e <;> cases f <;> simp [code] at h ⊢
    · cases e <;> simp [code] at h
  · rcases hy with ⟨f, rfl⟩ | ⟨v, rfl⟩
    · cases f <;> simp [code] at h
    · simp [code] at h
      congr

theorem tagged_injective (i : Int) {x y : State} (hx : Tagged x) (hy : Tagged y)
    (h : P i x = P i y) : x = y := by
  apply code_tagged_injective hx hy
  injection h with hcode

def q : State := H (P 0 (.tag 0))

theorem generated_fixed : F q = q := by
  rfl

theorem generated_internal : Internal q := by
  exact internal_H (internal_P 0 (.tag 0))

theorem generated_off_raw : ∀ i x, q ≠ P i x := by
  intro i x h
  cases h

end OneRowControl
```
