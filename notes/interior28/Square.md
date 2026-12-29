# Squaring at the identity · Lean input

28 December 2026 · [Reproduction](names-replay.md)

An independent control for an operation on functions. [Scope and alternatives](../../reviews/interior28/names.md).

SHA-256 `8923816abac68b54af38fef4755b28dff56250a7a2a48b0f50f97c9e8f944911`

```lean
/-!
  Abstract control for the code-level square map.  This is deliberately an
  endofunction calculation, not a proof about β-conversion or about the full
  TLCA problem.
-/

namespace TLCA25MonoidControl

def Fix2 {X : Type} (a b : X) (h : X → X) : Prop :=
  h a = a ∧ h b = b

def sq {X : Type} (h : X → X) : X → X := fun x => h (h x)

theorem sq_preserves {X : Type} {a b : X} {h : X → X}
    (ha : h a = a) (hb : h b = b) : Fix2 a b (sq h) := by
  constructor
  · change h (h a) = a
    calc
      h (h a) = h a := congrArg h ha
      _ = a := ha
  · change h (h b) = b
    calc
      h (h b) = h b := congrArg h hb
      _ = b := hb

theorem sq_identity {X : Type} : sq (id : X → X) = id := by
  funext x
  rfl

end TLCA25MonoidControl
```
