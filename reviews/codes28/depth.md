# Independent audit of `notes/codes28/wait.md`

## Verdict

The saturation/backward-orbit argument is plausible under the intended exact
kernel equation (*), but it is conditional on two unproved semantic facts:
that T is injective on `L₁`, and that a zero `z` has `T z ∉ L₂`. The text gives
the right cancellation/head-shape sketches for both, but no formal proof. The
claims should remain a proof sketch, not an established result.

The induction itself is valid once those facts and (*) are granted. D-edges
and successful T-edges lie in `L₁`; U-edges between waits for an off-image
argument are outside `L₁`. Hence a K-path starting outside `L₁` cannot leave U,
while a path starting in `Lₙ` is carried to `Lₙ` by the induction hypothesis.
For `x K Tⁿx`, saturation then puts every representative of a fixed code in
every `Lₙ`. The predecessor argument in `L = ⋂ₙ Lₙ` is also correct only after
using injectivity on `L₁` to identify the predecessors chosen at different
depths.

Two scope/quantifier cautions:

* Equation (*) must use β-classes in the U clause (`z =β z'`), not merely
  literal text equality. Otherwise a C021 path through β-convertible
  off-image arguments is missing from the claimed kernel.
* The claim that every U endpoint is outside `L₁` uses the full “zero means no
  abstraction reduct” property of a failed wait and the fact that every `T x`
  has an abstraction reduct. It is not enough that the wait search has not yet
  returned at some finite stage.

Even if these points are repaired, `wait.md` explicitly stops before proving
`C A ≠β C B` or classifying collapsed complete T-orbits. It therefore does not
establish that the installation has exactly two fixed classes.
