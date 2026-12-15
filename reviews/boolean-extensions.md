# Review of counting in extensions

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7739750840) · [Proof](../notes/boolean-extensions.md) · [Checks](../experiments/boolean-extensions/trace.py) · [Results](../results/boolean-extensions/trace.json)

## Scope and failure tests

The target here was to exploit exhaustion to separate a genuine additional fixed class from a new solution in an equational extension. The results in the note are ordinary arguments. Q001 is open.

1. A018 protects global differences. A two-coordinate product already has a point different from both constant colors but locally equal to the old answers. This falsifies a direct count through all such extensions. More solutions can come just from more coordinates.
2. A computable classifier total on the promised classes can be made invariant on **all** names by decreasing to a smaller equivalent name. This operation need not be represented by a closed term. The history test adds fixed points while preserving weak head observations. Requiring the positive consequences of the classifier makes the waits into choices and loses even semisensibility. The identity has no such bit on its whole domain. No claim of effective discrimination follows from enumerating the syntax of an extension.
3. For a list which really exhausts, the selector is invertible on the new solutions under the specified rules. Independent review checked the n-way product and reduction to binary choices. The algebra for indecomposability has application and named constants. The selector assignment s is needed on the original quotient, with compatibility there. We do not transport it as an extra operation across an arbitrary split. Only unconditional instances for a finite list of choices are projected in the partition argument.
4. To impose the rules by one cancellation condition we use the literal β kernel, following C021 and A149. Independent review checked disjoint tags, uniform rule indices, the direct periodic edges proving validity of the feedback rules before the converse kernel calculation, and the use of the common first output F I. A rule whose premises are false may link into two different ordinary classes. Separation of its two auxiliary inputs is essential. For periodic lifts check the two projections only at **pair outputs**. This avoids a surjective pairing or η axiom.
5. Protecting just global differences fails on passing to a factor. The extra implication in (3) protects each difference on every nonzero part. A first review checked that new choices after splitting lift with D in the unused component. Revisiting every term and using finite proofs at the union avoids assuming a maximal quotient retains the requirements. This argument needs no effective procedure to choose a quotient.
6. The single-equation test in §7 removes the search over extensions. A mixture proof may create its own diagonal via the new axiom. Returning the complement of that mixture on a proof hit would require its diagonals to hold already in β. The two-equation control in §8 shows the risk of disregarding the form of the constraint. It uses a separate cancellation hypothesis. The next question is how to prevent a mixture proof for one equation under cancellation of that same operator.

A final independent pass confirmed the equivalence, lifting of mixtures, semisensibility argument and history construction. The proof specifies saturation of the promise, the waiting abstraction at a hit, and which two terms agree on all closed arguments. The incomparable extensions in §6 use the additional guards in the **initial search**. A later split preserves the already assigned closed equations in each branch.

## Finite checks

On the scoped base 3c263c8848fa5883b2a8bced746e7ca65883a8e1 run `python3.12 -B experiments/boolean-extensions/trace.py` with the files of this checkpoint. CPython 3.12.4, no randomness. The first import looked for lift in the immediate helper. It is supplied by the [underlying syntax module](../experiments/fixed-descent/control.py). With this correction [the two substitution methods](../experiments/regular-separation/probe.py) agree on 170 contractions for (6), Church pairs with open and divergent arguments, and the tests of projections of arities 1 to 4. The head path cap is 12 per check.

For all 256 endomaps on four points compare connectivity after adding auxiliary edges with a direct partition by periodicity and first projection, 4096 ordered pairs. The valid edges preserve the kernel. An intentionally invalid implication connecting distinct conclusions from identical premises breaks it. Independently enumerate disjoint partitions into 2, 3 or 4 parts on 1 to 3 coordinates, recover the colors by decisions and check equality with the entire set of colorings. These are finite graph and product checks. They give no finite model of λ-calculus and do not test the exact list classifier, extension existence or the count for an unknown operator.

## Lean stdin

Do cancellation and the masked premises used for a newly appearing choice survive the factor step? From formal/ with the pinned v4.33.1 and one Lean thread, `lake env lean --stdin` checked the following abstract equalities. The first version of masked tried an extra diagonal rewrite after the simplification was complete. The corrected proofs report no axiom dependencies. These are conditional under the displayed compatibility, rectangularity and diagonal assumptions. The construction of a λ-theory and the counting proof were not formalized.

```lean
import Std
namespace Slice
variable {D : Type} {p : D → D → D}
def same (p : D → D → D) (a b : D) := p a b = b
theorem cancel (f : D → D) (compat : ∀ x y, f (p x y) = p (f x) (f y))
    (inj : ∀ {x y}, f x = f y → x = y) (x y : D)
    (eq : same p (f x) (f y)) : same p x y :=
  inj ((compat x y).trans eq)

theorem masked (diag : ∀ x, p x x = x)
    (rect : ∀ a b c d, p (p a b) (p c d) = p a d)
    (e b : D) : same p (p e b) e := by
  unfold same
  have h := rect e b e e
  rw [diag] at h
  exact h

-- A premise l(e) = r(e) valid at the other coordinate b.
theorem glue (diag : ∀ x, p x x = x)
    (rect : ∀ a b c d, p (p a b) (p c d) = p a d)
    (l r : D → D)
    (hl : ∀ x y, l (p x y) = p (l x) (l y))
    (hr : ∀ x y, r (p x y) = p (r x) (r y))
    (e b : D) (he : same p (l e) (r e)) (hb : l b = r b) :
    l (p e b) = r (p e b) := by
  unfold same at he
  rw [hl,hr,hb]
  have h := rect (l e) (r e) (r b) (r b)
  rw [he,diag] at h
  exact h.symm

-- Recover the selected coordinate of an equation at the masked input.
theorem keep (diag : ∀ x, p x x = x)
    (rect : ∀ a b c d, p (p a b) (p c d) = p a d)
    (l r : D → D)
    (hl : ∀ x y, l (p x y) = p (l x) (l y))
    (hr : ∀ x y, r (p x y) = p (r x) (r y))
    (e b : D) (h : l (p e b) = r (p e b)) :
    same p (l e) (r e) := by
  rw [hl,hr] at h
  have q := rect (l e) (l b) (r e) (r e)
  rw [h,rect,diag] at q
  exact q.symm
#print axioms cancel
#print axioms masked
#print axioms glue
#print axioms keep
end Slice
```
