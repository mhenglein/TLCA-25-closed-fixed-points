# Which feedback arguments survived?

28 December 2026 · [Proof](diagonal.md) · [Manifest](../../results/moves28/diagonal/checksums.tsv) · [Independent readback](../../reviews/moves28/diagonal-independent.md)

## 1. Equation versus family

The [earlier result](rows.md) counts fixed points of each H_z. With O z = H_z, applying λx.O (q x) to U gives H_{q U}. It does not supply the additional U argument. The diagnostic ProfileFail preserves that exact failed proof. ProfileTest and ContextChecks verify the correct diagonal, the unique label of any fixed state and the constant controls.

Alternative uses the ordinary fixed-point operator to build a term W satisfying W x = H_{q(W x)}(W(s x)). With s = I these are fixed. There is no proof of separation from that equation alone. In particular with q constantly A every fixed state equals D. The proof for [the new V](diagonal.md#3-the-supplier-and-its-last-operand) depends on the order of the three head supplies and survival of the last operand. It cannot simply be attributed to an arbitrary solution of the equation. The earlier infinitude derivation conditional on a distinguished label being stable over the whole fixed set of its row remains valid. Congruence of z ↦ H_z follows from the actual closed family.

## 2. External choice

A test of arguments using only a set of classes is informative. Keep the actual rows, pick z ≠ A and one fixed state U of H_z. By separation at I, U differs from D. The external function on β-classes that sends U to z and everything else to A gives exactly the two diagonal solutions U,D. It works because every other solution would be in the singleton row.

This particular selector cannot be a closed λ-term. For instance, equality of its output to A would be a searchable saturated predicate with a singleton complement. Applying [room](Diag14.md) to that predicate would give an injective family in that one class. The same objection applies to any nonempty finite complement. The abstract calculation only tests what one may infer **without** realizability of the selector. The W27 descent explicitly uses the syntax of a closed q.

Nor does a proof that U I and D I differ in β automatically produce a difference of their finite views. The ViewGap control checks a conditional finite-observation route. Its extra premise must be established independently.

## 3. Other transitions and the missing coverage

Stationary proves fixedness when s x = x. Its original heading uses “periodic” for that one-step equality, and its introductory comment suggests necessity. The checked implication has only the displayed sufficient hypothesis. [The later exact test](diagonal.md#5-which-other-states-give-solutions) treats eventual stationarity and includes a direct check outside that test's initial assumption. Scope separates every nonreference diagonal solution from the entire identity family under finiteness. It gives no surjectivity result.

For fixed q the image of the identity family up to β is searchable. Enumerate interpreter codes and equality witnesses. A positive classifier for this image may change q, hence also the image. One can instead classify the union over **all** closed q and all x at the same installed data. This union is again searchable by the same enumeration of two inputs and is saturated. Applying [the fixed-reference test](rows.md#2-two-uses-of-one-block-classification) gives a single closed q′ returning A exactly on the union. In particular every V for q′ with s = I returns the reference label, so it equals D. This avoids self-reference for the inclusion alone. It leaves open whether any fixed state survives outside the union, with its own label equal to the one prescribed by q′. The original PrintedA discussion asked for the much stronger exact classifier for **its own** image.

The direct constant, row-stability, view and image arguments stop here. A way to falsify the remaining coverage hope is to build an explicit list selector with a reference label forced on the entire marked family, while a second construction delays the exposed head and stays outside it. One must bound comparisons against the actual printed expressions under arbitrary reductions. Replacing an index application by a β-equal expression without a size argument can destroy the induction. [Further question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8166405753).

The archives in [the results directory](../../results/moves28/diagonal) keep the original overlapping accounts and failed controls. The argument here and [the review](../../reviews/moves28/diagonal.md) qualify the early statements about the selector, the alternative supplier and stationary states.
