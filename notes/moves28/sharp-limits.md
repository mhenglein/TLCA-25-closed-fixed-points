# Which hypothesis is doing the work?

29 December 2026 · [Question](sharp-plan.md) · [Proof](sharp.md) · [Reviews](../../reviews/moves28/sharp.md)

## Failed shortcuts

1. Choosing the left term as the whole body loses the right variable, and conversely. Two different programs giving the two substitutions separately do not answer the question.
2. Comparing only the heads Ω cannot merge two unrelated payloads. Given β equality of Ω a b and Ω c d, common reduction and rigidity give both a = c and b = d. See the [independent test](sharp-replay.md). A joint body for two results is a different condition from equality of those results.
3. The raw equation gives a representation with outside head Ω. On the first attempt to use this as a term fixed by h(W(z,–)), the argument W(z,R(x)) was open. A hypothesis about h on closed terms does not supply that instance by direct application. The finite-total hypothesis would also supply only closed instances. We have no counterexample to a separate derivation of the open law.
4. Substituting g everywhere, including inside the raw call, changes the term required to agree with z. The proof changes only the outside and padding applications. It uses precisely the open equation already present in the original head calculation.
5. The proof of the lower bound cannot just stop on a short **right** old path and declare the comparison lost. The right comparison can remain at the same old height by following a selector suffix repeatedly. It is the left height that decreases. Switching to the right parameter invokes the earlier depth cut.
6. Both families attain their first permitted powers under the stated assumptions. Extending the same lower bound indefinitely for any **fixed** such program is false. Changing j after learning the necessary power for the previous program does not help.

## What changes for the global problem

The modification E gives exact thresholds for an entire family without using an open selector assumption. Closed agreement with D is unconditional for selectors. The use of all closed labels is needed only for the further comparison with T. The original upper bound with just one hit and no open assumption is unknown. A family of exact finite thresholds cannot by itself contradict the [existence of some power](../resolution/call-histories.md) at a suitable closed fixed point.

A more decisive test would use one closed program with the same closed fixed classes as T and parameters that expose arbitrarily many levels in both children **on open input**, without losing the free argument. A fixed depth chosen in advance cannot do this. One possible sufficient condition is a term J(x) with J(z) = z, no closed reduct and J(x) = h(W(J(x),J(x))) openly. One could try J(R(x)) in place of the moving parameter. The obligations are preservation of the free name under composition, the all-depth comparison, and finding J for an arbitrary centre or extracting a contradiction when it is absent. Equality of all finite observations would not prove J(z) = z.
