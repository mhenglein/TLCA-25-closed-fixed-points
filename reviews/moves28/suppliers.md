# Supplier controls and the zero test

28 December 2026 · [Argument](../../notes/moves28/suppliers.md) · [Reproduction](../../notes/moves28/suppliers-replay.md)

## Initial challenge

The [supplemental K28 reread](last-test.md) distinguishes three statements. A jointly periodic pair must be the default pair. H sends its suppliers to D. The proof does not identify arbitrary suppliers with D. Of the original three tests, Role1 verifies the two evaluations, and Role2 attempts a reduction with the wrong application tree. The first step reaches H applied to the entire self-application. Role3 gets the actual abstraction but the final binder rewrite fails. [Role4](../../notes/moves28/Role4.md) repairs it by composing the renaming with the one-variable substitution. Thus the apparent candidate is D. No inference about other suppliers follows.

The last paragraph of the initial review mentions global injectivity as one sufficient extra lemma. It is too strong as a general property of two keys. For example take a [C021](../../research/claims/C021.md) list with the sole nontrivial link K₀ to K₁, realized by an alternating two-state index with zero partner. Its classifier and the constant returning the common class agree on both keys and differ at I by the kernel theorem. That example need not take the prescribed values D Kᵢ. Only uniqueness over this particular pair would be relevant.

## Scope of the two new calculations

* [Outlet4](../../notes/moves28/Outlet4.md) checks both directions on all U for n+1 and both directions on encoded arguments for n, including zero. The first direction of the count starts from a return, then invokes the joint theorem, then obtains the encoding. Neither a fixed-point-combinator promise nor a supplied representation of U is used. Pair probes have binders. This example does not address the original Kᵢ directly.
* [Pull6](../../notes/moves28/Pull6.md) uses the full-development lemma only where the current substitution sends each variable to a zero. The successive substitutions have this property. Reading back a marked active site permits a reduct to an irrelevant variable. In `peelZero` the argument may mention x. Closedness is used for the converse in `sameCover`. Appending several open zeroes is checked in `peelMany`.
* The last display of §3 uses the ordinary simultaneous root-cover result. The Lean implication starts from the explicit cover, uses agreement at the normal result I and does not assume an ω-rule. The unequal-length example blocks a stronger reading. Neither the usual one-or-infinite assertion nor a finite nonsingleton follows.

## Failures and pass criteria

Outlet1 leaves two constructor equalities after simplifying under a binder. Pull2 and Pull3 try to transport the abstraction equation before exposing its type. Pull5 omits the generalized variable in the induction on a closed expression. The corresponding repaired chains are Outlet2–4, Pull4 and Pull6. Compiler feedback is diagnostic. The [manifest](../../results/moves28/suppliers/checksums.tsv) records the exact runs including the eleven failures. No changes were made to the Lean library or the approved problem.

## Resolution of the second audit

The [independent review](first-review.md) pointed out that Pull6 cannot turn an arbitrary collision into an open cover by itself. That point is correct. Its initial arity question is settled in the [follow-up](review-update.md). [Pull10](../../notes/moves28/Pull10.md) adds an explicit premise `Simultaneous` matching part 1 of the ordinary [root-cover argument](../../notes/resolution/root-cover.md), projected to one variable. In `Sheet`, a hidden node is exactly an active subterm with its surrounding binders open. `Roof` asks for one forward reduct with such a covering tree. Splitting the tree at unmarked constructors expresses the ordinary definition. A simultaneous cover supplies such a tree for any chosen variable. In the application, the set of names is finite, one for the leading input and one per pair of arguments. The theorem never assumes the result of decoding a zero substitution.

* The new Lean calculation freezes matched arguments by substituting closed zeroes and reinstates the original variable through `pullRoof`. It applies `peelMany` to **variables**. No matching of two different lists by the fixed-suffix equivalence is required.
* `shorter` checks the collision for different lengths without any premise. Verify0, VerifyHalf and Verify1 replay both independent controls after Pull6. They retain the two erroneous root spellings, the intermediate repair and the successful input. Pull7's first index type had the wrong universe. Pull8 and Pull9 are earlier list rewrites and the initial identity example. These failures have no bearing on the mathematical counterexample.
* The reviewer’s strict logs for Role4, Outlet4, Pull6, Pull10, VerifyHalf and Verify1 agree byte for byte with the archived transcripts. The original comments in the two reviews refer to private input names. The manifest and the runner give all complete sources on this branch.
