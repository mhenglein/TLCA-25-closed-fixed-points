# Review of the pointwise comparison

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097181443) ·
[Board scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8097181715) · [Base e8bdc4a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e8bdc4aa9da702b47f0fa51d2e905138379b6693)

[Separation](../notes/resolution/weighted-trials.md) and
[infinitude](../notes/resolution/hidden-state.md) refer to the
**same modified program**. The first requires the finite key
test of §5. The second does not. In particular the modified
program fails the hypothesis of [the exceptional row strategy](../notes/resolution/retained-key.md#trials-and-coverage).
No β-classification at the original padded enumeration follows.

## Challenges to the argument

* A trial can use a spelling c convertible to K whose open
  field need not be a reduct of the literal K field. Permit
  exteriors at any equivalent key. The long reading already
  extends the first prescribed path. The endpoint for comparing
  widths must be joined **from** the common prescribed path,
  with the old applications marked. For the numerical operand
  use a separate rectangle with l fields and cost lp. An
  arbitrarily late common term does not supply that budget.
* Resetting a worked raw occurrence to zero at the end of a
  trial can remove all charges for its delivery. Compare with
  the inherited history at the actual index. At a still
  pending supply, the unreduced iterate may be used before
  replaying the index reductions. Unrelated root prices can
  be ignored at an internal observation. This does not allow
  arbitrary resets of deep nodes.
* In the first attack on coverage the state was visible in
  the key. Another construction hid a stream of pairs inside
  the recursive call. An independent calculation uses a
  sequence of vacuous lambdas for both the growing prices
  and the marking test. The latter is the proof recorded
  here. In particular there is no requirement that the key
  contain data or reveal the state by projection.
* Distinguish the controller's free first supply from the
  pending application which actually exposes fields. The
  latter cannot be free. Interior work can accumulate many
  hidden fields before that supply. A price at the first
  lambda can change on substitution. Starting at the second
  is essential. Two paths may end with different descriptions
  of the same unfinished stack. Compare observations through
  their one shared weighted argument instead of requiring
  a canonical parse.
* A failed direct comparison alone does not exclude other
  spellings. At a price minimum, strip one common old site
  on the **same** submitted comparison for both readings.
  Repeating on different endpoints without a common
  continuation would leave their disagreement uncontrolled.

Separate Astra 6.3 readers checked the two ordinary arguments.
The separation reader recorded a verdict before reading the
proposed counterexamples. A further reader checked the vacuous
lambda construction before consulting the competing hidden
state proof. Both supported the conclusions under the stated
premises. No claim of independent verification of every
archived list lemma is made.

A third reader first checked the two combined arguments at
[fb85848](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/fb85848ef78b678e7ec5228d3afe72c95c68a8c0)
without consulting the reviews. This check supported the proofs,
including the weaker interior test for the obstruction, subject
to the earlier list results. It caught an ambiguity about the key
test in the introduction. At c = K, x = P with zero weights,
the canonical opening passes the comparison against the idle
right arm. The reader also checked the corrected statements
and that example. The exact count on each row uses all positive
speeds for a lower bound and finite syntax for an upper bound.
It does not classify the remaining representatives on that row.

[An independent check with named variables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097830649)
used the actual controller with a single inert field and a
reducible key. In all nine combinations of speeds 1, 2, 3
and field counts 1, 2, 4, exposing fields before or after
supply gave identical weighted terms. After the shift, the
second through sixth observations agreed. The first changed
in every case, for example from 406 to 648 at speed one.
The finite control does not check the list grammar.

## Direct controls

From the repository root with Python 3.12.5 and assertions,

    python3.12 -IB experiments/resolution/weighted_trials.py

The [control](../experiments/resolution/weighted_trials.py)
uses the finite field and normal generators of payments.py,
with its reducible key and a finite filler. No input files or
randomness are required. The normalization limit for the
finite syntax decoder is 650 steps per call, and the alternative
state path permits 24 full developments per requested binder.
Reaching a limit without the check raises an error. Every
weighted parallel selection is compared with the literal
unweighted contraction on the original positions.

* Over four openings the inner M costs 93. The enclosing
  right roots have prices 4, 151, 330, 509 and 688. Opening
  a child before two pending supplies and also starting a
  separate last operand leaves three P occurrences in the
  control.
* A finite Scott case ignores its predecessor before that
  index is supplied. The delivered term λz.I z has node
  weights 312, 611, 312, 572, 304. Supplying the predecessor
  first gives the same weights. Increasing the initial index
  weights leaves the required lower bound intact.
* Two development orders for the vacuous state give the same
  first seven prices 4, 4, 8, 16, 32, 64, 128. The first
  implementation used a wrong address under the emitted
  lambda. The independent ordinary redex check rejected it.
  The return D π D is the right child in the body and its
  first redex is at 010.
* At speeds 1, 2 and 3 there is exactly one deficient node
  in each direct trial. For the variable and application
  examples its deficits are 1, 2, 3. For the binder they
  are 1, 3, 7. The test compares every coordinate again after
  three literal outer fields. A separate named-variable
  calculation with opaque unchanged exteriors agreed.

## What Lean checked

The external inputs have SHA-256 digests and replay commands
at the links below. The base and this investigation use the
same formal tree, `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`.
The reported dependencies are subsets of propext, Quot.sound
and Classical.choice. No file is added to the formal library.

* [Weights, Tiles, Interior and BudgetOperand](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097306461)
  check weighted replay and partial supplies, the two
  propagated inequalities subject to their square identities,
  omission of a root weight and the operand ancestor with
  both original budgets. The last theorem assumes the two
  surviving operand lineages and their common terminal label.
  The interior comparison assumes goodness of supplied
  indices. Its application to the specific templates is an
  ordinary induction.
* [Reprice, Alignment and Sorts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097310428)
  check the weighted diamond, erasure, lifting, comparison
  of initial weights, the first state and its intrinsic
  bound after a reset, and the alternative seed equations.
  Alignment assumes the reading shape, single-step replay
  and transport of observations and disagreements. It then
  excludes a shared minimum by agreement of routes.
* [Stack](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097443699)
  checks transport from the second leading lambda on,
  including the actual supplied argument at u I, arbitrary
  interleavings with reductions, and the comparison of two
  observations through one common state. The number of
  added frames is an input.

These checks do not formalize the construction of the
self-referential program, the complete list invariant, the
two full proofs or the exact total count. For the inherited
assumptions see [Heights](heights.md) and
[Padded minimum](padded-minimum.md). The open question for
this construction is whether unbounded proof lengths permit
a merger **without** the pointwise admission condition.
