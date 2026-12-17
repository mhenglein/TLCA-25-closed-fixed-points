# Review of free substitutions

17 December 2026 · [Proof](../notes/free-substitutions.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7810384415) · codex/tlca-25-20261214 from 5560ca979451c0e741a93607df84812d5170f1ac. The revision and clean reproduction are recorded on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Findings and attempted falsification

* The [earlier question](../notes/fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level) concerned one link that already defeated a proposed proof of coverage. In the symmetric version of the protected input, its specified substitutions give no saving at the key needed to collapse the construction. Independent review of the two literal wrappers gave the stronger exact-endpoint argument of §2. Use the **deterministic** first binder. An arbitrary later split could enlarge the endpoint. For cyclic dependencies a new J match must already contain the thread at that endpoint. Its first field cannot be an unapplied local variable. The J generator positions checked in [Key feedback](../notes/key-feedback.md#2-making-the-keys-visible) have just the required bare parameter.
* At any common rank bound ωᵐ and common linear growth bound, §6 gives a count for the entire restricted program. The proof allows early exit when no tag at a level gives a merge. At an exit every tag of that family is fixed before using the no-merge hypothesis. In the other case the finitely many earlier equalities hold independently of the new tag. All comparisons with a special output compare **first** fields. The initial bound at an ordinary release compares the J **stage parameter**. Keeping these two comparisons separate prevents a circular use of the link.
* An earlier two-register iteration could read a more expensive key at the second opening but could only guarantee growth by one at the first. An independent check identified the missing factor. In §§5–6 all the lower layers use stride one. Only the final controller updates L times. The single-register iteration uses the entire earlier update at each step. At a limit the same lower bound must be proved simultaneously at every earlier rank. A fresh choice of rank at each site of a trial is allowed within the common bound.
* The upper calculation in §7 uses just one fixed address per tag and level. An alternative proposed during review used fresh later addresses for each register. With a fixed table, the tree union argument works because the same release has the same complete path, and the other enabled events are disjoint. Independent review checked this argument and the ordinary inside-out addition rule. Knowing the external price of two arbitrary terms would give no such union rule. Formula (11) takes only one replacement from an arbitrary comparison. Its allowance remains valid when it is the only replacement. This gives the converse bound even for different trees compared via other starting terms.
* A final independent read of §§4–7 found no gap in the induction or the rank formula. The calculation rules out the proposed diagonal by iterating a finite tower through words of growing lengths. The simple attempt to replace the level by a changing numeral lacks a return proof. No upper bound of two has been proved for the restricted printer, and no separation has been proved for the unrestricted one. [Q001](../research/problem.md) is open.

## Replay

From the checkout with the pinned Lean available, run

```sh
set -e -o pipefail
python3.12 experiments/free-substitutions/trace.py | diff - results/free-substitutions/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/free-substitutions/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script](../experiments/free-substitutions/trace.py) 3a70772f67c0b8864d8a0b16e2dad3c173e8ebbeb7de9140a8200749522fc46b
* [Imported evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Result](../results/free-substitutions/check.json) b61988f62b14dda7c52f158c1a04545dbf978e5e6ff344b784dcde4a919f1f5d

Python 3.12.4 PASS. The closed control uses a normal tuple with separate entries for the three active levels, literal spine numerals, the guarded releases and Ω on the backs. It uses stubs in J and after the table. It checks all 576 pairs from 24 initial trees and 240 turns of (10), including the uniform path via a back, both paths to the common register, the actual thread positions and the selected child. It tests the rank recurrence against a second calculation scanning branch words in the opposite direction. The output lists coefficients in descending order from ω². It replays the paths specified by the union rule. It does not enumerate all β paths or implement the general trial verifier.

Lean 4.33.1 stdin PASS. Does the lower-bound induction work at an arbitrary well-founded block? The script emits FreeSubstitutions.block taking a step at a strictly smaller rank or the raw bound, with the eventual thread bound as a premise. For a nonzero limit an attained finite price occurs earlier. Inherited prices can be traced to the base or to a successor at which a replacement was used. This is why the premise can use the same step formulation at every rank. FreeSubstitutions.move iterates the assumed lower shift horizontally. Both proofs have no axiom dependencies. FreeSubstitutions.escape checks the final growth contradiction with propext, Classical.choice and Quot.sound. The ordinal arithmetic, cofinality and the λ-calculus and residual premises remain ordinary proofs. No new Lean files or full builds.
