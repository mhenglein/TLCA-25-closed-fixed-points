# Checks for changing a parameter along a history

16 December 2026 · [Proof](../notes/driven-returns.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757121864) · Local base `fbbf5c1688ea5c7b4113eb25d2e18985ab73a4d2`

## Changes after testing

* The initial plan was to obtain an erasure bound directly by inserting two colliding seeds in a long computation. There is a gap between eventual loss of an input and losing it at a particular step. A reader isolated the case where the first loss is later than the observation. The note uses persistent open need only after establishing the erasure-depth hypothesis. A different reading with nested marks also gave the head-call obstruction. Section 3 instead restarts the induction on a smaller literal target.
* An independent reading checked that the operator region may absorb a stack even with copies of masks inside the arguments and found the single-input control in §3. The cutoff tests Dⁿ⁻ᵇ t rather than t. Forward closure is explicit. The same reader checked the strengthened replication argument and the fibre quantifiers.
* That reader found a [direction error](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757661690) in my first draft of §4. The exact target after replacing t by u occurs at T(Dᵇ u). This is the replacement conclusion. For the canonical spelling, expand u to Dᵇ u in the stationary calculation before using that path. For other spellings move all these disjoint occurrences to one common reduct. Only one fixed change to the terminal target is necessary. No assertion about the literal direction follows for a merely pointwise equal program.
* Two readers checked the example. The proof at a malformed input must allow extra operands on c and use head computation on a fixed spelling of t, not an arbitrarily long computation starting from a different spelling each time. One reading strengthened the estimate to exact predecessor depths of the displayed witnesses. The other also checked the distinct fixed abstractions with arbitrary nonnormal bodies. This supplies the entire cardinality, without identifying all representatives. The example settles neither the finite-count case nor the unrestricted possibility of replacement on B(D).

## Local syntax check

Lean 4.33.1, `lake env lean --stdin` from `formal/` with one thread, importing FrontierResearch.Recurrence. The question was whether one can strengthen [Mask.pull](../formal/FrontierResearch/BohmView.lean#L91) to require an actual reduction from the filled open region, particularly when the mark supplies the operator of a redex.

Use a variable x and substitution s on the same alphabet, fixing all variables other than x. Replace Mask by R x s, with an unchanged-variable rule only at i ≠ x with s i = i. A hidden region now requires Head x m **and** Red (sub s m) n. Use the two-child application rule and the binder rule at some x, up s. The test checked

    Red (sub s m) n → ∃ q, Red m q ∧ R x s q n
    R x s q n → Red (sub s q) n

for arbitrary syntax, with decidable equality of the alphabet in the first statement. In the contraction case the saved body path is substituted after the inserted operands have reduced. The proof uses a simultaneous substitution lemma and Red restricted under renaming. Initial attempts needed the explicit condition on s in the variable case and reduction of plug under a shifted substitution in the root case. Lean reported [propext, Classical.choice, Quot.sound] for exactPull and no axioms for R.real. Combining adjacent regions to make them maximal, the quantitative deductions, use of replication and the history test are ordinary arguments.

## Directed controls

Python 3.12.4, `python3.12 -B experiments/driven-returns/trace.py`, deterministic, no search for negative equations. A second run with `-OB` matched the [fixture](../results/driven-returns/trace.json). SHA-256 of [script](../experiments/driven-returns/trace.py) `567386e853ec15fad4ee0f9a204a9e7c9a552c7c61401d61eadd41f2662fc718`, fixture `2dea954d4fa8c2382ef9ec3878e9f04b5abb4c01fa544a00762ff95e541392ac`, [probe](../experiments/regular-separation/probe.py) `d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b`, [fresh-name replay](../experiments/fixed-descent/control.py) `1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f`.

The nine runs with m from 0 to 8 start with all m+1 wrappers. They total 3,171 contractions. Each uses the actual two recursive programs on Scott numerals, reduces the innermost remaining wrapper, then performs head steps inside its binder with a 999-step limit per stage. Every intermediate Step and the final Stop are checked literally. Six constant abstractions include Ω and an unevaluated application of A as bodies. For the five-round expansion use distinct free names for P,D,T at lengths 0 to 5. In each round select only redexes present initially and develop them inside first, leaving L P and R P intact. Check against the symbolic iteration vₙ. At length 5 the five rounds selected 5, 121, 121, 121 and 55 sites. Every contraction in all checks uses both de Bruijn substitution and the separate fresh-name implementation.
