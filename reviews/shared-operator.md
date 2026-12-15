# Checking the shared program and the two quotients

15 December 2026 · [Argument](../notes/shared-operator.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752828679) · Local base `6bc793889827b2550f3ae54021206072d53ac616`

**Independent checks.** Two readings found the same nested computation with opposite uses of the parameter. A direct attempt at a choice through V(F,X) replaced the outer h by an independent g. At g = F this still leaves the wrong body under the recursive binder. The successful specialization to I reduces inside both controllers. The claim concerns two successive applications. One need not assume the image of a single application consists of choices. A further reading checked the application markings through arbitrary substitutions and the use of the same t in every slot. The proof now explains why a term J convertible to I takes the weak head calculation to the literal next tail and which classifier promise is required.

An independent review checked the prime-block diagonal, followed by a second check of the two-quotient version. Earlier versions varied the cycle count upon identifying names. Adding new cycles only at a certified event restores fixed computable counts. The old names must remain available. In the race, outputs on anchors are matched to anchors and the other outputs need old matches only if no event occurs. An event after successful matching preserves the matched equalities. Reversing the wrong direction of the integer shift would give ordinary commutation. On the negative side, the proof excludes a uniform algorithm even on the weaker promises. It does not exclude algorithms chosen individually, and the oracle upper bound makes no totalization claim on arbitrary nonperiodic names.

**Lean question.** Does β-reduction of the actual shared controller followed by finite exhaustion imply constancy of the square on the whole fixed promise? Tested on Lean 4.33.1 by stdin with one thread and [FiniteSections.Tag](../formal/FrontierResearch/FiniteSections/Tag.lean), using [Flexible.finite](../formal/FrontierResearch/Flexible.lean#L145). In the scratch namespace FrontierResearch.Shared the definitions were

    D s t = λd h y.(s h) (d d h (t h y))
    run2 s t g x = (D s t) (D s t) g x
    mix F t X = run2 I t F (run2 t I F X)
    fam F X = λt.mix F t X
    stop = λh y.I.

Here fam uses the literal body on an extended variable type. Theorem runLaw contracts three head redexes to (s g)(run2 s t g (t g x)). Theorem runSub commutes this syntax with substitution. Theorem read applies fam at any t. Theorem runFixed takes a fixed proof at t g to one at s g. Using it twice gives stays at F. Theorem bridge uses the common input from Flexible.finite and compares fam at any two arguments via that input. Theorem reset gives a common value at stop. The checked conclusion was

    double (finite : ¬ Infinite F) (fx : Fixed F X) (fy : Fixed F Y) :
      Beta (mix F ident X) (mix F ident Y).

The axiom check reported propext, Classical.choice and Quot.sound. Each identity wrapper in mix F ident reduces by one ordinary β step under the three binders, verified separately on syntax. The terminal classification at count two, markings on arbitrary proofs, computable invariants and constructions on names are ordinary arguments. No formal library addition.

**Bounded checks.** Run `python3.12 -B experiments/shared-operator/trace.py` with Python 3.12.4. [Script](../experiments/shared-operator/trace.py) SHA-256 `676b6c7d02c9fef4435fdd030196d2818a19b0a165dbcf41917910c02fe86ef4`, [fixture](../results/shared-operator/trace.json) SHA-256 `0756656d047c599f57b340d0edb256dc05b93ca4e27f15743524bf96411d84ae`.

* Checked 1,296 three-step unfoldings, including free inputs and Ω, 36 resets and both identity wrappers by [independent substitutions](../experiments/regular-separation/probe.py). Of 3,413 transformations of one through five points, 257 had constant square. Of these 242 varied at one step. All of the latter used at least three points.
* Two anchors, primes 5,7,11,13 and offset subsets of size at most three gave 700 sets, of which 332 admitted no preserving reversal distinguishing the anchors. Checked all 261,432 relevant pairs of quotient maps directly on the support and compared counts with reflection symmetry. The set {0,1,3} passes at 5 and fails at the larger primes. No set of at most two offsets failed. Checked the compensating reflection on 364 choices of phase and offset. These calculations test the local diagrams only.
