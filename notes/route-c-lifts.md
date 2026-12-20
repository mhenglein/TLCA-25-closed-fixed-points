# Which history assignments give genuine fixed answers?

20 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7889853558)
· [Problem](../research/problem.md) · [Controls](../experiments/route-c/lifts.py)

**Ordinary argument.** At a single closed F one computable array tests
two claims. A lift means a genuine β-fixed representative of a class
fixed after adding equations. On this array, arbitrarily late lifts
imply **precompleteness** of the fixed answers. Even two conditional
proofs about one genuine answer can give a computable infinite sequence.
Neither conclusion needs an equality oracle.

This changes [§§48–49](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5ae8d8eafbba3331dc4e87191660d9aa61ee1917/notes/universal-dec20.md#48-keeping-two-supplied-answers-distinct-in-a-test-on-histories).
We test all enumerable ground rules on one array. Auxiliary hypotheses
must use untouched slots. Their set need not be enumerable. We do not
claim these implications for the original array.

## Two tests

Number closed solutions by finite proofs of F X =β X. Invalid codes
name an ordinary self-application solution d. Outputs of W below are
certified names. Let φₑ(e) denote diagonal program execution.

* A **binary choice** for distinct fixed a,b is a total computable W
  with W(e) equal in β to a or b respectively when φₑ(e) returns 0 or 1.
  In every other case W(e) may be any genuine solution.
* **Precompleteness** asks for a total computable W with W(e) equal in β
  to the solution named by φₑ(e) whenever defined. Compiling programs
  ignoring their argument then covers every partial computable function.

There are closed texts h(s,k), computable from F, slot s = (row,column)
and time k, with h(s,k) =β F h(s,k+1). Each row has infinitely many
**free** slots, meaning never reserved in the construction below.
Take any computably enumerable list U of finitary Boolean formulas about
closed equalities, true when equality means β. Always include the axioms
of an applicative congruence, β and distinct Church selectors.

At cutoff n use only free slots of rows ≥ n. Add their adjacent equations
h(s,k) = h(s,k+1) at all times. A pin gives a slot a certified solution
as value at all times. Allow one value per slot in each assignment.
Every simultaneous assignment is consistent with U for all sufficiently
large n, depending on U. Proofs are finite propositional derivations.

1. A binary choice for a,b exists **iff** for some U at unbounded cutoffs
   one can find a single actual solution X and two finite assignments, with
   proofs of X = a under the first and X = b under the second.
2. The numbering is precomplete **iff** for some U at unbounded cutoffs
   an actual solution X equals some h(s,k) in the theory **without pins**.

Witnesses may vary with n. U stays the same across n in each test.
Given W, one slot suffices at every cutoff. In (1) X need not equal any
slot. One may use X = Fᵐ Y with a β-fixedness certificate. A positive
period of Y alone does not qualify.

## From proofs to choices

Enumerate jobs with a separate number j for every set of parameters
below, including every program printing a possible U. Job j can reserve
only slots of rows ≥ j. It acts at most once. Run fairly, checking
availability again immediately before reservation. Enumerate all finite
proofs, so rejecting a stale proof never retires the job.

* For U search for a finite contradiction with adjacent equations and
  finite pins. On a hit reserve all used slots and fill them as pinned,
  with default d.
* For U,a,b,e search for the two proofs in (1), with certified X. Use
  all certified pairs without testing inequality. Reserve the union of
  their supports. When φₑ(e) returns 0 or 1, even if earlier, fill this
  union according to the selected proof, with default d.
* For U,e search for the proof in (2), with certified X. Reserve its
  support including the compared slot. When φₑ(e) returns, fill that
  slot with the named solution and all other reserved slots with d.

Support includes **every** slot used for an adjacent equation or pin.
Search on currently unreserved slots. Arbitrary texts occurring in β
proofs or U require no permission. Never release a reservation, even
on permanent wait. A row i can lose slots only to jobs 0 through i,
each finitely many. No truth or termination test is run on programs.

Use the [waiting construction](../research/approaches/A019.md#a-general-waiting-argument)
on closed syntax. From a proposed index computing the h texts, compile
the program for (s,k) that simulates k stages. It asks to denote the
instructed closed term if filled, otherwise F applied to the text at
(s,k+1). A syntax totalizer supplies the text without executing that
request. The numerical recursion theorem fixes the proposed index.
Stage operations dovetail bounded simulations and finite proof checks.
Generating a text is total, so each request terminates. If a fill occurs
at stage t, all entries from t on have that value in β. Backwards
induction gives it at every earlier time since F fixes the value.
Thus the history law holds also across a fill.

For true U its contradiction job cannot fire. Filling its finite support
would make every assumption of the contradiction true in β. Thus at
cutoffs above that job any assignment to free slots is consistent by
propositional compactness. No decision on free slots is involved.

For either test and each e take a witness above its job number. If
that job never acted, this witness would stay available through its
finite check. Hence searching for the job's actual reservation gives
a total computable W(e), the X recorded then. Its proof may differ
from the witness. Whenever a reply is required, the selected proof's
entire support is filled. All its used assumptions now hold in β,
so its conclusion holds in β. In (2) this gives the requested name
up to β. This reasoning uses only one branch per job.

## If all slots must be usable

For either test separately there is also a version with a **computably
enumerable theory** and U fixed in advance. Give each e a private
computable array. Allow only its own search job on that whole array
and one contradiction job for U there. Run the same construction.
The latter job cannot act. If every search job acts we again obtain W.
Otherwise fix one e whose job never acts. Its whole array allows
arbitrary simultaneous pins, yet the test fails even at cutoff zero
using all its adjacent equations. Choosing such an e need not be
effective. This gives up using the same array across all U.

## From choices to proofs

In (1) compile for every closed text t a program q(t) ignoring its
argument and returning 0 on seeing t =β a or 1 on seeing t =β b.
Put Xₜ = W(q(t)). Print both clauses into one U for all texts t,

    t = a  ⇒  Xₜ = a,             t = b  ⇒  Xₜ = b.

These are true ground formulas. For t = h(s,0), pin s in the two ways.
In (2) instead have q(t) return a solution certificate upon seeing
F t =β t. Print F t = t ⇒ Xₜ = t. The adjacent equation and the history
law prove the premise at t = h(s,0). All compilation is external on
syntax. No λ-term quotes t or implements W on arbitrary operands.

Either success with two distinct answers gives a computable sequence
starting with a,b. Given the finite distinct prefix, use the recursion
theorem for a program e watching W(e) for β-equality with any prefix
member. On matching a return 1, on any other match return 0. Either
match contradicts the choice law, so append W(e). Precompleteness
supplies binary choice by translating the two requests to names.

**Boundary.** Under finite exhaustion by at least two classes, for
each true U a single late cutoff excludes every pair of different
roots in (1), by taking a maximum over the finite representative list.
In particular, suppose a closed expression on free entries beyond the
cutoff reaches a β-fixed class c after finitely many steps of F.
Substitute actual solutions for those slots, one per slot across all
times. **Every substitution that eventually reaches a fixed point
reaches c**, even with different delays. In (1) take X to be the
original expression advanced by the larger delay. Use no pins for
the first proof and the substitution for the second. Congruence and
the two genuine returns give both proofs.

The unresolved step is forcing a change of answer while proving actual
fixedness. Even a product preserving fixed inputs [can fail this](route-c-inert.md).
Q001 is open.

Run `python3.12 -B experiments/route-c/lifts.py`. The finite control
uses two roots and a 2-cycle. It checks 1,352 pairs of conditions,
2,197 signal schedules and six reservation orders. Omitting adjacent-only
slots fails 43,008 branch and state checks. These checks test the
scheduling argument only.
