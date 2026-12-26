# Review of the padded minimum

26 December 2026 · [Argument](../notes/resolution/padded-minimum.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8093124155) · [Original comparison](../notes/resolution/payments.md)

**Conditional result.** At any finite minimum with at most eight
left rounds the number of fields h is bounded by the written terms
and selections. Together with the key estimate this contradicts
approval at the specified indices. The claim is about minimizers.
It places no universal upper bound on the number of fields that a
short term can generate. It requires the repaired list invariant,
the free delivery and the retained-key argument on the same installed
terms. The calculation does not need the fresh packet proof of the
upper ceiling for arbitrary spellings or a tester for c.e. predicates.

## Objections and repairs

The separate readings covered the operand lineage, the alignment,
the payment at the deadline, the order of the repairs and the
effect of substitution on bound uses. The points below affected
the proof.

* A first argument used a surviving application to infer that its
  current right binder was present on that edge earlier. This is
  false for (λv.F_K^d(B v)) B. On reversal, the outside supply
  groups the whole suffix, including the final unit. The intervals
  then nest. The repaired proof charges both binder histories at
  the first B M. The stopping argument must also exclude the
  surviving application as the left child of another application.
* A reading can traverse redexes the submitted paths never use.
  Only the projections of prescribed selections are charged. In
  particular the ninth round can be necessary. The first round
  appended in the old operand uses only redexes present at T.
  It cannot be replaced in the argument by the largest charge
  among the contractions previously taken.
* To get polynomial padding, choose the least eligible binder
  after each fresh numbering. No smaller number before the chosen
  application can become eligible. The next application itself
  can be earlier. The lasting consequence concerns a λ whose body
  has been entered. A later repair cannot consume that λ. Along a
  consumed binder's ancestry, outside substitution preserves the
  paths to its bound uses, even for an open term.
* Use a single prescribed path and finally join the two continuations
  with the old applications marked. Agreement at two unrelated
  endpoints would not suffice for the interval argument. Through
  h+1 common positions, the short route enters the old child once
  more than the long route. Only then take the intrinsic rightmost
  binder. Counting the separate terminal as that extra old choice
  would give the wrong width.
* Both height and price concern the same trial. The index rule can
  be computed from literal strings before checking equality against
  the installed operator. It never uses the unknown h. The numerical
  charge protects no new row at a key inequivalent to K.

## Controls

Run from the root with Python 3.12.5 and assertions enabled.

    python3.12 -IB experiments/resolution/padded_minimum.py

The [script](../experiments/resolution/padded_minimum.py) uses the finite
field of [payments.py](../experiments/resolution/payments.py). It checks
each unlabelled parallel result separately and uses no random seed.

1. With nested identity spines of lengths 22 and 30, the right
   depths in the prescribed order are 48, 70, 74. Reversing the
   first two choices gives 48, 48, 74. Only the latter violates
   the per-step cap 22. Both reach the same decorated term.
2. Supplying the operand from outside costs 2, 4, 6, 8, 10 brackets
   on B M with zero through four identities. Reversing an iterator
   with 32 fields from right depth 24 exhibits absorption at the
   outside argument. The same calculation after that supply keeps
   the terminal edge separate.
3. At delays 0, 1, 18 the trial uses 1, 1, 1, 1, 251, 1, 2, 2
   selections with this finite template. The largest charge
   including endpoint redexes is 20. These numbers depend on the
   template. The proof uses the actual counts, including copies.
4. For the deadline put X = B M B D I P and
   E_k(z) = (λu.Ω k V(k,z)) I P, with u fresh. Take a literal
   abstraction K, k = C₁₈(K), c = C₃₆(K) in the
   [dummy-supply notation](../notes/resolution/payments.md#2-a-trial-at-height-one).
   From X take B M, the three selector steps, j, r with restoration,
   s and t. At t also open just the fresh old B B. This gives
   E_K(X). Thus E_k(X) reaches F_k(E_K(X)) in eight rounds by
   contracting the outer pending u in the last round. F_c(E_k(X))
   reaches that endpoint in 18 rounds on the four key copies.
   The largest contracted binder charges by round are
   0, 1, 2, 3, 8, 9, 11, 12. The next old B M at the endpoint
   has 25. On the reading finishing X around the unopened child,
   the first start projects in round eight, B M in nine.

The last example also works as a trial on a *different* schedule.
Choose it at index zero with delay zero and give the complete
tail delay three before installation. The key costs 36 against 35.
X has height one, since its operator is a zero and it can expose
F_K(P). Each printed field or default has height at least one.
Finishing the pending u is free, so E_k(X) has height two by the
field bounds. It uniquely minimizes there. This does not challenge
the rule in the new argument.

## Machine checks and limits

The [three public inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8093927804)
include SHA-256 digests. After building
`lake build FrontierResearch.Directed.Budget` in `formal/`, run each
retrieved block separately with Lean 4.33.1.

    LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin

* `Charge.perRound` and `Charge.product` check the bracket-count
  projection on scoped terms. They omit the order of the words.
* `PaidGrid.price` and `PaidGrid.excluded` use the actual parallel
  relation with the grid and the local rectangle alternative as
  hypotheses. The latter requires a height bound and the index charge.
* `RepairOrder.noEarlier` and `RepairOrder.stays` assume the one-step
  histories, singleton preimages and earlier syntax. The polynomial
  estimate takes path growth and noncrossing as inputs.

All three retrieved sources matched their hashes and passed with
warnings as errors. Printed dependencies are subsets of propext,
Classical.choice and Quot.sound. The first local replay of Grid
needed its imported module built in the new checkout.

Additional private checks during review exercised the common
operand labels, strict decrease under renumbering, stopping at
both edges, width pullback, the deadline and outside substitution.
Separate direct interpreters checked 1,012 residual tiles with
44 repairs, 418 two-colour tiles and 153 ordered repairs with
2,418 tiles. These are review observations. Only the public
blocks and the repository control above are offered here for
independent replay. No universal controller was executed.
The actual history transfer, protection of the chosen positions,
noncrossing and installation are ordinary arguments. The first
unresolved case is a change to a print with a longer left proof.

## Combined review

An independent reading of all seven changes at
[d85f2f8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/d85f2f8b638250019efe4a7011e4b886815bd226)
found no blocking gap under the stated single-list premises. Section 5
now spells out the continuation from Dⱼ used in that reading.
The reviewer reran all three Lean inputs and the direct control.
A separate positional calculation also compared the short, long and
prescribed paths on the ninth-round control. With zero and two
extra tail openings the full weight maps agreed at 759 and 761
positive sites respectively. Before repair the extra unit joined
the preceding interval. At the repaired cut it stayed on the last
edge, leaving equal internal prefixes of total width two. This
additional check was private. It tests the cut on a finite example
and supplies no bound for the remaining longer proofs.
