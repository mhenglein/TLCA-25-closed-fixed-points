# Review of the time and height estimates

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724603153) · [Ordinary argument](../notes/recurring-visits.md) · base `5dc481a68facb9067ad77ec37f7ed717c407dd15`

## Dependencies and independent readings

The inputs from the earlier notes are the closure correspondence for a single contraction, the gate simulation, and the transfer of displays and permanent frames. The latter is needed even to identify which segment is compared. None assumes that a periodic point normalizes. Finite fixed count supplies collisions at arbitrarily large tree sizes. Equal rates alone would not supply the recurrence cutoff.

* An independent proof reading of §§1–4 checked that the exterior visits are singleton groups, including after descents, and that setup visits are charged inside the same interval. The same conversion between two decorated solutions gives the height thresholds for gate transfer in all contexts. The reading requested the qualification about stored closures and permanence in §2, now explicit. A finite history only reproduces the visits up to the selected push. The transfer of permanence uses the periodic terminal separately.
* A separate reading checked the driver with the two initial builders, including both recurrences. The non-top accumulated frames span the slow computation at all stages. The previous completed peak and the current peak differ by O(n), enough at every prefix time. The reader also checked that cofinal marks rather than a bound on every gap suffice for separation.
* A different way to see why this particular example is excluded is that any nested pair of sufficiently tall completed intervals in a loop has bounded duration ratio, since the two are in one stage. A high tree gate has a tall descendant near half its generation with unbounded duration ratio. The two-way transfer in [the earlier argument](../notes/divergent-cost.md#3-what-a-single-collision-forces-in-an-infinite-segment) would transport both inside a bounded-generation interval, where deleting added gate work costs bounded factors. This observation from the second reading means that the example tests the **stated rate invariant**, without claiming that no modification of its proof could separate the loops.

The marking at an arbitrary depth has estimates independent of that depth **before** converting back to naked points. Using this uniformity after transport at indefinitely increasing depths would leave a gap. The theorem uses one fixed depth to transport all its marks.

## Bounded checks

Run `python3.12 -B experiments/recurring-visits/trace.py` with Python 3.12.4. It checks the [recorded values](../results/recurring-visits/trace.json) using the [previous closure machine](../experiments/divergent-cost/trace.py) and de Bruijn substitution. No randomness. The source and counts were independently read back.

* 39 stages for m = 2,3,4,5, each run capped at 300,000 visits, gave 529,106 visits overall and 799 body intervals of height at least two. These include the outer continuation intervals. Compare the exact driver length n+8, peak and measured body length against sₙ + 8 + 4n + 7(qₙ−1). For the failed initial builders, the first six blocks between pushes at an empty stack have lengths 8,8,9,15,4,5. The fifth should have been a driver of length ten in the proposed alternation.
* All 22 application trees of two through five leaves, with operator I and five generations, gave 110 prefixes and 1,320 weighted comparisons. Use weights A raised to minus the distance from four chosen centers, for A = 1,2,3. Each run has a cap of 50,000. These prefixes exercise the estimates for a gate simulation without assuming a collision at I.
* 1,735 contractions from small terms and specific loops gave 6,381 groups, including 2,616 singleton exterior visits. Check the retained actions against execution after direct contraction. Only the first 500 source visits are used. A trailing incomplete group at the cap is omitted.

The machine samples do not verify uniformity, all future visits, or transfer through arbitrary descents. The general theorem and the asymptotic calculations rely on the ordinary proofs. No formal verification claimed.
