# Audit of the fixed-slot and growing-stack tests

17 December 2026 · [Proof](../notes/slot-arguments.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7813374750) · research branch `codex/tlca25-captured-arguments-20261217` from main b93cc680, extending [3c4f5f0c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/3c4f5f0c8b8badd7bf34e10f7b36d8b5b971754a).

## What changed

The [earlier theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/long-arguments.md#4-what-happens-when-all-rates-are-present) permits an arbitrary set of operands saturated under ∼ but drops the slot for unrestricted rates. Here the position is retained. The proof separates a cut with no low terminal visits from a computation with prescribed long pushes at every higher slot. The second test compares many pending operands together near a running maximum.

## Objections and limits

* **A deep push and its pop.** A push at k starts at height k while its pop starts at k+1. The bounded case uses the pairing bound for the level of that pop as well. The opposite mistake would be considering height k alone when lower heights can acquire new peaks by expansion.
* **Will a hidden region still be visited?** An individual operand can disappear. Use entire terminal regions between exterior endpoints. Each erased visit has a surviving successor inside that same terminal after at most three deletions. A deleted peak can lower a maximum by one. It cannot change the minimum of a nonempty gap. Empty gaps also match in both directions. This is why the comparison does not count visits to an arbitrary erased subterm.
* **What survives opening?** Choose one expression B per actual operand and interval. It can have many occurrences of its parameter. Take n, the auxiliary deeper cut, divisible by all the relevant periods. All residual iterations are part of B. The assignment to rigid names is made only after collecting it. No uniform bounded expression size or single extractor on an infinite family is asserted.
* **Using the gate.** P is supposed to be ignored. It can vanish after invocation. It need only be preserved as the component of a matched push. To rule out a match to another artificial P interval, start at the protected d setup and follow its outgoing deliveries to the w binding, then its actual lookup. This protects the precise P frame, which is pending at that lookup. Its counterpart must be ordinary. This argument does not follow from the earlier K mismatch alone. The K mismatch instead rules out high ordinary work in the interval. A dummy binder could have the class of K or of a half after inlining. The explicit tag exclusions use the first operand in those cases.
* **Intervals, not only complete views.** A bound on the highest level gives no constant duration ratio on its own. For the weighted bound count the chosen supplier **pops**, not their possibly overlapping past histories. For any two different original visits the added computations take place in sequence and finish before each ordinary visit. In one fixed direction their chosen images under the same partial bijection are disjoint. At most two directions contribute. This gives (1) even on a finite prefix of an infinite segment. No general moment estimate on fragments with arbitrary left and right boundaries was assumed.
* **One cut.** Threshold c₀ covers displays, pending pushes there, permanent pushes, and infinitely many visits in any divergent segment. The auxiliary n used to reproduce a given finite history can be much larger. This difference matters for the assertion about a context-independent comparison at one cut.
* **Height distortion.** Merely having o(log L) error in height would suffice at finite nonzero rates but leaves a gap for unbounded heights at extremely large length. Inequality (4) instead forces the maximum to be exterior once N−p is large. At a near-maximum the lag after the first conversion can depend linearly on N. The slope r is chosen *before* N and greater than twice the per-level conversion budget. For an exterior visit the further inequality on l+c₀ is needed to carry all pending frames, including any from earlier segments through their saved environments.
* **What cancellation proves.** The swap example separates two terms even with every finite rate realized at each of the test slots. It uses disagreement at that position in the ∼ quotient. Taking fields which are themselves candidate periodic pairs would leave precisely that issue unresolved. The proof uses no observational equality in place of β.

An independent reader questioned the bounded endpoints, gate matches, orientation and whole-region conditions. A second pass at 532ac7a0 also asked whether the estimate on the terminal work gives a lower length bound and whether there is one fixed cut for all histories. The revision spells out both inequalities. An upper bound on the new work alone would fail. The separate upper bound on the removed work follows directly from (1). One fixed N suffices for the exterior-list statement by transfer from arbitrarily large n, not for literal reproduction of all histories. The protected w lookup settles the case P =β I by its pending-frame positions. No attempt is made to exclude a dummy by an unprotected body's eventual tag after substitution. This audit is not an independent formalization of the argument.

## Focused experiments

From the repository root run

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/slot_check.py | diff -u results/captured-arguments/slots.json -
cd formal
python3.12 ../experiments/captured-arguments/slot_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Python](../experiments/captured-arguments/slot_check.py) uses the previous [allocation machine](../experiments/captured-arguments/trace.py). Python 3.12.5, deterministic, 500,000 visits per run. On the identity operator test every binary tree shape of 2 through 5 leaves, four combinations of pending and extra dummy arguments, six levels, and two normal labels. At 528 chosen P pushes the code checks main slot, payload, non-use, height and cost directly on the trace. The 88 pairs agree on control, without assuming the programs are β-equal. No collision is asserted in this test.

The [result](../results/captured-arguments/slots.json) also covers 29 complete rounds of V(I,K,Ω) and V(K,I,Ω) starting at the ground terms. The two traces over 268,468 visits agree on dispatch kinds, heights, dynamic owner indices and pairing. The two fields have the specified different literal inlined values. An attempt at a full fourth rectangle exceeded the one-run limit. The recorded test includes 15 of the 16 rounds of that rectangle. This is a bounded prefix. Five additional tests start with inlined stage data, without the old aliases, at j = 6,9,16,32,50. The measured maximum absolute height at j = 50 was 55. Those tests check the height contribution without claiming to have run the earlier stages.

[Lean](../experiments/captured-arguments/slot_lean.py) tests three questions. Can one of the four height words change the minimum, distort length by more than four, or move a height by more than one? Does the block cost recurrence imply the stated weighted estimate? Do the cumulative height inequalities exclude terminal and high pending positions at a near-maximum? Lean 4.33.1 stdin PASS on `minimum`, `heights`, `lengths`, `charge`, `late`, `spent`, `below`, `notTerminal`, `stackBelow`. The first two use propext, Classical.choice and Quot.sound, the remainder propext and Quot.sound. These are conditional deductions in finite words and natural numbers. They assume the local words, block estimates and height margin. The general matching, level estimates, actual λ-programs and infinitude implications are ordinary proofs.

SHA-256 sums of the focused checks follow.

```text
9f8f2ab689a07aa4223c1af5779bbc332316aa37655a64da4f5e49436526eb0c  slot_check.py
c363bc7f05f8ae1c2fc9b7ac24dd15c068ae027fcc68918fa7371ca2dd78e06d  slots.json
18957deccd89390e38d3dd32bd309e899f76aa6e131b5a8c8b607d714a6e4324  slot_lean.py
```

No new formal library files, full library build or publication work. The additional check commands are separate from the existing registered experiments. The exact release, clean reproduction and known repository warning are on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
