# Review of returning supplies

17 December 2026 · [Question and proof](../notes/returning-supplies.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7807708243) · codex/tlca-25-20261214 from 3b250f81503b60418ef987276173122f68ced204. Exact checkpoint and clean reproduction are recorded on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).

## Proof audit

The target was a uniform depth bound. The unconditional contribution here is the obstruction using the width at a particular result. We do not have a bound on that width or on the unrestricted count.

* Two independent checks considered the binder gate, two supply marks, variable environments and pairing. The label mismatch is on a **body of an ordinary binder** at a high level. Survival of the ordinary contraction itself uses the last identity of its own gate. The record at a matched pop uses β on components at one fixed class. No claim that the original closed input or open stack can be reconstructed from a β-class is used.
* In the [five-step control](../notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) an incoming supplier need not align. Another proposed control missed the mark transmitted by a root contraction. The [correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7808148904) and [exact stack test](../notes/returning-supplies.md#5-exactly-which-supplies-occur) replace the erroneous strictness claim. The intersection of the two supply kinds is allowed.
* A separate read of the whole proof checked the doubling, strict count for comparable starts, descents and both calculations on the row. For a path crossing an infinite segment we count only the vertices reaching the same b. No finite count of *all* earlier events is assumed. The saved environment at a permanent push excludes bindings allocated later in its segment. The argument for two matched cones uses the stack test directly as suggested on review.
* [Continuing query](../notes/continuing-query.md) already controls the level in the forward direction. The additional bound in the opposite direction requires many sources with the same future at a specified target. Merely exhibiting many visits or even many incoming suppliers is insufficient to refute that bound. Pivot from incoming alignment unless there is a way to constrain these copies or to turn the test into a general separation argument.

## Controls

From the checkout with the pinned Lean available, run

```sh
set -e -o pipefail
python3.12 experiments/returning-supplies/trace.py | diff - results/returning-supplies/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/returning-supplies/trace.py --stdin | lake env lean --stdin
```

[Source](../experiments/returning-supplies/trace.py) SHA-256 b3eb931c6502b1dbe1018c5d1e5b1e7a6d28f593f087f7a3c2633a3b79527e0f. [Output](../results/returning-supplies/check.json) SHA-256 8da022843e3eecfad2727ef2cf94ee2ebfde48ca939a9574782a260f16bd08b3.

Python 3.12.4, seed 170425. Compared explicit substitution with independent closure evaluation recording only the pending frames at lookups and pops. The random test uses depth five, at most fourteen pops and descent into the first argument at rigid displays. PASS on 500 trials with 3,633 pops, 28 descents at a known permanent frame over Ω, the corrected rising chain of length 40, and the original and both shortened rows for each k from 4 through 30. All comparisons include binder name, height and the two incoming sets. The row tests also apply five single contractions on each side and compare the exact endpoints after renaming the tracked identity. These are bounded controls. No failure to terminate within a test budget is counted as a proof.

Lean 4.33.1 stdin PASS on the abstract doubling question. With an injection at each cut on the eligible vertices into the preceding band preserving eligibility, do k cuts yield a list without repeats of length 2ᵏ? For one direction take eligibility to include cone type, the chosen side of e, and fixing b when applicable. The proof uses `List.nodup_append` and `List.pairwise_map`. The printed dependencies of `copies` are propext and Quot.sound. This checks the disjoint counting step only. The λ-calculus, machine, order and antichain proofs are ordinary. No formal library changes, full builds or publication work.
