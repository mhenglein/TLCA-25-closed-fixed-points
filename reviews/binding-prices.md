# Review of the binary trees at bounded price

18 December 2026 · [Proof](../notes/binding-prices.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7846417370) · on `codex/tlca-25-20261214` from `c39f20430e5556db298449ae8051c053af576879`

**Status.** A necessary condition for finite count on the indicated list, and an infinitude result when bounded families have bounded departures. The latter test cannot be applied to the unrestricted negative trials on current evidence. In particular it would be circular to assume that the small-price routes never use an approved comparison with large gains.

## Proof review

* The initial idea was to drop the entrywise prices and pay on the binding of r alone. An argument using the costs of the other wrapper heads no longer applies. A single growing row of siblings would still allow a rule to spend just one unit on any path. The construction uses many **consecutive** binary choices, with a whole tree stored as one operand.
* An independent reviewer of collision checked arbitrary reductions of the half R using weak head factorization and the smaller join before any extension. The reviewer supplied the persistence consequence. A nonnormal tag can change before any supply. Hence only a reduct is retained.
* A separate reader of the route argument required one choice of transport for all the continuations at a slot. Changing that path separately for each leaf could change their prefix lengths. The term S at each leaf has inherited a cost on its root, which stays exterior on every opening. For the E-only test one must already have a single route in E(S). That assumption is used only under a merger.
* A final reader of the written proof confirmed the quantitative price statement for the prefix in §3, including the bookkeeping of positive changes before decoder costs. Finite prices persist on moving to zero weights at a raw print because the corresponding strictly positive weights give an upper bound.
* The earlier transport and generator arguments are used only for the specified normal-generator list, with the same rigid tag, additive prices and labelled route comparison. The persistence and closed injection include divergent parameters. Neither the branch estimate nor the persistence argument assumes that two equal payloads are the same occurrence.

## Reproduction

With Python 3.12.4 from the repository root, then the pinned Lean 4.33.1 toolchain on PATH and one thread

```sh
python3.12 -B experiments/binding-prices/forks.py
cd formal
python3.12 -B ../experiments/binding-prices/forks.py --stdin | lake env lean --stdin
```

The [program](../experiments/binding-prices/forks.py) uses the actual C, D, R and normal generators on the short default-only controller t I A A I at free parameters. It performs the two S steps, four back steps, two numeral reductions and three steps in the raw program. The initial test located the second I step one application too high. The corrected trace uses left depths 3,3,2. It verifies (2) and every leaf through height four, with unit weights and h = I, then cyclic positive weights and h = Ω. It checks the reductions with both de Bruijn and fresh-name substitution using [the labelled step](../experiments/gate-intervals/trace.py). Each triple shows the number of leaves, minimum and maximum interior price on the next S opening. Another loop exhausts all binary rules naming one of the two children at each split through height four.

```
{"beta": 165, "policies": 32906, "unit": [[1, 1, 1], [2, 1, 1], [4, 1, 1], [8, 1, 1], [16, 1, 1]], "varying": [[1, 3, 3], [2, 3, 3], [4, 3, 3], [8, 3, 3], [16, 3, 3]]}
```

SHA-256 of the script is `957525d97ea85037efa74297540da8ea26e6db7c8c70a654765ec6cb883d2450`.

Lean stdin PASS. Does a full tree force unbounded departures assuming only that after a split at least one of two distinct next choices adds a unit? BranchPrice.force proves the individual height bound, and BranchPrice.unbounded its consequence for a family. Both print only propext and Quot.sound. The family of λ-terms, transport, persistence, binomial estimate and count implications have ordinary proofs. The finite checks do not implement the self-referential trial schedule.

**Next test.** A control on only those routes that end in P can avoid the unconditional obstruction. Such a control would have to distinguish the actual terminal continuation from an arbitrarily long family of cheap initial readings.
