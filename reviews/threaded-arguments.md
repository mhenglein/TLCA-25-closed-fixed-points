# Review of the nested binding test

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7841772428) · [Calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7842088546) · [Restart](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7842155703) · [Price](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7842315595) · [Uniformity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7842386860) · [Proof](../notes/threaded-arguments.md). Branch `codex/tlca25-captured-arguments-20261217`, main base b93cc680, after [the two-comb control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c13ef4905763516681c328245090762de8244149/notes/shifted-arguments.md).

## What would break this?

1. **A recipient can remain while its incoming binding moves.** The two [five-step paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) do just this. At row parameter 32 I get rank 31 at the central binding. It transfers the operator going to the recipient. The common projected recipient is at index 2981, the transferred binding at indices 1490 and 1583. Each of the two paths separately gives exactly the retained subsequence of transfer triples. The proof needs both the selected source and the recipient retained, and never infers which source from an image of the recipient alone.
2. **Erasing under a chosen descent.** A proposed objection used (λr.I) (F W) and descent into F W before the erasing contraction. The machine does not have that descent. This argument would fail for a relation exploring arbitrary subterms. A displayed or permanent frame cannot be erased by the adjacent peak deletion. Its operand itself may change. If its selected target remains, the reversed list proof follows the corresponding surviving visits. If the target were a deleted lookup, the statement with a selected target would not apply. In the restart test the target is an exterior activation.
3. **Inlining the wrong thing.** A reader tested the isolated terms Wⱼ I M and found x pops of rank one even in very large patterns. This is correct. Inlining loses the actual w edges. The proof uses the whole unshared D calculation for the ranks, and inlines only when reading components or restarting before those bindings are created. Each retained d has the h,w frames pending. At the actual w lookups f,x are pending. This addresses the separate concern about an x being matched to another administrative binder after losing its tag. The conclusion that it is ordinary already follows from its matched w owner, before testing for a low level.
4. **Inserting arbitrarily many uses during a single comparison.** A retained binder has the same ordered uses on projection. A dynamic copy obtained by later replay of a saved operand can have its own new allocations. The proof counts those actual pops one at a time. Unselected intermediate transfers can occur on the image side. It would be wrong to claim that a pattern of large branching forces a path of that arity in the original finite syntax. A deleted parent can leave many ordered children in its place.
5. **Opening the fresh letter too late or too early.** Knowing just that the applied prefix represents some closed fixed class does not exclude a head consultation in the marked calculation. The four component paths are needed with a bound on their rounds. At the end an unexpanded marked redex can only be inside a tag. At the beginning the freshly expanded term can certainly reach its tail by itself. The diamond is used on each entire component. Replacing one occurrence after inlining leaves a second alias in a lower frame untouched. No other term has to be changed to obtain the test by a β-reduction from the original starting program.
6. **Uniform density.** Taking larger b in a single comparison and paying c_b per iteration would permit a density constant tending to zero. In §5 the large comparison pays once. It is the surviving three-binder skeleton in the four-component record that rules out any administrative image in the repeated two-binder comparison. No uniform bound on c_b or decision procedure for a collision has been used.
7. **Double counting.** An initial frame having no pop or a pop strictly below the first comparison stays fixed by its paired permanent push or exterior pop. A slot just below the upper end of a later interval may instead account for an entire row. The column proof charges for this sharing. The lower bound counts distinct waits. It does not sum repeated sightings of an operand as new allocations.

## Checks from independent readings

The second reading challenged the starting slot in §6 with the history C waiting at e₀, C consumed, P pushed, P permanent at v. It is a legal history of an arbitrary slot. At this particular e₀, P is pending at the matched d and its aligned push must already be pending at e₀. This excludes that history. The revised proof gives the identification. It does not claim that C survives to v.

Another challenge concerned Wᵢ g reducing to λx.g x. This is exactly its intermediate result. Every g used here is built around I, so the next reductions give I. The proof specifies the allowed arguments and distinguishes checking a tag in projected syntax from checking the class of the entire guard. It now includes the induction for **whole suspended calls within** arbitrary saved operands and the redex inspection at the end of the bounded path.

For §7 a reader questioned the restart in the presence of aliases and permanent descents. Sections 2 and 7 give the boundary rule and specify the occurrence addresses retained after inlining and through guards. The final sum can use one orientation for every u at a given A, since either image gives transfers to the aligned v. The original **administrative** calculations between successive ordinary dispatches are disjoint in time. This is not a disjointness assertion about arbitrary nested transfer intervals.

## Checks

From the branch root, Python 3.12 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/threaded_check.py | diff -u results/captured-arguments/threaded.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch
python3.12 -B ../experiments/captured-arguments/threaded_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [machine experiment](../experiments/captured-arguments/threaded_check.py) uses three readings of one path. The first reverses through the lookup stack. The second follows literal lexical addresses and recursively enters each argument edge. The third substitutes directly, stamping every node of the operand at each pop. The experiment takes all terms of sizes 1 through 8 over one free name, with six additional terms for aliases, erasure and divergence. It inspects finite first-segment prefixes up to 96 visits. For each single initial contraction it takes up to 24 visits on the short side and checks the actual source addresses with the independent labelled reducer in [directed checks](../experiments/captured-arguments/directed_check.py). There are 2,417 inputs, 6,111 head checks counting both sides, 1,483 contractions, and 2,097 matched endpoints. We see 140 retained and 235 deleted triples counted with multiplicity. These tests do not verify infinite paths or the descent rule.

The larger examples use the [unshared machine](../experiments/captured-arguments/shifted_check.py) with F=λz f.f z, which has infinitely many fixed classes. The test checks every w owner, both pending frames, the unique lookup, the two edges to the same B⁺, the ranks, every threshold restriction of the bracket pattern and the simultaneous nesting. At b=2 and level 5 there are 192,895 visits, 1,365 x pops in the block, and 63 outstanding selected references at the first x lookup. At b=3 and level 4 there are 1,555 x pops and 121 outstanding references. The actual extra height stays two. There are also 18 direct unfolding checks, including divergent inputs and labels, and a separate reduction of inlined updates through size 15,286. See [the data](../results/captured-arguments/threaded.json). There is no example here of a deep return at finite fixed count.

The [Lean experiment](../experiments/captured-arguments/threaded_lean.py) asks whether the two remaining rounds of §3 actually suffice at arbitrary branching and depth, after clearing the two K steps. `Threaded.first` checks the parallel contraction through the iterated operators, `second` the unary actions, and `two` the combined bound for the concrete term. Five axiom reports use at most propext and Quot.sound. The calculation of guards, correspondence to the machine, transfer rules, marked expansion, numerical bound and fixed-count implication are informal.

SHA-256

```text
24adab9cf66908eff7efe49e4addb94de2d4a63a6f4815360832c21ad0e3a336  threaded_check.py
4dc77a008c27d3b5735b964c3f6091ea2229aedc849c451bb1c635eb2f17bfd8  threaded_lean.py
2b7f34bce4805e6273fb9c4905db9d63ee09a71864df52865a6905383d66386b  threaded.json
```
