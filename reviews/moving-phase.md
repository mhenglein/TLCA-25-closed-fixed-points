# Review of the two directions of a cycle

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7800862182) · [Proof](../notes/moving-phase.md) · [Costs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7801517519) · base `0148e6bd4b16bd29818ce1d290f7182a297899fd`

## Adversarial checks

* The two cycles being compared are written prescriptions. Two different prescriptions can both give p. A different-colour comparison gives a **left** action since the matched shapes add equal numbers of each colour. The opposite print could cost arbitrarily much to decode, but in §2 a surviving position excludes all releases before any uniform bound is invoked. No pre-existing separation of survivors is used to prove their distinction.
* Independent review supplied the exactly doubled pair example. The earlier joint estimate remains valid. A reduction to a shared output cannot by itself justify the stronger estimate sought here.
* A separate check of §3 confirmed the direction of the costs at both switches. Restoring the right packet must leave the innermost D_q intact until the end of the block. The forward path D_q to q is required. Charging an unbounded code restoration at the beginning of each block, or treating each fixed proof as a one-step block of low cost, would invalidate the argument.
* A review of §§4–5 identified the application stop after supplying a. It compares recursive calls by a smaller join. A mixed stop is impossible. A further reading found no remaining gap and gave the sharper exact upper bound using three simultaneous rounds. The compulsory lower bound for the last three supplies concerns the final block only. Taking those supplies as serial at every block would overcount. The register must use the explicit g-operand spine. For example λu.I (I (Ω t (u u))) applied to itself spends three head steps but can open in one parallel round.
* An independent reading of the combined proof confirmed the wrap calculation and the power exclusion. It also gave the bound 1/m using the upper estimate alone. The sum of two directed minima need not be achieved at a simultaneous join. No such inference is needed for (5).

### Earlier work and limitations

[Fixed endpoint](../notes/fixed-endpoint.md) paid for every vertex on a nonrepeating history. This fails on a cycle. [Binary spellings](../notes/binary-spellings.md) gave forward rates on unlisted cycles and [Growing inputs](../notes/growing-inputs.md) supplied the serial register at a different operator. Here the named cycles, protection under a forward cutoff, and the two exact directed costs concern a single list with a finite prescribed permutation. The two schedules are different operators. The second one has infinitely many fixed classes. The first has one, even if marked cycles merge. Its square still lacks separation and exhaustion. Neither a bound on ρ⁻ alone nor a union of two separate rate tests was used as a release rule.

## Reproduction

From the checkout with Python 3.12 use

```sh
python3.12 experiments/moving-phase/trace.py | diff - results/moving-phase/check.json
```

The [script](../experiments/moving-phase/trace.py) and [expected counts](../results/moving-phase/check.json) cover the following controls.

* All permutations on one to five positions and all initial subsets to merge, 4,282 pairs. Saturate by the permutation, check quotient injectivity and compare 24,308 survivor returns with literal iteration. This is a finite quotient control conditional on which positions merge.
* 21 joins from the serial pair counterexample and 576 register comparisons, using de Bruijn reduction with a second named substitution check. In the samples the only nontrivial single-register step at each time is forced. The finite intersection calculation uses this chain, without a general procedure deciding equality.
* 36 first-binder traces of (4), including divergent labels, with 276 head contractions and subsequent removal of the initial guards. The program uses the literal A123 generators with inert sample endpoint code in them, since no endpoint needs evaluation here. A separate 36 traces contract selectively in parallel for one, two or four blocks. They reach the specified term at nh+3. These check the positive schedules, not minimality over all proofs.
* The script calls previously checked syntactic routines as local imports. It does not compile the self-referential list or decide separation by search.

With the pinned Lean environment active, from `formal/` use

```sh
python3.12 ../experiments/moving-phase/trace.py --stdin | lake env lean --stdin
```

**PASS.** Moving.early and Moving.wrap use propext and Quot.sound. Moving.reverse uses propext. These are arithmetic for a strict prefix, the scaled phase budget, and induction on endpoint size given a split into an adequate cost or a smaller join at a shifted index. An initial rewrite using predecessor notation was changed to the equivalent equality for truncated subtraction. The actual β split, list construction, rates and full argument remain ordinary proofs. No full formal build.
