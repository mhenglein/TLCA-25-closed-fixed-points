# Review of finite prefixes and infinite inputs

17 December 2026 · [Proof](../notes/growing-prefix.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821165810) · codex/tlca-25-20261214 from bb90e70c3d47a8efb5c2de8f86ad89521ba07cce. Exact verified revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Adversarial review

* Independent review checked the two pending application forms, the strictly smaller operator in the tag proof, the first right edge at each free z and simultaneous substitution. Tags need not be normal. A cut at only the maximal depth in the endpoint would miss computations in copies that were erased.
* On the return from (4) take d positive, since A need not be long. A second check covered the two-coordinate lift, truncation of the self-application, the synchronized substitution of sᵈ n before restoring the outer fields, and the kernel condition. Respect for an equivalence means implication only. Neither pointwise equality of two programs nor the η rule was used.
* For (5), a reviewer checked that an old site can be erased, so one has to present the entire family of surviving sites. There is just one binder after supplying the state. I corrected the binder count. Following a site that coincides after an extension is justified by the unique earlier application node. The same review supplied the unbounded example with two copies.
* Testing all periods in the hope of detecting a difference failed. An independent construction first used a second list outside the first. A simpler outer variable head suffices. The check on this version also strengthened the forward result to all eventual repeats. At a back, K is compatible with the proposed terminal. One needs the wrong **last state**, including at depth zero. Exact head stops are used even when the successive tails of the initial input diverge.
* The proof-by-proof registration at the end deliberately accepts every fixed point. It shows that finitely many active indices per open level do not suffice for separation. The control with coincident periodic inputs instead has infinitely many fixed points. Neither control determines the count when a filter protects a designated class.

## Reproduction

Use the pinned toolchain with one Lean thread.

```sh
python3.12 experiments/growing-prefix/trace.py | diff - results/growing-prefix/check.json
cd formal
python3.12 ../experiments/growing-prefix/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/growing-prefix/trace.py) 1288c66da90e2d85476a6ab97803765b1d34adacc3c109dc7a392204822de715
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/growing-prefix/check.json) 948ad35e65b386faa52a1a387ea025583b676189d89f5ff3fb1dde759193ad54

Python 3.12.4 PASS. Up to eight individual β steps the code explores all redex positions, including under binders, for three tags I,K,I Ω. It compares pending operators with an independent search on the operator parts. There are 528 different operator reducts. In five further contexts it checks 24,386 edges. After replacement, 1,783 edges change the term and are checked for membership in the direct one-step reducts. The rest become equalities. The example tests also compare the two expansions at 15 indices, both outer openings, the erasure control and 961 positive-index gates at depths through 30. No tests of arbitrary conversion or of the full syntax enumerator are claimed.

Lean 4.33.1 stdin PASS. Can an arbitrary reduction of a clock do anything except advance the operator and argument independently or first expose the stated constructor? Prefix.view proves the alternatives, Prefix.openCall gives the three head steps, and Prefix.takeTail checks the projection. The first attempt needed the equality of renaming and substitution by renamed variables under the last binder. All three checks report propext and Quot.sound. Synchronized lifting, no descent, periodic agreement and the counts are ordinary proofs.
