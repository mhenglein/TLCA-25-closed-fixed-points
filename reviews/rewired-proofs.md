# Review of the arity test at Ω

18 December 2026 · [Proof](../notes/rewired-proofs.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838703425) · [Inside the arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839108323) · base `805823d4610a2ec38162290bcb03be87fc3f4e9a`

## Mathematical review

* The attempt to connect all changes in the decoder arity at a closed fixed operator fails. In particular it fails even at the elementary proof of D D = Ω(D D). Invariant values are on the **whole** fixed promise. They depend neither on the proof nor on the chosen representative. This gives an obstruction at an operator of infinite count.
* An independent reader checked the order of the shape tests. The obligation on J comes before that on L, since the latter needs the reinstalled Q. The deterministic search must factor a witnessed reduction to Ω W. Merely looking for literal Ω in weak head reduction fails for D′ D′ with D′ = λx.x(I x). Reducing inside each half gives Ω, while the head computation keeps revisiting D′ with further identities in the operand.
* A second reader checked the depth transfer. The preliminary supplies leave the final operand edge intact. The contracted binder sizes through two openings strictly increase, including at k = 0. The independent width bound comes from spending the shift on the old operand edge. We use ordinary individual contraction length in the additional arity bound.
* On rereading the outside examples we allowed arbitrary reduction inside the operator after the first contraction of P P. Its exposed binder persists even if further calls open under it. The earlier two literal operator spellings describe the head prefix only.
* A third reader checked the kernel, schedule and basin arguments. In particular even an unscheduled input whose F-orbit reaches a scheduled class has no access from X₀ to this scheduled basin. The first projection and the absence of predecessors of X₀ are both used. The reader identified the stronger staggered meeting test and failure of uniform recovery of the penultimate state. The first reader checked the stronger conclusion and the mask union and finite interpolation arguments. At a surviving zero covering a suffix, the only siblings along its path are literal Ω copies. This gives the stated forward reduction.
* We checked the uses of confluence at ready terms, of the old operand lemma at an immediate argument, of the exact kernel in A149 and of the display test under the finite cut. In particular the seven-binder seed cannot occupy any required redex even if k+1 = 7. The right half is an operand at the terminal. The interpolation argument uses a common period before taking a maximum over the settling times. Neither the A149 classifier nor this finite maximum gives a λ-test for a prescribed right half.

## Replay

Python 3.12.4 and Lean 4.33.1. [Script](../experiments/rewired-proofs/trace.py) · [Output](../results/rewired-proofs/trace.json). From the repository root with the pinned toolchain on PATH

```sh
set -e -o pipefail
python3.12 -B experiments/rewired-proofs/trace.py | diff -u results/rewired-proofs/trace.json -
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/rewired-proofs/trace.py --stdin | lake env lean --stdin
```

In `FrontierResearch.RewiredProofs`, the stdin proofs `kernel` and `settled` concern the actual syntax of B_G and C for arbitrary open G and states, with a common G. They invert every reduct by weak head factorization, then induct on the joined syntax. Both report just propext and Quot.sound. In `FrontierResearch.Scheduled`, `meeting` and `deadline` prove the necessary staggered meeting condition and the exact time test on an abstract domain under the six hypotheses of `Model`. Both report no axioms. Those hypotheses use the projection and freshness properties, the prescribed links, and the fact that the first term of any nontrivial collision lies at or after a link in its own scheduled orbit. This last disjunction follows by taking the first nontrivial link in a finite chain. The construction of a realizing J and the connection to the actual β-quotient in this part are ordinary proofs. The general arity algorithm and the interpolation results are also ordinary proofs.

The finite experiment checks 8,594 contractions by fresh names and indices. It exercises every entry choice from I, K and Ω for k = 0,…,5 and four updates, including dependence on the right binder under a further binder. It checks the last operand and the number of pending binders at each step. It also tests two free-head replacements over all nonempty disjoint masks of Ω, the first 81 head steps of D′ D′, three outside unfoldings and 35 stages of finite shift registers inside arity one. The registers test concrete finite delays independently of the enumerator. The masking check samples the argument lists of the free heads. These finite controls alone prove no inequivalence and no unbounded statement.

SHA-256

```
f664c30821a12342e579351372db2be8c554acdac6ca8ef6ad41c5428d72893a  experiments/rewired-proofs/trace.py
e18b8de2d623a173b586d16a3869d827c58b0ac797ea2c5817751b712ebca701  results/rewired-proofs/trace.json
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```
