# Review of the cyclic return and all positive powers

17 December 2026 · [Proof](../notes/limit-register.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811176031) · codex/tlca-25-20261214 from 2814db686a2ed6cbe7afd20aafdc1a5a0cd69277. The release and clean reproduction are on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Proof checks

The old diagonal by increasing a numeral lacked a β-return. Changing an entire register by words in a fixed finite tower fails the [exact rank test](../notes/free-substitutions.md#7-exactly-where-these-powers-stop). A mandatory open call inspecting a numeral also cannot be justified by collecting separate proofs at its closed inputs. The cycle of §2 uses one syntactic driver. Its required update equality follows from the **unconditional** link, independently of any proof of fixedness. The necessity proof using J injectivity explains why the same step in an ordinary trial would be circular.

* Independent review of the cycle strengthened the price bound to equality at every rank. A separate check confirmed the half D, the root bound, the simultaneous comparison against the protected key, and the actual supply of linear cost by the link. Zero cost to a key on the uncharged arm means that the target may reduce to the starting spelling. In particular Wᵢ →* rᵢ gives a lower bound at rᵢ via d(rᵢ,Wᵢ) = 0.
* At §4 a raw minimizer v pays at least k+1 before x is available. Use the **same** Zᵢ and the same front for both inequalities. A departure at j forces the larger bound s+L(j+1) on the first cost alone. Independent review supplied the sharper second alternative using rL when there was no departure. No bound on z is assumed. The rank in the original version is bounded by one fixed ωᵐ throughout this argument. All ordinals are allowed on the same witness only in the modified program.
* The horizon in §5 can depend on the comparison. Its endpoint needs the low root cost, and the earlier potential departures must all be ruled out. The final independent check also covered §6. Each simultaneous join there can depend on the finite set of powers. The proof permits arbitrary free work between paid steps, by padding the separate finite paths before taking their common developments.
* The restriction forcing infinitely many classes and the unrestricted bound of two concern different approval rules. The new link defeats every well-founded rank allowance at its own sites but still has one linear rate and no saving at the protected key. It cannot explain away the need for arbitrarily large rates. Whether a different activation can save against that key remains unknown. [Q001](../research/problem.md) stays open.

## Controls

Run with the pinned toolchain from the repository.

```sh
set -e -o pipefail
python3.12 experiments/limit-register/trace.py | diff - results/limit-register/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/limit-register/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script](../experiments/limit-register/trace.py) 3b66f9950d328c4b549c7d83fb6908de965999f54a1200c963805d47662d52f4
* [Evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/limit-register/check.json) 772ff20f96b30ec960b164ffcf7c84243e1ac39a6053062d68e6910bec4139f0

Python 3.12.4 PASS. The normal generator tuple is adapted from [Fresh guards](../experiments/fresh-guards/trace.py). The closed control uses X(B) for all fronts, Ω for backs and stubs in J. It checks 22 cyclic turns, 30 cases of a changing stride, and seven powers reaching a common endpoint. An initial address error in the first field of a pair stopped the test. The corrected path descends to the left application and its right operand. The arithmetic checks compare the minimum over all first departures or the final restriction to (4) in 100,914 cases. They show the distinction between the two numerical alternatives and make no assertion of realizability of every cost by a λ-term. The control does not implement the full enumeration or infer inequivalence from bounded computation.

Lean 4.33.1 stdin PASS. Does the strict growth of the raw prices exclude a discount at an arbitrary well-founded rank? Does the old-child alternative yield (4) for all powers? LimitRegister.cyclic uses propext and Quot.sound. LimitRegister.powers also uses Classical.choice. The first draft used an unavailable monotonicity lemma and omitted a needed arithmetic rewrite inside a function argument. The corrected proof derives monotonicity by induction and rewrites the index explicitly. The results check the well-founded and numerical implications under the projection premises. The λ-calculus arguments remain ordinary proofs. No full formal build.
