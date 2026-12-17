# Review of the cost of two opposite comparisons

17 December 2026 · [Argument](../notes/crossing-costs.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808438081) · codex/tlca-25-20261214 from 8743c016b6c7dbbb9f01adf308d9d18506f9424b. The exact release and clean reproduction are recorded on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Proof audit

Three independent checks covered different parts of the argument.

* The two-way lower bound survived the check of all application stops. Count **all** raw root front tokens, including those moved deeper. The fifteen-operand stop is essential to infer the comparison with T. Use full waves **before** projecting an outer thread. At an unfinished stop there need not even be a separate parameter operand.
* The check on fixed classes identified the sparse case as an instance of [Simultaneous keys §2](../notes/simultaneous-keys.md#2-a-criterion-for-unrestricted-infinitude) after adapting the projections. The dense case uses reduction to a pair to justify the conversion of λz.M z to M. There is no use of η. Code generation can refer to its own index without running the resulting λ-term. Certifying a positive link requires no decision of an infinite search.
* The check of the paths confirmed the shift of the chosen old J wrapper in the two comparisons on U, including j = 1. The explicit paths replacing the original residual square were checked again. The comparison to C in a **new child** uses the longer field M⁺. Unlabelled joins alone would not determine the two transported choices.

[The first design](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808630753) failed to keep the incoming T arm bounded. [The repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808723108) uses the same T behind two delays with different last arguments and two different cheap back prints. The new programs lack the restrictions of the negative tests. What fails is an additive estimate from the common square and the two comparisons even with a singleton default row. [TLCA 25](../research/problem.md) remains open.

## Controls

Run from the checkout with the pinned toolchain available.

```sh
set -e -o pipefail
python3.12 experiments/crossing-costs/trace.py | diff - results/crossing-costs/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/crossing-costs/trace.py --stdin | lake env lean --stdin
```

[Source](../experiments/crossing-costs/trace.py) SHA-256 ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70. [Output](../results/crossing-costs/check.json) SHA-256 5f6d1f342177863ed16b78b1d044da320a4990e40029d016bc2a942db829c5f1.

Python 3.12.4 PASS on both versions at (j,D) = (1,1), (2,3), (3,2), (4,5), (5,7), (6,11), deterministic. Installed fourteen closed normal entries and checked head stops, both switches, and literal paths from P to x and from x to F[U] and U. The first implementation tried to append a root back at the original tail position after a child had been added. That assertion failed. The repair descends to the actual last tail. The script uses named binders, rejects capture and compares literal syntax by interned nodes. It uses stubs on the unused late codes. It replays sequential paths. The claims about all reductions, parallel scheduling, transport, later enumeration and both full counts are ordinary proofs.

Lean 4.33.1 stdin PASS. Can a common exact target lose the budget on a thread in third position from the end? `CrossingCosts.matchThread` proves projection for two budgets assuming the two thread positions at weak head stops of the target arity. It uses `Directed.Budget.factor`, preservation of spine length in restricted rounds, and three applications of `innerApp` on each side. `CrossingCosts.excess` checks the extra front given root shape and Ω counts. Both report propext and Quot.sound. The application to the installed generators has not been formalized. No formal library changes or full builds.
