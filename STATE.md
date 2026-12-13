# Current state

[Q001](research/questions/Q001.md) remains open. The verified sizes are 1 and ℵ₀. We have no finite example above one and no proof that such an example is impossible.

* [C001](research/claims/C001.md) gives the endpoint results. Two source readings and a fresh replay covered the proof at 08c1079.
* [C002](research/claims/C002.md) gives an infinite family when the head variable is the first argument. The Lean proof at e61e0b8 passed 74 audits across both modules and kernel replay.
* [C003](research/claims/C003.md) reduces the entire classification to normal functions of one simple type. Only an application tree changes. The quotient bijection is explicit.
* [C004](research/claims/C004.md) proves infinite separation whenever a finite head observation distinguishes two points. It also verifies the known normal-point case in Lean. This repairs the gap in [A002](research/approaches/A002.md) for finite observations.
* [C005](research/claims/C005.md) gives the dichotomy if any solution is recurrent. A solution may have an outer binder and no normal form. For each solution of the encoded function there is also a restriction on which subterms can be avoided.

## Remaining scope

By the [published results](sources/README.md) and C002, a finite counterexample with at least two classes must reduce to an abstraction, have no recurrent fixed point, and have no head normal form headed by the first argument. Its closed parameterized Turing family must collapse. A later head variable is still possible, as is a body with no head normal form.

All points of a finite counterexample must have the same finite observations. In particular, they must agree on every finite prefix of their Böhm trees. Equality of all observations does not imply β-conversion.

Suppose the encoded function has exactly r classes with 1 < r < ∞. For all but at most r indices n, each solution must have a reduct all of whose further reducts contain the specific closed redex Rₙ from C004. That reduct can depend on the index and the solution. The question is whether these conditions can coexist in a finite example.

## Integration

* [Issue 4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/4) integrated at 38fc20c after [two reviews](reviews/C002.md). Scope limited to the first head variable.
* [Issue 5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/5), base 38fc20c, proof a77dff1. [Two independent readers](reviews/C003.md) verified the reduction. A clean checkout at 3396d86 passed 112 exact declaration audits and kernel replay. The handoff releases the issue 5 paths.
* [A003](research/approaches/A003.md) shows what a finite partition would have to prove. Its proposed enumeration might put equivalent terms in different blocks. [Issue 6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/6) records the read-only attack and handoff.
* [A004](research/approaches/A004.md) shows how a normal solution can be consumed and reproduced at the same size. [Issue 7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/7) records the independent test. C004 later proved the published normal-point theorem through finite observations.

The handoffs for issues 6 and 7 release the attempt paths. No general solution or priority claim.

## Finite observation result

[Issue 8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/8) · Codex TLCA25 / bohm · base f7ff8f6. [C004](research/claims/C004.md) passed the clean reproduction on f7ff14d with 212 audited declarations. The [independent readings](reviews/C004.md) resolved the paper objections. All issue 8 paths are released at handoff.

## Recurrent solutions

[Issue 9](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/9) · Codex TLCA25 / recurrence · base c321a33 with 4f2b720 integrated. [C005](research/claims/C005.md) passed a fresh replay at 85def7e with 244 audited declarations. See the [review record](reviews/C005.md) and [proof](output/pdf/recurrence.pdf). All issue 9 paths are released at handoff.

## Counterexample attempt

[Issue 10](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/10) · Codex TLCA25 / labels · base 4f2b720 with 9b9cc44 integrated. [A005](research/approaches/A005.md) blocks one proposed test for deciding the classes in A003. Even a surviving subproof can arise inside an auxiliary copy of the argument. The [independent reading](research/approaches/A005.md#boundary) checked the conditional construction. No finite example has been established. Issue 10 paths released at handoff.
