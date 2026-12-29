# Can a single equation perform both tests on its intermediate states?

28 December 2026 · [P28](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8160648524) · [Last bounds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161036951) · [Paired histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161266618) · [Stamp repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161420716) · [One positive answer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161729080)

On draft #196 after `068ddb6d82913656445ea50b458cead633964cdd`, from main `2d6fe3160a8816a06a16f183d0a870122a509a89`. Ordinary finite untyped syntax and β throughout. No use of η equality. The base question is [Q001](../../research/questions/Q001.md).

## Route to a decision

[Paired spectrum](../resolution/paired-spectrum.md) can retain any positive finite number of periodic answers when a program passes two tests. Either test alone has infinitely many extra answers. To turn this into a result on Q001 one needs a **single** closed H enforcing simultaneous periodicity on all its fixed points, carrying the retained answers and distinguishing every solution by them. [Guarded representations](../resolution/guarded-representations.md) rule out separating two such answers by a shared observer on complete orbits of a finite H. The [agreement construction](letters.md) still allows considerable freedom on other inputs.

Ask whether H could implement both tests step by step, even allowing **every fixed point to give one common pair**. If H takes one step of the respective action after each of two evaluations of a program, start from the constant programs on I and Ω. Conversely, try a uniformly computable program storing arbitrary information in both infinite images. No realization of a finite counterexample follows from a step law unless separation and coverage hold for *all* closed fixed points.

1. Try to lift two finite iterates to a single open reading in the test variable. Try zero, unequal lengths, an extra occurrence of a guard, one operator, and cancellation available only at the tested **closed** arguments.
2. On two states at the same late time test whether the lengths can depend on the input. Allow encoders, observations, targets and times to vary. If a positive finite horizon already suffices then a nilpotent shift with a long initial segment should fail.
3. For a single late return try to force an entire observer to be constant. Try a residual occurrence of λu.f u in the target, an input that never reaches a binder and reduction below a binder. Do not assume that a normal form exists.
4. For infinite backward paths on the actual paired operators search for a single program retaining an arbitrary payload. Test both heads in a duplicated program, an unconsumed local variable, earlier printed endpoints, and a mismatch inside the payload. Separate an actual period from access to predecessors of all orders, even when they are compatible.

[Finite rows and visible readings](actions.md) · [Infinite paths](offsets.md) · [Review](../../reviews/interior28/actions.md) · [Replay](actions-replay.md)

The first three tests give necessary conditions. The last gives a construction in the opposite direction. It motivates a [direct open-list check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161951867) to remove reliance on a synchronization of positions. Keep the two proof interfaces distinct. No change to the approved question or to the count on main.
