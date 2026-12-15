# Checking the time and classifier arguments

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751436853) · [Proof](../notes/variable-returns.md) · Local base `5afa8dc2f22e75a8b024c0ad8f2b13e4155b211e`

**Status.** Ordinary proof, restricted to the weak transfer and the stated periodicity hypotheses. It allows every n that has (1), and supplies no example of a new count. In particular, a classifier over a promised fixed set alone need give no information on proper cycles.

**Independent readings.** One reading checked the consequence for finite fibers and clarified that pairing two abstract rays does not by itself cause an infinite fiber. A second checked the control with a single periodic output action and the unbounded delay of A120. A further check of the final two-coordinate construction verified both implications, the saved field, the use of a classifier on the **actual** g-periodic points, and the need for the stronger entry time exclusion. Another reading of §§1,3,4 checked the computable witnesses for the merged components and the simultaneous diagonal against menus. Use the later hit in a pair. The predecessor at a first hit can be outside the cycle. The simultaneous waiting terms must all be available before running the common search.

**Failed strengthening.** Neither a common time over an infinite domain nor a common closed word Gᵐ Kˡ excluding all extra cycles follows from the respective finite calculations. The first has an actual closed counterexample by §2 with a constant G. For the second the arithmetic control has a prime divisor of m+2l as soon as l is positive. No program realizing that obstruction has been established. The congruence and finite-fiber restrictions in §1 are extra. A proposed amplification using backward histories could not be applied at the probes, which have depth zero.

**Lean question.** For the existing [A120](../formal/FrontierResearch/PeriodicOpen/Lift.lean) timing lift, does a class A hit arbitrarily late by G on the first projection give arbitrarily late visits to the stable pair after one F-step? Does F x = ⟨A,c⟩ imply fixedness when A = G(L x) suffices for G-fixedness of A? Can any map P into periodic points satisfy Fʳ(F x) = P x everywhere?

Lean 4.33.1, stdin only with one thread. The compiled lift was unavailable. Used the existing [Block](../formal/FrontierResearch/PeriodicOpen/Block.lean) and Lift sources together on stdin with their imports deduplicated and these three new lemmas in FrontierResearch.PeriodicOpen.Lift, assuming Book c as in that module.

* reaches uses enters and forward to put a hit beyond both a requested time and the start of printing, then printed and boxCongr.
* reflects applies fixed and reads the first field with unfoldLift and project.
* noUniform applies noReturn at 1+n and the specific start at its own cutoff, transporting periodicity by itAdd and periodicCongr.

All passed. Axiom reports gave propext and Quot.sound, also Classical.choice for noUniform. The tests concern the timing lift only. The classifier enumeration, simultaneous recursion, finite intersection argument and symbolic transfer remain ordinary mathematics.

**Bounded controls.** Run `python3.12 -B experiments/variable-returns/trace.py` (Python 3.12.4). [Source](../experiments/variable-returns/trace.py) SHA-256 `6f909a9d0a00ccbe0478b2b0543ef2dcfd63e92df60fe9b5fb6a4729ea752765`. [Fixture](../results/variable-returns/trace.json) SHA-256 `f41c12d45c6fb8340422dd9f7e379a238aad5c5801b1e800b6f6c2de301b138c`. Deterministic.

For all 3,125 actions on five points check the 5,886 distinct eventual powers within actions. Direct tests on all points rejected 1,889 for failure of reflection. For 3,997 passing cases check the two-coordinate fixed points by inspection of all pairs, then five word choices per case including the prime product. Of 19,985 checks, 2,571 had extra fixed points, all predicted by the residues. These are finite actions and need not support fixed points or precompleteness. The [two substitution checks](../experiments/regular-separation/probe.py) also covered 1,728 projection steps and 1,344 saved-field steps with closed tags including Ω. The latter use the prescribed tuple after field reading, with dummy last fields. They check the abstraction and application order only.
