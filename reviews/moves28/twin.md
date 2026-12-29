# Readback of the arbitrary-parameter collision theorem

29 December 2026 · [Proof](../../notes/moves28/twin.md) · [Controls](../../notes/moves28/twin-limits.md) · [Replay](../../notes/moves28/twin-replay.md)

Two independent reviewers checked the complete Twin21 input with SHA-256 `739332f55d202f219776e5f59ebd3e59a20aa0ec4c9b44d30fcfb0750720f78a`. Both accept the following scope.

* [Projection and liveness review](../../results/moves28/twin/BothHeads-archive.json). The first reading treated a projection of syntax as a lambda computation. The reviewer withdrew that objection on seeing Paint. The intermediate review still required a proof of reduction transport and activation under binders. The final review accepted `Paint.pull`, `Paint.lift`, `fully`, `locked`, `meet`, `subjoin` and `shrink`. One root-directory replay lacked the module path. The successful replay was from formal.
* [Final theorem review](../../results/moves28/twin/TwinAudit-archive.json). The reviewer checked the disjunctive kernel, both infinitude corollaries and the implication of finiteness. OnlyAt repeats the application of the finite-range lemma with its arbitrary input k explicit. TwinRead prints the elaborated uses and the hypotheses.
* [Separate list challenge](../../results/moves28/twin/Lockstep-archive.json). The stronger synchronization statement is unproved here. The current proof uses a direct-or-printed comparison in one direction and discharges both printed alternatives when the requisite old class differs from z. No failing stage attempt is a dependency.

## Integrator checks

The proof of `Live` quantifies over every finite number of calls. It uses no limit rule for β. The distinguished variable moves through binder shifts and cannot be captured by the substitution maps. `shadeLive` replaces f by λa.f a only in a weak-head path argument and pays for the actual head contraction.

A marked Ω node records an actual reduct of the list and β-equality of its index with the displayed first argument. This is enough because the latter's depth property is β-invariant. `Every` tests all uniform closings by terms with zero applications. Its use preserves bsize exactly. At a simultaneous mark, a failure of this test would contradict the original lower bound on **every** common reduct of x and y. The substantive use of classical reasoning here is present in the printed axioms.

The final injection outside the exceptional class uses `leftOff`. The two directions of `exactFibres` do not require a separate hypothesis about z. The count conclusion still requires an off-anchor witness or the failure of the anchor equation. None of the three results proves coverage or a finite-count example. No global TLCA claim follows.

Verdict PASS for the stated collision theorem, necessary condition and conditional infinitude.
