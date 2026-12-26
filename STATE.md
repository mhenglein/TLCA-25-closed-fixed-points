# Global Attack Board — TLCA 25

> **Exploration mode.** New Lean files are allowed under `formal/FrontierResearch/`. Keep publication frozen and add no `.tex` files here. See [AGENTS.md](AGENTS.md). Keep this file <= 120 lines.

## Exact target
- **Problem:** [research/problem.md](research/problem.md) (Intrigila). Determine `{ |S(F)| | F closed }` where `S(F) = { [X]_beta | X closed and F X =_beta X }` in untyped `lambda-beta` (no `eta`).
- Known attainable sizes: `1` and `aleph_0`. Open question ([Q001](research/questions/Q001.md)): does any closed `F` have finite `|S(F)| >= 2`?
- **NO** (`|S(F)| in {1, aleph_0}`): prove that whenever a closed `F` has two `beta`-inequivalent closed fixed points `X !=_beta Y`, `F` has infinitely many closed fixed points.
- **YES** (some finite `k >= 2`): exhibit one closed `F` and prove `|S(F)| = k` (hard part: proving an upper bound ruling out *all* other closed fixed points!).

## Current work · 26 December 2026

[Research guide](notes/resolution/README.md) · [Infinitude](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Finite constructions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) · [Coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140)

- **Open.** Known total counts are one and countably infinite. [Arbitrary finite counts on fixed-point choices](notes/resolution/canonical-spectrum.md) still allow infinitely many other solutions. [Two tests on a common program](notes/resolution/paired-spectrum.md) do not settle one equation.
- **Infinitude.** A collision at β-inequivalent closed labels of [the call U](notes/resolution/root-cover.md) forces a positive power covered by root-active subterms. Without a cover, one closed map injects all closed β classes into the fixed points. The [walk proof](notes/resolution/nonfixed-walk.md) counts paths through actual selected uses. With a cover, [transfer under binders](notes/resolution/guards-under-binders.md) preserves all closed fixed classes. The count inside the system remains open. [Review and scope](reviews/root-cover.md).
- **Finite constructions.** [An eight-round trial](notes/resolution/payments.md) passes and merges the intended answers in a complete list. Eight is sharp under the [field argument](notes/resolution/heights.md). A fixed enumeration of primitive recursive descriptions also allows merger. [Polynomial padding](notes/resolution/padded-minimum.md) of literal proofs excludes every minimum through eight left rounds under the list assumptions, retaining off-key coverage. [Node weights with a finite key test](notes/resolution/weighted-trials.md) separate at all budgets. Every modified row is infinite. [Review](reviews/padded-minimum.md) · [Earlier bound](notes/resolution/minimum-test.md) · [Exceptional row criterion](research/claims/C027.md).
- **Commands.** If Q fixes two classes, [two list lengths](notes/resolution/list-commands.md) at a closed decoder force infinitely many solutions at one waiting input independent of the decoder. [Finite powers](notes/resolution/finite-bounds.md) obstruct a total computable upper bound under the finite nonsingleton hypothesis. A bound required to terminate only at finite counts remains open.
- **Small operators.** [Sixteen size-15 terms](research/claims/C033.md), [24 two-call terms](research/claims/C035.md) and [three size-13 terms](research/claims/C034.md) are infinite. A single rotation settled 24 of 50 two-call terms. 26 remain for other tests. [Issue map and dated evidence](notes/resolution/integration/dec26.md).

## Global routes and bottlenecks

- **Recovery.** At [one fixed decoder](notes/resolution/labels.md#9-there-is-no-effective-choice-of-expensive-labels), unbounded computably enumerable lower bounds from the canonical call would force infinitely many classes. A [singleton](notes/resolution/distance.md) can have unbounded costs with no effective choice of expensive labels. [Changing selectors](notes/resolution/reverse.md) evades this test. [Review](reviews/recovery.md).

1. **Finite count (#150).** With at least nine left rounds, can the chosen old child first meet a print in the [same residual grid](notes/resolution/padded-minimum.md#6-what-remains)? Trace that child through both arms and the intervening copies. Changing the delay after seeing a join changes the program.
2. **Infinitude (#149).** Can a finite system with [root-active open bodies](notes/resolution/root-cover.md#6-the-remaining-count) have finitely many closed solutions but more than one? Test first a single body without leading binders. A distinction by β may survive even when no finite observation can detect it.
3. **Independent tests (#151).** Reopen a parked construction only with a specific falsifier or a way around its recorded obstruction. Check inherited census lemmas before scaling out. See [the next tests](notes/resolution/integration/dec26.md#the-next-decisive-tests).

## Established cases
- Attainable sizes `1` and `aleph_0` are verified; any `F` with a closed `beta`-normal fixed point falls under the published normal-point case ([research/problem.md](research/problem.md)).

## Killed canyons

- **Do not extend without a global closure.** `A118-A145` slot-return / tagged-call micro-variants generated 143 approaches, 29 mini-papers, and a 690-line log with only 3 computational experiments and no global closure.

- [Switching inside fixed programs](notes/resolution/waiting-switches.md) cannot keep every waiting row finite if any command admits two periodic classes. An external procedure promising only numerical answers needs a separate argument.
- The [weighted list](notes/resolution/hidden-state.md) has infinite rows. [Ordered histories at one binder](notes/resolution/ordered-histories.md) have the same obstruction under all three price assumptions, including a strict increase on delivery.
- A [two-sided return](notes/resolution/return-machines.md) can run an arbitrary tape machine. No computable function of the projected proof alone bounds the initial price conditional on a later short join.

The [stopped tests](notes/resolution/integration/stopped.md) give the detailed obstructions. These are exploratory findings. Reopen a route only with a way past its stated obstacle.

- Finite observations of a chosen family cannot bound the full count. [One operator can realize the whole restricted spectrum](notes/resolution/canonical-spectrum.md) while retaining infinitely many other solutions.
- [Two proofs](notes/resolution/universal-loops.md) separate all positive words on the marked pieces. The corresponding changes can still preserve the closed value.
- [Changing observers](notes/resolution/moving-observers.md) can charge an increasing price even for the identity. Accounting must subtract the cost of the new observation.
- [Returning to the same finite table](notes/resolution/changing-probe.md) fails for every stride in a two-sided example.
- [Retaining the control](notes/resolution/retained-key.md) bounds one comparison with an ancestor of P. Repeating the argument still charges for every intervening change of the key.
- [Translations by units](notes/resolution/word-stabilizers.md) on the specified words force a stationary power if those words cover all fixed points.

### Earlier stopped arguments from the [captured arguments branch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/4d8dfb7a09ed3217d6fbc879752a9e76ae6bd5e8)

- [Six stopped arguments](notes/resolution/integration/historical.md#six-stopped-arguments) cover open axes, waiting, positions, one-sided costs, literal spellings and shared prints.

## Archive
- [Captured arguments and Route C](notes/resolution/integration/historical.md) with earlier claims, review limits and checks.
- Full historical log (690 lines): [notes/2026-12-14-state-archive.md](notes/2026-12-14-state-archive.md)
- Registry index: [research/INDEX.md](research/INDEX.md)
