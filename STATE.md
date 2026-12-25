# Global Attack Board — TLCA 25

> **Exploration mode.** New Lean files are allowed under `formal/FrontierResearch/`. Keep publication frozen and add no `.tex` files here. See [AGENTS.md](AGENTS.md). Keep this file <= 120 lines.

## Exact target
- **Problem:** [research/problem.md](research/problem.md) (Intrigila). Determine `{ |S(F)| | F closed }` where `S(F) = { [X]_beta | X closed and F X =_beta X }` in untyped `lambda-beta` (no `eta`).
- Known attainable sizes: `1` and `aleph_0`. Open question ([Q001](research/questions/Q001.md)): does any closed `F` have finite `|S(F)| >= 2`?
- **NO** (`|S(F)| in {1, aleph_0}`): prove that whenever a closed `F` has two `beta`-inequivalent closed fixed points `X !=_beta Y`, `F` has infinitely many closed fixed points.
- **YES** (some finite `k >= 2`): exhibit one closed `F` and prove `|S(F)| = k` (hard part: proving an upper bound ruling out *all* other closed fixed points!).

## Current work · 25 December

[Research guide](notes/resolution/README.md) · [Infinitude](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Finite constructions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) · [Coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140)

- **Open.** Known total counts are one and countably infinite. [Arbitrary finite counts on fixed-point choices](notes/resolution/canonical-spectrum.md) still allow infinitely many other solutions. [Two tests on a common program](notes/resolution/paired-spectrum.md) do not settle one equation.
- **Infinitude.** If the label escapes a [root-active cover](notes/resolution/cover-test.md) despite the inert collision, the comparison must [move entire trees of reads](notes/resolution/binding-trees.md). [Every block of k full rounds](notes/resolution/prescribed.md) contains a contraction where [one call supplies two different copies](notes/resolution/earliest-call.md) repeatedly. Here k is the length of the longer collision path in parallel rounds. Can a choice of reduction force longer gaps? With a cover, [transfer to unsolvable systems](notes/resolution/consuming-binders.md) and count all their solutions.
- **Finite constructions.** Test [closed guarded equations](notes/resolution/lifting-word-equations.md) for extra solutions and use the [minimizing comparison](notes/resolution/retained-key.md#2-a-forced-comparison) to separate the two proposed solutions or prove they merge.

## Global routes & load-bearing bottlenecks

1. **Route A (NO — Uniform third/infinite fixed-point generator from `X !=_beta Y`):**
   - Given closed `F` and closed `X !=_beta Y` with `F X =_beta X` and `F Y =_beta Y` (neither having a normal form, by the published normal-point result), construct a third (or infinite family of) `beta`-inequivalent closed fixed points using global `lambda-beta` machinery: Bohm trees / Levy-Longo trees, Visser/Statman topology, separability, double fixed-point combinators, or diagonalization over `X` and `Y`.
   - **Bottleneck:** Bypass the case where `X` and `Y` are unsolvable / share the same Bohm tree (where classical Bohm separability fails), using pure `beta`-convertibility structure (e.g. outer head reduction / Church-Rosser / standardization).
2. **Route B (YES — Candidate finite-fixed-point combinator search & synthesis):**
   - Search (`experiments/`) for a closed combinator `F` (e.g., self-interpreting / Gödel-numbered / error-trapping / finite-Bohm-tree combinator) whose fixed-point equation collapses every closed `X =_beta F X` into exactly 2 `beta`-classes.
   - **Bottleneck:** Defeating standard fixed-point combinators (`Y F`, `Theta F`, Turing/Klop variants) and preventing `F` from admitting infinitely many unsolvable or tagged fixed points.
3. **Route C (Clean-room strategist & adversarial falsification):**
   - Fresh-context strategy pass reading only `research/problem.md` + this board (hiding `A001-A145`) to propose global semantic/syntactic invariants, paired with fast Python/lambda-evaluator scripts testing candidate constructions against `Y`/`Theta`/diagonal generators.
   - **Bottleneck:** Kill weak constructions or false intermediate lemmas in minutes.

## Established cases
- Attainable sizes `1` and `aleph_0` are verified; any `F` with a closed `beta`-normal fixed point falls under the published normal-point case ([research/problem.md](research/problem.md)).

## Killed canyons

- **Do not extend without a global closure.** `A118-A145` slot-return / tagged-call micro-variants generated 143 approaches, 29 mini-papers, and a 690-line log with only 3 computational experiments and no global closure.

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
