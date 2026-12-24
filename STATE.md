# Global Attack Board — TLCA 25

> **Exploration mode.** New Lean files are allowed under `formal/FrontierResearch/`. Keep publication frozen and add no `.tex` files here. See [AGENTS.md](AGENTS.md). Keep this file <= 120 lines.

## Exact target
- **Problem:** [research/problem.md](research/problem.md) (Intrigila). Determine `{ |S(F)| | F closed }` where `S(F) = { [X]_beta | X closed and F X =_beta X }` in untyped `lambda-beta` (no `eta`).
- Known attainable sizes: `1` and `aleph_0`. Open question ([Q001](research/questions/Q001.md)): does any closed `F` have finite `|S(F)| >= 2`?
- **NO** (`|S(F)| in {1, aleph_0}`): prove that whenever a closed `F` has two `beta`-inequivalent closed fixed points `X !=_beta Y`, `F` has infinitely many closed fixed points.
- **YES** (some finite `k >= 2`): exhibit one closed `F` and prove `|S(F)| = k` (hard part: proving an upper bound ruling out *all* other closed fixed points!).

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

## Key established facts & killed canyons
- Attainable sizes `1` and `aleph_0` are verified; any `F` with a closed `beta`-normal fixed point falls under the published normal-point case ([research/problem.md](research/problem.md)).
- **Killed canyon (do not extend further without a global closure):** `A118-A145` slot-return / tagged-call micro-variants generated 143 approaches, 29 mini-papers, and a 690-line log with only 3 computational experiments and no global closure.

- A repeated comparison can realize every finite word of result and operand transmissions inside one datum. A missing word anywhere cannot prove separation. See [history test](notes/resolution/history-test.md).
- [Fresh frame test](notes/resolution/fresh-scopes.md) gives one proof traversing arbitrarily many fresh binders and then doing arbitrarily much linked work in the compulsory output.

- [Open axes](notes/resolution/open-axis-check.md) at one centre do not justify moving the centre. [Open beta stages](notes/resolution/beta-stages.md) already give all conversion at a finite stage.
- [Stopping on merger](notes/resolution/stopping-test.md) leaves a special entry costing the whole delay. [A synchronized counter](notes/resolution/whole-input.md) bounds one comparison, yet one repeated proof advances it without bound.

- [Checked index](notes/resolution/checked-index.md) has absolute pulse times. Blocking a test in every prefix of approvals [leaves an injection](notes/resolution/charge-obstruction.md) even with no rate bound.

- [Pulse origins](notes/resolution/pulse-origins.md) are rigid through one parallel development. Two serial steps allow every index at the second pulse.

- [Signed counts](notes/resolution/signed-tests.md) fail at a recursive insertion. A separating additive bit would need infinitely many effects within spellings of a single projection.

- [Late intervals](notes/resolution/late-intervals.md) shrink forwards. One contraction in a recursive function can lose arbitrarily many at arbitrarily late positions. The [degree bound](notes/resolution/split-degree.md) on lost groups fails for projected steps.

- The [clean path bound](notes/resolution/closed-sources.md) excludes bounded registers for an inspecting counter. [Exposure meetings](notes/resolution/crossing-exposures.md) are necessary at arbitrarily late cuts and can occur at every cut.
- [History readings](notes/resolution/history-orbits.md) bound an inspecting counter under one-way determination. Actual intersections can have arbitrarily large middle rank between two zero ranks.
- [Parameter rates](notes/resolution/parameter-rate.md) rule out charging a stationary specialization afresh on each unfolding. A moving normal parameter can cost every solution the same unbounded rate.
- A [fixed visible counter](notes/resolution/stationary-slot.md) can stay put or advance at either of two distinct solutions. Deleting a first operand at a free letter reflects both parallel budgets.
- [Idle spans](notes/resolution/idle-spans.md) force diverging gaps between head steps for one horizontal contraction per cut. Binary runs allow sparse progress under the resulting rank constraints.
- [Neutral operands](notes/resolution/neutral-returns.md) give an effective bound at width one even on sparse clock payments. Width two can alternate indefinitely without inspection. Freeze individual strip tests pending a route through unrestricted changes of approval.
- The [first live child](notes/resolution/first-child.md) cannot be late twice in succession. A delayed call requires many copies in one binder, but no uniform capacity bound follows from the stack tests.
- [Counter words](notes/resolution/counter-words.md) force uniformly cheap uses in every sufficiently long block if all paths must enable a link. One chosen path alone allows unbounded cost even at every step.
- [Changing observers](notes/resolution/moving-observers.md) can charge an increasing price at every level even for the identity. Subtract the cost of changing observations before inferring any separation.
- [Storing both x and F x](notes/resolution/diagonal-prices.md) can halve the cost even at a single exactly synchronized release for an injective F. The comparison alone cannot pay for strict joint descent.
- [One change at every invariant label](notes/resolution/essential-labels.md) can erase the input at one shift, yet all the corresponding fixed points stay distinct. Varying labels alone cannot prevent these changes.
- [Compatible orders and partial tables](notes/resolution/partial-tables.md) leave a separation inside one Böhm class. A distinguishing finite table at closed fixed points already forces infinitude by C006.
- [Controller delays](notes/resolution/controller-answers.md) have the same exact minimum at every fixed class of the tested printer. A finite count requires unbounded literal prices within a single class.
- [Waiting for a choice](notes/resolution/default-histories.md) requires infinitely many default components. The zero-only promise already gives full coverage. A111 requires a prior realization at each imposed loop.
- [Positive products](notes/resolution/positive-products.md) allow coherent roots and prescribed divisibilities inside intermediate levels. A cycle of squaring already violates finite feasibility. The same product orders occur on names with only two idempotents.
- [Matching all reading tables](notes/resolution/changing-probe.md) fails for every comparison and stride even with two head steps per return. A deeper probe distinguishes each pair of times.
- [Proof groups](notes/resolution/universal-loops.md) can contain every closed action inside one invisible tag. Two proofs distinguish all positive words even with visible changes. This alone gives no new fixed class.

- [Word dynamics](notes/resolution/word-stabilizers.md) with full fixed-point coverage and unit translations force a stationary power. Reading arbitrary stabilizers by a first factor fails because P admits every group prefix.

## Archive
- Full historical log (690 lines): [notes/2026-12-14-state-archive.md](notes/2026-12-14-state-archive.md)
- Registry index: [research/INDEX.md](research/INDEX.md)
