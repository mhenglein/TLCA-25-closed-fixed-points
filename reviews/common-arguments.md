# Review of the common fixed point construction

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830536964) · [Proof](../notes/common-arguments.md) · [Expanded phases](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831011641) · [Graph](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831038526) · [Rank](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7831147754) · branch `codex/tlca25-captured-arguments-20261217` after [23c247cb](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/23c247cb17b1d670200815e55a7c71f9f85ede57/notes/late-arguments.md), main base b93cc680. Informal proof with conditional Lean theorems and finite controls.

## Critical checks

* **Required kernel.** A family with H_z(p)=p cannot be jointly injective on all pairs. Even injectivity restricted to inputs other than p would allow a second preimage of p. The claimed formula instead says that **each** row is injective on all inputs and all non-p outputs determine both fields. One must install every phase link of a valid cycle. Without this the proof that all printed phases are p would fail. Their comparisons use the finished list. Existence of these comparisons is checked by finite certificates.
* **Guard versus class.** The expanded phase is indeed β-equal to the previous unexpanded one. It is deliberately a particular spelling of p. After arbitrary advance on the right we cannot read its head history backwards or infer a price from β-equivalence. An independent objection pointed out that the whole right stack could reduce for free. We compose a comparison with (3) on the specified spelling instead. The parallel rectangle covers even such advances. Only the old-pair alternative in the installed projection charges an old layer and identifies the key. Every raw source gives a **new** full allowance. This deals also with a join ending at a pending binder. The test uses the actual directed theorem, not the withdrawn supplier alignment.
* **Unbounded m.** In the proof with rank r the remaining length must be **strictly** greater than r when m>b. Equality would allow length zero at rank zero. The alternative using the first field restarts at the actual anchor code, not at an arbitrary representative of that class. If every spelling of the enabled p were permitted as a trial key, this argument would need a further bound. The special printing program avoids the need.
* **Matching keys.** Reading the first projection of the whole kernel at p would be invalid. Key agreement in a costly step comes only from the old pair or from comparison to the first field of an actual raw source. In the graph, a marked H child cannot equal an external Ω z because it can expose a binder. An unmarked variable is filled by p before the comparison. Specified keys of unbounded levels can be handled by acyclicity for each key, even when there are infinitely many instances of it.
* **Why the row proof does not already prove the graph result.** Capturing one p at each enabled key gives no control of the other fixed terms of arbitrary feedback. H_p and x ↦ H_x(x) agree at p. The first has only p periodic, and the second has injections at every least period. The different histories in the first field of the latter are used. The graph assertion requires the particular common program, including (5).
* **Flattening and periods.** An auxiliary layer does not take a fresh time step. Rotating the tag at every edge of the flat graph could give a proper divisor of the intended period after eliminating the auxiliaries. Only the original dependencies contribute, including eliminated assignment edges. An assignment cycle by itself admits arbitrary constant solutions and need not admit all periods. The separate limit on periods is necessary.
* **Impact.** These results exclude an entire form of feedback for producing a finite count above one. Neither the all-systems count nor row injectivity assumes an effective test for β-inequality. The gap for arbitrary F remains the existence of a usable rank or an equivalent way to exclude all costly hits. A uniform width bound on ordinary reductions is not used.

An independent read of §§3–5 found no graph counterexample. The proof now states the binder calculation for marked variables separately from arbitrary marked constants. It specifies the exact phase on an auxiliary and an assignment, with a nested example. These clarifications do not change the hypotheses of the checks.

## Tests

From the repository root using Python 3.12.5 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/common_check.py | diff -u results/captured-arguments/common.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Directed.Project FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/common_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Finite test](../experiments/captured-arguments/common_check.py) · [output](../results/captured-arguments/common.json).

1. A de Bruijn implementation checks the first binder of 96 expansion programs of lengths 0 through 7 and 16 anchors. The interpreter position contains I so an unwanted early step changes the literal code. All input counts are applied identities on Scott numerals. First-binder paths for 54 three-row probes test 126 charged spine positions and 54 rotations. The mock row exposes a binder and repeated arguments. These tests do not implement the self-referential link checker or test infinite kernel closure.
2. With four constant kinds (p, two other distinct enabled classes, one failed class), the test exhausts every flat system of sizes 1 through 3. There are 25, 1,296 and 117,649 graphs. Direct enumeration of all passing subsets and independent deletion by following right paths give the same greatest markings throughout. The marked subgraphs with a cycle number 5, 480 and 59,139. Each ambiguous marking case has a cycle. A separate rank test examines the edges encountered, budgets up to 8 and expansions up to 20. It checks 3,815 positive-length steps and 104 terminal uses. This tests the graph logic, not a numerical approximation to λβ.

[Lean stdin](../experiments/captured-arguments/common_lean.py) · 28 axiom reports, at most propext and Quot.sound.

* `fields`, `sameHead`, `exactBinder` and `split` recover two simultaneous charged field comparisons through the repository's `Directed.Project.project`, including the raw-end case.
* `Table` requires directed bounds for a and E, the local trial continuation, the anchor identities, the installed links for expanded rows together with their β readings and the first-head format. `phase`, `reflect` and `kernel` then give the phase value and the forward implication of (1).
* `Run` specifies the release and local rank condition **only on a hit**. `prepare`, `cheaper`, `avoid`, `outside` and `old` prove strict decrease, exclusion and both projections off the exceptional class, allowing arbitrary stack levels and row types. The `mark` relation can give multiple roles to the same term.
* `lastTick`, `cost`, `release`, `lastApp`, `contact` and `recover` derive the h-round expense with an arbitrary changing last argument and the descent for a comparison of two such calls, given the normality, head, decoder and marked-child data. The checker needs an actual head path for the binder on the right. It cannot use only an equation.
* The compiler, generic graph assignment, choice of rotations and end-to-end infinitude are ordinary arguments. The tests neither create Lean library files nor change the publication freeze.

SHA-256 hashes follow.

```text
faeb7f4085602b2f28d60ecedff4b7c6915a502f1a8438aaef5ee859d17bb0b0  common_check.py
7b98474297d05590f5fd0c6ecc9c856098014064899b81143235bb8f0185d5e8  common_lean.py
ffc9cbfcdbe5ad1f9b816b12170845dbefbb9557eced31d7843db3ca77b8b5b0  common.json
```
