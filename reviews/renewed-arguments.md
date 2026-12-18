# Review of the price and width calculation

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7838346143) · [First bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839009895) · [Stronger test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839083602) · [Check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839390391) · [Argument](../notes/renewed-arguments.md). Branch `codex/tlca25-captured-arguments-20261217`, main base b93cc680, following [b4af503a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b4af503a3f5fe200d2e7f1d730d8dc3bec3eb1b5).

## Attempts to falsify the argument

1. The initial suggestion was to shorten an infinite path by shifting its suffix backwards several layers at a time. A one-sided injection from high ranks does not by itself give this operation. Also a repeated loss in rank has to be paid every time. The proof in §§2–4 needs no such inverse of an abstract injection. For each comparison use the fixed forward reduction on each side, with its own map from target events to source events. Lift a **surviving event** and follow its prescribed forward recipients. A rank is needed on the charged arm only in §§1–3. For the finitely many opposite moves in §4 bound the actual lengths on both arms.
2. An independent objection used (λx.x x) I → I I. The root in the target is indeed new as a redex. It is already the second event of the **calculation** on the source. The step-by-step projection and the first check below distinguish these claims. Surjectivity onto target events follows by carrying the one remaining selection through the entire source segment up to the preserved display. The deterministic target cannot include additional work before that display. The next segment uses the inherited selection, so the maps on finite prefixes extend the previous ones. All edges out of each retained pop are kept by [recipient survival](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/continuing-query.md#5-alignment-through-a-chain). The [five-step objection](../notes/captured-arguments.md) to aligning the histories behind a common recipient still applies. We do not lift an unspecified incoming history.
3. At a closed zero the first semantic stop may precede the ordinary exposure of a unary head f after filling. Sections 1–2 separate these assertions. The third test requires open productivity and the specified comparison at Ω. An equation at an arbitrary unsolvable term does not justify this open lifting.
4. Different paths can have cross edges. The exclusion is from the row with the **later** selected child to the earlier child, which is live. It uses the first live successor, not the first chronological successor with no qualification. Any intervening event on a path to the earlier child is itself live. Conversely, two crossings with children in the opposite order do not give a contradiction to earliest choice. The fractional sum charges only intervals on one path. Their endpoints do not overlap as integer cuts in the convention (a,b].
5. An infinite ray need not set the rate. In particular the C C slots of the queue pass on their insertion to another C C after m layers. There is also result supply to the next pop within the current layer. A hand-picked path of slow insertions is not necessarily the earliest-live path. The rational denominator argument uses potentials on **all edges** including nonminimal delays.
6. Using just the cyclic redex addresses in §6 would miss transient sites copied out of a cycle. The selected set contains the full basin under the partial parent function. A proper residual occurring inside a newly created surrounding redex is still an old redex. The optional replacement by f comes only after no selected redex fires. In particular an inactive Ω can be removed for a schedule test, without claiming Ω =β f.
7. A separate attempted proof of a unit rate with every arity one ran into a syntactic problem. If a literal lambda B applied to fresh x reaches x N, can N contain B? Loss of the original root does not settle it. For A=λu y.y(λv.(u u)v), B=λv.(A A)v, we have B x → (A A)x → (λy.y B)x → x B. This uses two pending arguments. Ruling out a new B assembled by substitution in the unary case would need another argument. Neither the proposed universal bound nor the proposed unary impossibility is used here.

## Reproduction

From the branch root use Python 3.12 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/renewed_check.py | diff -u results/captured-arguments/renewed.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch
python3.12 -B ../experiments/captured-arguments/renewed_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python control](../experiments/captured-arguments/renewed_check.py) reuses the de Bruijn syntax and parallel reduction of [directed checks](../experiments/captured-arguments/directed_check.py) and the independent unshared run of [speed checks](../experiments/captured-arguments/speed_check.py). Source and target evaluations run independently. The check then computes the raw positions of the removed steps from the selection on the source and compares the retained events with the actual target. Across 11,337 parallel tests, 185,350 events were deleted, 257,477 were kept and 206,546 target edges agreed. This includes old redexes under binders and in erased or duplicated terms. The stabilization check on 107 literal returns removed 36 slots in 17 passes and exercised three dead sites. The sharpness check covers all 32 reduced fractions p/q with 1≤q≤p≤10 on 141 cuts. It counts distinct observed columns and verifies all diagonal edges and the forbidden path direction. The queue checks compare slow insertion and fast controller paths at five periods. See the [recorded totals](../results/captured-arguments/renewed.json). All are finite tests.

The separate [Lean stdin check](../experiments/captured-arguments/renewed_lean.py) has 30 axiom reports, using at most propext, Classical.choice and Quot.sound. It defines traces on natural event indices, the order embedding `View` from a reduct, `First`, and live paths. Given an induced edge embedding and deletion of immediate pairs only, `see` proves the all-children condition when supplies intervene in the frame. `View.liftRun`, `View.first` and `transport` check the order and infinite paths. Under the `Prices` hypotheses, `pump`, `apart`, `avoid`, `many` and `superlinear` prove the integer estimates. In particular `superlinear` gives M·r+1 rows at every cut after any sufficiently high live pop of rank r. `zeros` excludes indirect cross paths, `sites` separates the chosen witnesses and `separateTight` checks the potential obstruction. The extraction from β, price limits, summation in (2), full denominator argument and pruning are ordinary proofs. The checks do not certify the open count theorem.

SHA-256

```text
4fb6708c4891719895b682018ea3ed51b4f92c9a1ac06629963047eed7e2139d  renewed_check.py
23975a3a8fa35ca674a6a5bb45e8952cb5cefa7905d5e435e2053ac12aa1642e  renewed_lean.py
af1240e52262a0a473ae2edc5c03131f22e58e1bf4e753d68b13aeb2e1fb4d30  renewed.json
```
