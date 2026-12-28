# Replay the visible history

28 December 2026 · [Plan](visible-plan.md) · [Proof](visible.md) · [Review](../../reviews/interior28/visible.md)

Base main 2d6fe3160a8816a06a16f183d0a870122a509a89, parent draft #196 51568e39344439f4e6711cca107a813eb4b64276. Python 3.12.5 and Lean 4.33.1 on arm64 macOS. Run at the repository root.

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/visiblechecks.py --build
python3.12 -IB experiments/interior28/visiblechecks.py --extract BinderShift
```

[Runner](../../experiments/interior28/visiblechecks.py) · [Manifest](../../results/interior28/visible/checksums.tsv) · [Outputs](../../results/interior28/visible) · [Input differences](../../results/interior28/visible/trials.json)

The standalone inputs [HaloFinal](HaloFinal.md), [BlindLit3](BlindLit3.md) and [BinderBad](BinderBad.md) have source fences. Other tests are reconstructed from them by exact line edits. The runner compares SHA-256 for each input and transcript and checks every transcript under strict stdin, then compiles selected successes and runs leanchecker on the resulting objects. The final source combines previously checked parts of [LitRen2](LitRen2.md) and [ShotDigit](ShotDigit.md), using the modified generator, comparison and new count implications. Treat them as separate modules. No imports are added to the library.

| Inputs | Test and repair |
|---|---|
| Halo, HaloCore | Separate the two different binder spines and protect a single closed normal payload at every depth. |
| HaloClean, HaloNear, HaloGuard | Close a definitional equality, derive β equality against any productive rival, and refute both unrestricted stamp implications with closed payloads. |
| HaloMatch, HaloMatch2 | Make the free name and tag explicit to infer the ambient type. Recheck the list and printer, including the closed test laws. |
| HaloLit, HaloLate, HaloWeak | Check cofinal visibility, constancy on open inputs and the single later advance obstruction. |
| HaloExact, HaloUnique, HaloFinal | Remove partial expansions, force a binder, drop an unnecessary printer assumption in the counterexample, and check the whole equivalence. |
| BlindLit1, BlindLit2, BlindLit3 | Independent calculations of cofinal visibility. Fix variable scopes and prove the visibility of the two applied halves before applying the tag. |
| BinderBad, BinderShift | Independent failure of the unconditional rule and a sufficient condition under which a shift can be cancelled. |

18 inputs with 13 successful, 7 kernel checks and 5 expected diagnostics. The three successful independent controls print no axiom report. Reported dependencies in successful inputs are at most propext, Classical.choice and Quot.sound. No randomized or budgeted search. [Two earlier diagnostic logs](../../results/interior28/visible/earlier-diagnostics.json) are historical only. Earlier in-place edits of the first binder test left those transcripts without the source variants and they are excluded from the replay totals.
