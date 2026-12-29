# Replay the literal lists and mixed histories

28 December 2026 · [Plan](certificates-plan.md) · [Proof](certificates.md) · [Mixed outcomes](mixed.md) · [Review](../../reviews/interior28/certificates.md)

Main 2d6fe3160a8816a06a16f183d0a870122a509a89, parent draft #196 049d54d59fc88beb61b84fa89226fa0825bd5076. Python 3.12.5 and Lean 4.33.1 on arm64 macOS. Run at the repository root.

```sh
LEAN_NUM_THREADS=1 python3.12 -IB experiments/interior28/certchecks.py --build
python3.12 -IB experiments/interior28/certchecks.py --extract Packet
```

[Runner](../../experiments/interior28/certchecks.py) · [Manifest](../../results/interior28/certificates/checksums.tsv) · [Transcripts](../../results/interior28/certificates) · [Input differences](../../results/interior28/certificates/trials.json)

The three complete inputs are [ShotDigit](ShotDigit.md), [Omega2](Omega2.md) and [Box5](Box5.md). All other saved inputs are reconstructed by line edits. The runner checks source and output hashes and matches the full strict transcript. The kernel subset is also compiled in temporary directories and passed through leanchecker. Seven successful short controls have no printed axiom reports. The reported dependencies in successful inputs are at most propext, Classical.choice and Quot.sound. No seed, search cutoff or library edits. The supplied decoder condition and quantification over closed arguments are mathematical restrictions.

| Inputs | Test and repair |
|---|---|
| Slot1, Slot1b, Slot2, SlotBounded, SlotFinal | Strengthen the old slot lemma with the cost of the new level. Qualify the initial endpoint relation, carry the size through the mutual recursion and check the integrated namespace. Slot2 and SlotBounded differ by one final newline. |
| Never, Near, Near2, NearPhase, NearPhase2 | Replace a support claim by universal exclusion under substitution. Check replay, conversion around a clash and the offset test. |
| Shot, Shot2, ShotFollow, ShotStart, ShotBag, ShotPrint, ShotBoth | Transfer raw calls, preserve their unreduced arguments, transport a closed print into the local context and invoke the two smaller comparisons. |
| ShotClass, ShotClass2, ShotJoint, ShotJoint2, ShotDual | Fix the displayed substitution and namespace, discharge the open-list premise, then peel the two guard heads and cancel at closed arguments. |
| ShotRead, ShotSupplies, ShotKey, ShotKey2, ShotKey3 | Derive the print property from the actual endpoints. Correct weakening through substitution and the namespaces of the head and constant lemmas. Tie the recursive list. |
| ShotDeep, ShotClean, ShotEnd, ShotEnd2, ShotDigit | Weaken the second return to arbitrary depth. Prove normal recovery, correct the varying payload substitution, check the exact Church addresses and literal installed join. |
| Omega1, Omega2 | Arbitrary legal list data can print Ω. The latter uses the actual unary productivity predicate. |
| Box1, Box2, Box3, Box4, Box5, Packet | Compare a specified pack with arbitrary pack reducts, run a constant operator and then try the strip argument under two binders. Box5 repairs the simplification in Box4. Packet isolates the independent head-path implication. |

40 inputs, 29 successful with 11 kernel checks, 11 expected diagnostics. [Earlier diagnostic log](../../results/interior28/certificates/earlier-diagnostics.json) preserves 20 additional outputs for intermediate edits of Slot2 and the pack tests. Some of those intermediate source versions were overwritten during development. These outputs are historical only and excluded from the replay totals. In particular use the replayed Slot2 source and transcript for the successful result.
