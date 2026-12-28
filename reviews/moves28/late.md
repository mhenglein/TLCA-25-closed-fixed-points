# Review of the closed selector

28 December 2026 · [Proof](../../notes/moves28/late.md) · [Lean fragment](../../notes/moves28/Contrast12.md) · [Replay](../../notes/moves28/late-replay.md)

The combined input SHA-256 is `23b02b74ecc77752a7f6c97e7f9cfca9b360353ca9b9206e56b8b8c79b3f89ce`. Strict Lean compilation and separate kernel replay passed. The reported axioms of `Generator.exist` are propext, Classical.choice and Quot.sound. There is no axiom asserting any mathematical classifier, evaluation rule or periodicity result.

## Independent checks

The [pending-head review](../../results/moves28/late/ReadCut-archive.json) first inspected the conditional `secondEscape` result. At that stage it required literal realizability of the parameterized printer, including raw nonnumerals. The final reviewer test printed the expanded implicit arguments and directly applied `emits` and `exactRead` under one common configuration. The same instance is installed before `closedProbes` and `assemble`. The two sides of the comparison have different data but a common reference. This is necessary in the print case.

The [separate review](../../results/moves28/late/Inspect-archive.json) first checked the Contrast9 lemmas before the existential composition was available. Its objection to assuming an anchor and a sufficiently broad decoder is met by `Generator.exist`. The corrected type probe directly discharges `∃ w, Whole w` from `RawCodes.covers`. The reviewer checked the numerals via `address` and the opposite direction via actual head steps. Both final reviews pass the scoped claim. Their initial reservations and final decisions are preserved. The reviewer who supplied the decoder also checked its integration. The other reviewer tested it independently.

## Scope of the verdict

* `exists` in the ordinary statement means finite closed lambda terms are proved to exist. Some components use classical choice from representation theorems, so the result does not supply an extracted printed normal form.
* `Seen` is a condition on an observation, quantified over all closed E′, b, s and x with the same reference. The theorem does not require the matching V to be fixed. `exactRead` applies to all closed inputs. The equivalence with D in the field `exactly` requires actual fixedness under this particular B.
* `Escape.sep` is an implication from agreement of outputs applied to I to agreement of parameters. Applying equality to I therefore gives injectivity for the programs themselves. `Escape.fixed` and `Escape.outside` concern those same programs under the same B. `many` counts infinitely many by applying the injection to pairwise distinct closed witnesses.
* No deduction from two key observations to general program equality is used. No η, infinite reduction, or completeness of a bounded search is used. The result is a counterexample to the proposed sufficiency test only. Q001 is open.
