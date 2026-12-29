# Review of the list comparison and the mixed test

28 December 2026 · [Proof](../../notes/interior28/certificates.md) · [Mixed outcomes](../../notes/interior28/mixed.md) · [Inputs](../../notes/interior28/certificates-replay.md)

The reviews were taken at separate stages. The following records the first objections even when a later argument answered them. The scoped independent checks use the same formal library. No claim is made of a second formalization of the whole proof.

## Bounded level and first review

The first reviewer supplied the open-list lemma in SlotFinal, SHA-256 `d7a1b9d0b2ecaa4f5517e3c989cf72fd67f56d0bdeebea2c4b328969357f0bd4`. Track the introduction level of the second reading's available entries through each tail. The bound is k plus result size, with a strict decrease in the join used for the payload. This handles the actual finite reduction. No coherent choice of an infinite history follows. The parent combined that input with the proof of the two-call case.

The same review passed the replay and double preparation in ShotDual conditionally. It correctly objected that arbitrary list data had no `Printer` proof. In particular at levels 0 and 1 there is no raw result of size strictly below the level, so a nondefault certificate is impossible. The proposed phase comparison does not fix that premise.

A second reading of ShotKey3 accepted `Decoded → Supplies → Printer`. It asked for the full program at the unkeyed entry, the partner result, a distinct second index and the exact level used as budget. The [last section of the proof](../../notes/interior28/certificates.md#4-which-decoder-is-enough) supplies the ordinary convention including the forced failures. ShotDigit reduces the formal premise further to behavior on Church numerals. This is still conditional for the computably self-referential family. Neither the negative test on finite choices nor the correctness of a numerical interpreter is inferred from a compiled theorem.

## Unrestricted print and independent decoder check

The other reviewer gave [Omega2](../../notes/interior28/Omega2.md). Use constant [Ω] for the printer and I for the remaining fields. At every level a raw entry reaches [Ω]. Installing a productive reading at the indicated guarded abstraction gives a term with a Z₀ application head. No reduct of Ω has that head. This rules out the unrestricted inference. To apply it to a preparation, observe that installing λu.f u gives back the same abstraction by β.

The reviewer then proved Packet. A weak head path to [D F], followed independently by any reduction from the same source to [X], implies D F →* X. This applies to both the ordinary entry and the partner. It needs a directional path. An arbitrary β equation does not serve in its place. The first constant-template test Box2 passed. Box3 and Box4 failed in the substitution calculation. The parent repaired the constant-operator version in [Box5](../../notes/interior28/Box5.md). All these controls are weaker than a theorem for the literal F(e). The independent report left that path open. In [ShotDigit](../../notes/interior28/ShotDigit.md), inspect `Keyed.record`, `bodyAt`, `ready`, `print` and `run` together. The operator inside the two binders is actually built with their e. The endpoint is the identical guarded operator with the tied E. Use `run` with either argument, then use `idx` and `dbl` only for conversion of the decoded contents. This discharges that particular path obligation.

## Mixed outputs

A further review of ShotEnd2 accepted `excludesAny` under `Supplies`. Its premise names one offset. It does **not** suffice that the first answer is merely nonperiodic. The counterexample `limits` uses that same premise and arbitrary depth but fails exact agreement at a second index. The stronger positive result uses a normal payload, and the conclusion of `liftNormal` concerns literal abstractions. The normality of a payload must not be confused with visibility of the entire open reading. In fact Ω remains inside the stamps here. The [late observer result](../../notes/interior28/actions.md) would require a separate proof of cofinally visible readings. Whether one can achieve that with a different tag is [a further test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8162889604).

**Verdict.** Conditional comparison and mixed exclusion checked. The arbitrary-list and unrestricted-payload variants have counterexamples. These statements leave the count over all fixed classes open.
