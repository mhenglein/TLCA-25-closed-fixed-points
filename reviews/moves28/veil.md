# Audit of the arbitrary-selector argument

29 December 2026 · [Proof](../../notes/moves28/veil.md) · [Controls](../../notes/moves28/veil-limits.md) · [Replay](../../notes/moves28/veil-replay.md)

Two independent reviewers examined the earlier argument and then the complete input, SHA-256 `8581eae56eb6ef101f2be67aa8724567c2dbd864039ebf2f9ac7e325d6a2ef32`. Their earlier objections are retained.

* [Prefix review](../../results/moves28/veil/VeilAudit-archive.json). Veil8 alone did not justify lifting a β-equality to an open path. The reviewer gave a counterexample to unrestricted lifting. The Veil11 addendum checks that the actual hypotheses are obtained by `opens`, `streamStep`, `mustStep`, `mustPass` and the two exclusion lemmas. It explicitly requires the caller to supply the endpoint shapes.
* [Final readback](../../results/moves28/veil/VeilFinal-archive.json). The reviewer checked the endpoint shapes, the unchanged last argument, the size bounds in the recursive branches, `Source` carrying the stream obligation and the final quantifiers. The separate readback VRead instantiates `every` on Curry as a non-vacuity check.
* [Second review](../../results/moves28/veil/UniversalTest-archive.json). The erasing-prefix control rules out inferring survival of the second field from the packet swap. The final addendum accepts the actual use of the swap and the later recovery from unchanged early pairs or strict descent.

## Integrator readback

The premise `Chooses h` quantifies over closed terms only. The proof obtains a one-free-variable path from two closed probes. It uses the full selector law at the constructed rows to prove fixedness. The two references to Z and V are literal self-applications. Both hit equations are proved. The generic parameter h is the same at every occurrence.

The size is counted at a syntactically common reduct from Church–Rosser. In `compareResidual`, only the head u is reduced to Ω. The comparison uses the original last argument and the strict inequality against the original endpoint. `uniqueTag` recurses with an arbitrary residual stream or the actual base term. Its printed-anchor branch has the precise shape Z h. It cannot be cited with an unrelated z.

`every` gives a computably specified anchor and a closed supplier separating all closed input classes, plus the formal infinitude predicate. The lower bound is sufficient because terms are finite. Neither uniqueness of representatives nor coverage by the supplier is asserted. The last declarations report propext and Quot.sound. Inherited declarations also use Classical.choice. No successful input requires sorryAx.

Verdict PASS for each h with the constructed Z. The general fixed-point problem remains open.
