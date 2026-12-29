# Adversarial review of the two depth thresholds

29 December 2026 · [Proof](../../notes/moves28/sharp.md) · [Lean fragment](../../notes/moves28/SpanAt7.md) · [Replay](../../notes/moves28/sharp-replay.md)

Scope is the local fragment on parent `8ad4d605b5e508329277557624e4f1cd5d7ab23f`, final input SHA-256 `d717354ca69503998d928a07a6aaae9c4bb786f569207d62c4502ec52455ae2d`. The two independent reviews worked outside the tree. First verdicts and subsequent changes of scope are retained with their input and log hashes.

## First review

[Full record](../../results/moves28/sharp/Sharp-archive.json). The reviewer tested the first possible crossing, the use of closed selector equations, peeling both fields after Ω, transport of centredness through the raw layer and congruence of the joint presentation under application. The last three tests have separate Lean inputs. An initial namespace failure in the centredness test is described in the archive. The first audit did not establish the universal upper bound for the original D. On the modified program the reviewer checked the internal extra application, preservation of closed action, the exact mixed bounds and the universal example. Both SpanAt4 and SpanAt7 passed a separate strict replay. Verdict **PASS for E and the explicitly conditional D result**. No inference of open agreement between the programs.

## Second review

[Full record](../../results/moves28/sharp/DiagonalMerge-archive.json). This reviewer initially objected to identifying two unary equations with one shared body, to assuming a closed calculation on a free input, and to the named-program translation. The first two points are addressed by `cross`, `Sure` and the separate `Extra.sure` calculation. The reviewer rechecked the final application bridge, `Pair.transfer`, the use of finite collapse and both directions of the closed fixed-point equivalence. Verdict **PASS for the exact syntax and closed-action comparison**. The reviewer asks to make the name translation explicit.

## Resolution of the naming question

All names in the [proof](../../notes/moves28/sharp.md) are definitions. Here is the full correspondence in the formal input.

| Term | Expression |
| --- | --- |
| W(z,x) | `FreshLink.wrap z x` |
| wₐ(u,v) | `Cloak.word a u v`, definitionally application of a to the preceding wrapper |
| R(x), open | `Shifted.tag h z x`, the weakened `Cloak.run false h z` on `box o (box I x)` |
| R(u), closed | `Twin.raw h z u` by `Shifted.tagFill` |
| Hₕʲ(R(x)) | `Shifted.pad h z j x` by its two defining clauses |
| Dⱼ | `Shifted.machine h z j`, the abstraction of `Shifted.turn h z j f` |
| H𝓰ʲ(R(x)) | `Extra.stage h z j x`, with exactly the same base as pad |
| Eⱼ | `Extra.alt h z j`, the abstraction of `Extra.turnAt h z j f` |
| Dⱼᵏ(x), Eⱼᵏ(x) | `application` of the respective operator, related by `powers` to `Shifted.it` and `Extra.loop` |

For the raw call expand `Cloak.go`, `wait` and `job` at false. The selected field is the constant z and the old child is l l w. Thus `run` is Q Q as displayed in the [preceding definition](../../notes/moves28/moving-depth.md). The open-application β steps are `Shifted.ringOpen` and `Extra.altOpen`. The bridge does not identify E with D in open syntax. The theorem `initial` uses D on both sides and requires the extra law. The theorem `exposed` uses E on both sides and needs no such law. The only translation between them asserted here is `Extra.altClosed` on closed arguments.

The source is a targeted Lean experiment. No proof of a total finite count, no classification and no full-library build are claimed.
