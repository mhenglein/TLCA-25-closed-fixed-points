# Review of the isolated observation

28 December 2026 · [Proof](../../notes/moves28/isolation.md) · [Input](../../notes/moves28/Bare12.md) · [Replay](../../notes/moves28/isolation-replay.md) · [Controls](../../notes/moves28/isolation-limits.md)

## Readback

Bare11, SHA-256 `9ae3a4d6daf4412e6287c181c130df2ef8ed8abe7ddadfb6e97de569eef5681c`, was independently inspected and replayed. [Record](../../results/moves28/isolation/BareCheck-archive.json). The combined Bare12 input adds [the open-body argument](../../results/moves28/isolation/Abstraction-archive.json) and has SHA-256 `ce6293d3430dfc4a4b50a9de1f1f5d81643464199ee3030578e991d3c5c93434`. Both versions pass strict Lean and independent object replay. No admitted proof occurs in either successful input.

1. In `hit`, the closed substitution is lifted to a term with the original free name. The entire result of an application at a substituted head may be masked. `Mask.pullRed` handles precisely this case. A β-convertible spelling of an arbitrary target could have more reducts than Z. Here the right reduction starts at literal Z.
2. In `isolated`, the two observations need not be distinct. The single reading used to exclude a z-headed tail must start with a literal Ω on two or more arguments, and its output must be periodic. The displayed `abstractHit` transfers this to arbitrary open bodies. The earlier more restrictive informal interpretation in UntypedBare is superseded.
3. In `stop`, the existence of a protected packet is not an assumption about all possible fixed points. It comes from the particular term C(F,t). Retention is obtained from the separate liveness hypothesis using `Tag.needs`. The two sides of `callTest` use the same H and F, and the forward direction works even when no varying observation is assumed.
4. `omitted` requires the specified twice-deep hit and failure at **all** finite open powers. `separated` invokes the imported collision theorem with different indices and variation at every depth. Its conclusion separates actual fixed points, even when the supplied X was merely periodic. In `hidden` the hypothesis is checked explicitly at Ω by a test at Ω I I.

The specialization and guard lemmas used for the syntactic obstruction print at most propext and Quot.sound. The existence and separation arguments can also use Classical.choice. No classifier, arity oracle or word-problem decision is assumed. The formal theorem does not prove that an appropriate observer exists for every pair of inequivalent points. Q001 remains open.
