# Review of the recursive printer

29 December 2026 · [Proof](../../notes/moves28/inner.md) · [Lean fragment](../../notes/moves28/Glove8.md) · [Controls](../../notes/moves28/inner-limits.md) · [Replay](../../notes/moves28/inner-replay.md)

[Independent replay and readback](../../results/moves28/inner/GloveAudit-archive.json) of the combined input, SHA-256 `eb014f36dc985b24e6b59fd30d95df87ad84e32e4706cc61a6e1555848418389`, passed. The predicate `Admits` sets out the exact conjunction and `realised` discharges its existential quantifier.

1. `Full` asks for coverage of all closed terms by values up to β. It requires no effective choice of canonical representative. The proof of `hasCodes` combines the finite-tree decoder with the interpreter. The fixedness and no-collision results are also checked separately without this assumption.
2. The printer is the literal application of `setter` to itself. `makeLiteral` covers both printed endpoints without presupposing that every argument is a numeral. It uses head factorization twice and a target λ. The new name under each binder is accounted for by substitution and renaming lemmas.
3. `dropOuter` and `dropInner` retain the opposite print case. `smallerBase` permits the identity of the opponent to change. In `escape` a literal can reset the right side to an ordinary supplier only. A left delayed term survives the descent. These facts explain why the quantifiers in the decreasing arguments are necessary.
4. `normalProgram` and `altProgram` are individual closed terms. The latter is fixed-valued on every closed input and reflects β equality. Its image misses both proposed answers. The proof of `total` uses distinct normal witnesses and does not rely on classifying all solutions. Countability supplies the upper bound.
5. The existential theorem reports propext and Quot.sound. The unrelated `innerList` in the previous source also reports Classical.choice. No admitted theorem or η extension enters the final result.

The use of an exact kernel after the collapse does not assume it before installation. This example resolves the proposed coverage shortcut. The full fixed-point problem is still open.
