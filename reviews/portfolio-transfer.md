# Review of the representation by application

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7846781249) · [Argument](../notes/portfolio-transfer.md) · branch `codex/tlca-25-20261214` from `0693f5e07518b3c077593c9e3d09a881e6875cd8`

**Status.** Ordinary proofs. The two equations and the count in the represented algebra are exact. Every proposed word has infinitely many other fixed points. The reverse obstruction requires a translation. It does not apply to a mere finite partition of fixed classes.

## What was checked

* The first test with multiplication as an external program repeats [A115](../notes/represented-actions.md#2-checking-all-comparisons). Its descent needs literal exposure of the tags, including at unfinished programs. No assertion is made for arbitrary enumerators convertible to the same tags. The new steps are strict descent through T and a comparison under a binder at a fresh variable, using the unique old occurrence in the actual list.
* An independent reader confirmed the argument for arbitrary valid decoder spellings and pointed out a pending case in an earlier version with W W d[U] in comparisons. A tag can equal d[U]. The proof now uses the **literal exposed binder** for E throughout, including in all prints. It incorporates the reader's update by H, so even the period test uses real terms. A final reader of §§1–6 checked the cited A115 and C021 hypotheses, and requested explicit coverage of a zero-edge comparison. Identical suffixes supply that join directly.
* The earlier input in §3 is the [two-coordinate calculation](../notes/fixed-portfolios.md#two-coordinates-give-an-enumerable-theory). The word and injection conclusions without internal combinators can alternatively use M = ℕ. Take f = n and g = n+1 as row indices, with f acting by fixing 0 through n−1 and adding one thereafter, g acting by its square, and every other row acting by identity. Row indices and operands are independent.
* Another reader checked the one-hit implication at a fixed input. The written version specializes f to I. Literal h requires the separate permanent-operand proof. The map p in §4 runs in the opposite direction from the embedding in §1.
* The zero argument was reviewed independently. Simple arity counting was unsafe for a zero generating indefinitely many arguments. Induction using Z Z and Z B avoids it. A separate reviewer of §6 observed that G and Q alone rule out zero arguments at the exposed z. The two applications in (7) suffice without assuming η or general open completeness.
* Searches on embeddings, term models of λβ and applicative and combinatory algebras were inconclusive on priority. No novelty claim is made.

## Reproduction

With Python 3.12.4 at the root, then the pinned Lean 4.33.1 on PATH with one thread

```sh
python3.12 -B experiments/portfolio-transfer/replay.py
cd formal
python3.12 -B ../experiments/portfolio-transfer/replay.py --stdin | lake env lean --stdin
```

[Replay](../experiments/portfolio-transfer/replay.py) has SHA-256 `63cee673993957fc8bb3b2b26c80b0be3d9f17ea79aa0c0382008fd01040a870`.

```
{"heads": 43, "noncommuting": 15666, "paths": [[0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1], [0, 0, 1, 1, 0, 0, 1, 0, 1]], "trees": 3873, "word_pairs": 15876}
'Transfer.periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Finite controls PASS.** No randomness. The 43 head steps use [two substitution implementations](../experiments/regular-separation/probe.py#L82). The tests use C021's generators with the constant printer from [Fixed guesses](../experiments/fixed-portfolios/trace.py). They check (1) and the seed before reducing H t at H = I. They trace the unique x in C(Ω,x) through front and terminal expansions. For Z = (λx.x x (x x))(λx.x x (x x)), a step gives Z Z. All-U then identifies every word. On three variables through five leaves, switching one at a time distinguishes all trees with the single simplification Z Z ↦ Z. Finally the word calculation checks all pairs of nonempty binary words through length six and powers 1 through 3. The controls neither run the full enumeration nor decide β-inequality by a search bound.

**Focused Lean stdin PASS.** Does lifting an input variable through a chain and specializing the common letters suffice for the C012 conclusion? `Transfer.fork` uses inert substitution. `Transfer.two` specializes the letters to identity and invokes `Probes.noClosedAxes`. `Transfer.dichotomy` takes the β-stable hit predicate p, a choice r of expressions, exact translation of hits on binary templates and the unbounded visits. It invokes `Probes.solFixed` and `Probes.axes` to derive an infinite family or eventual membership for every input. `Transfer.periodic` specializes to periodic X with p(X) and r(X) literally the distinguished variable. Lean does not supply the translation or verify the embedding, the two-coordinate result, the literal variant or the application tests here.

**Next test.** For the graph of all closed terms, impose the return equations on the same congruence used by the printer. Test separation on a pair of names that can themselves admit all initial binders. There is no reason to assume adding returns conservatively preserves the original congruence.
