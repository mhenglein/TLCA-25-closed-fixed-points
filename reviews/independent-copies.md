# Review of independent copies

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7794995351) · [Argument](../notes/independent-copies.md) · base `be66588e68435ae925d847e00b94f36b01a93ab1`

These are ordinary proofs about the [earlier unthreaded operator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#95-replacing-leaves-independently). They use the list implementation and the full tree property there. The application to a third class uses the earlier implications of §95. They establish neither an upper bound for that operator nor a third class. [TLCA 25](../research/problem.md) remains open.

## Checks of the hypotheses

* Two independent readings checked the depth formula, including the replay of the receiver on a fresh argument. To use a complete witness at a smaller depth one retains every old wrapper, with all surrounding names free. Replaying from Ω is safe because Ω can never supply a binder and its self-loop may be omitted. At a first hit replacing the label by Ω actually prevents completion at that level. No distinctness of the fixed points enters.
* Recursive insertions must avoid capture. For example intentional capture of x in (λx.⟨L₀(x),L₁(S)⟩) S gives full depth despite d(x)=0 on the free input. In §2 the default proofs must be independent or carry their own guarded justification.
* A visible use and a discarded use at one endpoint, as in [the older test](../notes/masked-returns.md#5-why-two-stages-of-substitution-change-the-test), give no conflict at later endpoints. A permanently stored but wholly ignored register, as in [the other control](../notes/opaque-key.md), allows masking at its root. Here the register actually supplies a selector result on each turn. Sharing the field binder alone would still permit an independent mark on its application. The shared constructor instead returns a pair, and that **pair** is used. The f and g generator arguments are shared because a site occurring only in the operator copy could otherwise have different descendants.
* Independent checks of §§3–4 agreed on the two application stops, the source restriction and the size descent. We specified that the initial identity gates are cleared, and included the root of the read application in the safety check. A covering family can choose different paths from V. Joining each with its own canonical path to U need not identify the resulting readings of U. The proof instead discards disjoint readings, retaining the rest at a common strict subterm. It does not rule out adding a new host.
* The term S is used in the formula by its full tree property. Identification of the example with S uses the open choice rule on the actual syntax with the installed constants held fixed. The demonstration that (3) can relate inequivalent terms uses the older separation result. The proof of (3) does not.

## Reproduction

From the repository root with Python 3.12.4 and Lean 4.33.1 with one thread use

```sh
python3.12 experiments/independent-copies/trace.py | diff - results/independent-copies/check.json
cd formal
python3.12 ../experiments/independent-copies/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/independent-copies/trace.py) uses the normal five- and three-step generators, Scott indices with side selectors and short protected print bodies. The input at P is varied over I, K, Ω and I Ω. The specific printer and its self-reference are unnecessary for these literal contractions. Each step at a redex agrees with the ordinary de Bruijn and named substitutions as well as the ordered history substitution. The [four comparisons](../results/independent-copies/check.json) cover 420 contractions. The 16 selected left field binders differ in origin from the exterior one. The eight on the right have the same origin as the exterior one. Every one of the 196 possible ancestor origins counted across the four right endpoints contributes to a required position on the exterior or the next read. This checks the indicated common endpoint. Arbitrary further reductions, all safe sites and the semantic interpolation test are covered by the ordinary argument.

**Lean question.** Does the coinductive rule remain sound under arbitrary contextual equational reasoning within each step? The generated stdin test uses the library's closed terms and β. `Copies.Eqv` permits β, the chosen equations, symmetry, transitivity and closed application contexts. Abstraction over the placeholder gives general contexts. `Copies.sound` assumes depth-zero truth, β-invariance, the one-level gain in any application context and derivations of R in the closure using guarded equations. Its conclusion gives agreement through every finite threshold for the entire equational closure. Composition of tests uses actual substitution. Dependencies were propext and Quot.sound only. The semantic premises, particularly the gain from the specific installed lists, were not formalized.

SHA-256 of the driver is `c396b585239a6435e26a825afcdb58a4dd73d6acb4e7e6e10411828e5b78235d`. Output SHA-256 is `669e7ac7fca8c76853aba9f76903b34d8e765d4656ae1eff9302c6eed9708fb9`.

**Next test.** A general negative printer would need enough changing hosts to exclude every third class. The guarded closure is a sufficient rule. Its completeness has no proof here.
