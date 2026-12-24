# Review of the finite class at the tagged centre

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832336015) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832382158) · [Growth test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7832679530) · [Argument](../notes/passive-fibres.md). Branch `codex/tlca25-captured-arguments-20261217`, main base b93cc680, following [422be29f](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/422be29f5877abeb3ddee18ab27b21003665aed1).

## Limits and failed arguments

1. The [earlier count](../notes/repeated-arguments.md#7-an-exact-count-inside-a-quotient-class) excluded the component containing p. An arbitrary proof of periodicity, even one with a good forward price, does not describe the residual syntax in its subject after changing a zero. We give up the general rate guarantee and specify which programs release. The result applies to **all** β histories in this component. It leaves infinitely many other fixed classes outside. In particular a two-member class at the tagged centre, even with the displayed uniform laws, does not settle TLCA 25.
2. A nonbinder reduct of a term with an initial operand admitting a binder need not still have such an operand. The check is on every **weak-head stop** before the binder. On the right Rₖ changes its last argument from I to its own recursive call. Exact weak-head factorization and confluence suffice even for unfinished comparisons. On the left, the two-delay driver pays the compulsory cost before its last zero can disappear. The crude price against Θ F is three steps to the inlined outer layer, including the application of F. A review raised the possibility of retaining a price from the old rate argument. The comparisons here use only the explicit binder preparations in §3. They use neither a certificate on an arbitrary subject q nor its price. The Scott loops finish before the binder, with a fixed number of assembly rounds afterward.
3. Open comparison cannot be inferred just from agreement at a closed field. For example let u be a fixed point of λx.x x. Then λv.u = λv.u u while λv.z and λv.z z differ at free z. The old slot in §4 has an independent proof of single occurrence and coincidence in the common finished forest. That proof allows open replay. Arbitrary copying within an altered field or a different application supplying a binder would break a direct argument by occurrence counts.
4. There is no one age invariant on arbitrary histories. Use one prescribed cofinal continuation with an age at each subterm described in §4. The resulting edits may differ at copies of one original occurrence. Neither the cofinal continuation nor the tests restore a common origin after a join. At Θ F the already exposed layers and the stored abstraction must all be tested. A rotating seed requires access to each of d+1 independent bodies, including copies that will later be repeated. The address restriction controls the arity of a **decoded** child. This is why (3) starts at p or a listed name, not at an arbitrary spelling of one of those classes.
5. A naive linear price bound counts a stored operator only when it is first used. The lower example prepares that operator in advance, in the **same** rounds in which the enclosing tower is being exposed. A switch between two printed ends gives a second old position, by two different forward paths. No cancelled history or backwards projection is needed. Duplicating a whole edited tower would give many edits and would miss the one-edit lower result. Independent review prompted two clarifications. The orphan is a packet and never a starting release. Iteration uses each unedited result, with just the chosen occurrence distinguished.
6. In §6, fixed representatives can be selected against a **finite** list of possible B values. Searching for β-inequality would be invalid. The argument does not exclude a classifier promised only on fixed points. The remaining problem is how to obtain additional **stationary** solutions from variation across the complete histories.

## Reproduction

Using Python 3.12.5 and Lean 4.33.1 from the repository root, run

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/fibres_check.py | diff -u results/captured-arguments/fibres.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Directed.Project FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/fibres_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [de Bruijn tests](../experiments/captured-arguments/fibres_check.py) use interned syntax with counts on the full unfolded tree. See [the recorded output](../results/captured-arguments/fibres.json).

* Nine Scott loop examples up to arity 40 give the required rotating applications. The two parallel rounds produce the literal bodies. Distinguishing the stored copies gives 117 visits, checking the order. Eighteen delayed examples use an identity or a divergent label. There are 270 checks of pending operands and 54 after restart. The longest sample to the packet binder takes 733 head steps. The binder calculations use a small guarded template in place of the universal interpreter and list.
* A finite self-referential printer checks the two forward paths, old and new field multiplicities, and the two endpoints at the private leaf. This positive control uses direct self-application, with no claim of normality of the whole printer or reflection of its kernel. The one-hole calculation then checks the exact before and after terms of §5, using the general tower identity tested separately in Lean. At price 98 the expanded syntax has 699,733,893,933,209 nodes. The depth column gives the recurrence **conditional on the kernel and injection argument**. It is not a search for arbitrary predecessors in β.

The [Lean stdin checks](../experiments/captured-arguments/fibres_lean.py) give 23 axiom reports using at most propext, Classical.choice and Quot.sound.

* `syncMany`, `step`, `unfold` and `stack` prove (7) for actual parallel reduction on every one-variable template. `one` and `single` transfer one edit through literal single-occurrence substitution under binders. Given the two paths and edit rules of `Switch` and the base witness, `gain`, `grow` and `quadratic` prove the increasing depth and linear price for any number of iterations. `boundary` proves the exact cutoff under β-injectivity.
* `finalSlot` and `compelled` derive the early exclusion from hypotheses on the two sets of stops. `read` and `sharedSlot` check recovery of both fields and the whole open equality given exterior replay to one shared address. They do not infer that address from equality of closed terms.
* `History` assumes the decomposition into at most h+H+1 successive tests, the two alternatives in (5), and return to the list when every test passes openly. `traverse`, `bound`, `calcLimit` and `top` derive the general bound from those hypotheses. The construction, its cofinality and meeting proofs, and the validation of these hypotheses remain ordinary mathematics.

SHA-256 in the order of the commands and output

```text
89505751b915a63efa9abcdd9bd1953b67edabcae67039fce26af0d5b184acf5  fibres_check.py
518906c9ba3c20497079f002515c904c0d7a1539095c0f95720b27f6db8e5344  fibres_lean.py
36acf79bbae0ed312962d2d9393ef3d36c59705e8f1ed4c639f0dc380c9f84eb  fibres.json
```
