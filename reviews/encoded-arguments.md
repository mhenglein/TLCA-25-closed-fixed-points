# Review of the reconstruction record

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843214728) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843286191) · [Finite record](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843325956) · [Hidden example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843395633) · [Extra wrapper and endpoint test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843625178) · [Proof](../notes/encoded-arguments.md). Branch `codex/tlca25-captured-arguments-20261217`, main b93cc680, after the [transfer test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3fafcf480c8c569188409651dd88f391d109b264/notes/threaded-arguments.md).

## Which equality is being tested?

The record answers a question about the existence of a family satisfying a particular **open** decoder law. It does not classify β-equality of codes or β-equality of fixed points. For example take D=λz.z K and Eₜ=λf k.k f t. Then D (Eₜ f) a = f a, and t never appears in a reply. Yet the effective second term recovers t by applying it to I then J. This works at t=I and t=Ω and indeed at every closed t. Varying t is exactly an interpolation. For an arbitrary operator, if the fixed answers still differ at those two settings the infinite sequence argument applies. For the special choice of classifier in §3 the corresponding tuples have a list link, so the fixed answers agree.

The question of classifying the solution by its observations alone would also have a negative answer. The fixed S terms have empty root-active observations for all payloads, even though β-equality detects their payloads exactly. The operator already has a global injection, including in the case of just two reconstructed answers.

## Attempts to break the proof

1. **Raw stack events.** Replacing I by (λq.I) Ω changes the temporary stack history. A reader objected that a transcript preserving it could not be β-invariant. Agreed. The record reads only open replies and full addresses. For a fixed record the current scope, stack and lookup owner are determined at the interface by replay from the two named roots. All copies use the subtrees in their **own** environments. No alignment of incoming pushes through a β-conversion is required. In particular the [five-step example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly) can change such an owner in the internal open calculation.
2. **An Ω probe might just diverge.** The only Ω substitution in necessity is for the parameter of an everywhere legal family. The required result at that input is the open term f a in normal form. The record is finite and cannot reach the marked parameter as operator, irrespective of subsequent copies. The proof uses the actual finite head path with Ω, not an observational test comparing two divergent terms.
3. **η and repeated requests.** Raw codes can differ from (2). Effective choices receive a fresh full test of their own. Formula (2) is justified by the shape of operations which receive the arguments, including the actual abstraction passed to E, with no general η-law. In the repeated-use control, E calls the same identity supplied by D twice. Both occurrences need the same open subtree but the two arguments differ. Replaying just a set of replies without scopes and successive environments would not specify the test.
4. **Termination on invalid candidates.** A reader gave D=λz a.z z a, E=λf x.x x. Both are normal and the composite applied to f,a loops. This rules out normalizing the composite in the decision test. Section 2 specifies separate normalization of the two wrappers and a **length-bounded** run of the resulting request machine. Here it would revisit an address until rejected. In the other direction validity of the interpolant to the default filling is proved directly, before invoking necessity after wrapping.
5. **Extra setup choices.** The literal graph has five nonground components, each with two sites. The setup contractions have no survivors and use (1) with arbitrary substitutions. They can cancel even if the other codes are nonnormal, by congruence and the open equation. Grounding T uses the separate original field, so a computation under C cannot leave new choices. A different proof that first used C could have different components.
6. **How the list computes.** Several objections require an internal test returning the number of a record on the given terms. Such a program has not been assumed. It is sufficient to **enumerate links externally on codes**, then compute the output terms from a natural index using λ-definable operations. The proof needs both directions of the kernel in [C021](../research/claims/C021.md). Its generators E,s,d,t₀ can be arbitrary closed terms. The β-steps in a connectivity path never allow unrelated tuples to change records. A raw classifier that inspects the syntax of an unquoted argument would be a different assertion.
7. **Mixed endpoints.** The initial proposal did not explain how to compare a still pending recursive call to an exposed output, including inner reductions below the pending binders. The extra P marks the pending last operand by a single-field tuple. The exact-endpoint check below covers the two-arm comparison, including mismatched T,U. In particular it does not rely on knowing the origins of inputs to general joins.

## Checks

From the branch root, Python 3.12 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/encoded_check.py | diff -u results/captured-arguments/encoded.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.Stages
python3.12 -B ../experiments/captured-arguments/encoded_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python test](../experiments/captured-arguments/encoded_check.py) uses [literal substitution with inverse words](../experiments/captured-arguments/directed_check.py) for the contractions, taking the last origin of each surviving site. It unites the two sites of every redex and all corresponding final sites. C is I, Ω or λc.c c Ω. Of 80, 84 and 87 sites it finds 70, 74 and 77 ground respectively. Both paths have the claimed 19 and 15 steps. Independently translating all five components with three choices each at C=I gives 243 replays, each reaching the required expression in 24 to 64 steps. The open interpreter checks 12 distinct records at arity one, two different unrequested holes each, open interpolation and four closed fillings, reconstruction from the tree and a further case with two repeated requests. The caps of 500 weak head steps per exposure, 500 interface dispatches and 400 setup or joint call steps per stage are for these fixed controls only. The test halts with an assertion failure on exhaustion. It does not implement the infinite list or enumerate every term. See [results](../results/captured-arguments/encoded.json).

The [Lean test](../experiments/captured-arguments/encoded_lean.py) asks if a join can lose track of the payload, especially through inner reductions before the last application. With arbitrary closed terms, `fixed` and `hidden` cover S, `rootActive` covers the operator, `operatorInjective` and `injective` recover β-equality even at different T,U and `kernel` gives the equivalence for the same T. All six reports use only propext and Quot.sound. The record test, decidability, program enumeration, component count and general fixed-point implications remain ordinary proofs.

**Boundary.** Freeze the attempt to prove infinitude inside one proof by counting all changes to its active components. The example realizes an arbitrary c.e. quotient there. The [new question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7843884795) allows all programs through the resulting solutions, independent of the chosen proof.

SHA-256

```text
b51e6dc29124a4ef196a8361a480aab237a05dd7724abdb65d6b397f01c536b6  encoded_check.py
77030129a222d613a6adf25382785043be403f4fc06edbba5066081a74d382bb  encoded_lean.py
4444eb9cf381b97356f3b0741d8bcebd20e465ef8f064f966663381cd8c87c20  encoded.json
```
