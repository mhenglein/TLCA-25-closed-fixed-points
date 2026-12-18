# Review of retained arguments

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828921318) · [Proof](../notes/retained-arguments.md) · [Correction to the operand premise](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829595961) · [Nonlinear obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829718002) · branch `codex/tlca25-captured-arguments-20261217` in the revision containing this file, after [770dc669](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/770dc6699b3f581a4d141e9ddefe21ebde2818c8/notes/external-arguments.md). Main base b93cc680.

## Scope

The new information over omission is a constraint on **how** a state can be supplied. A positive open test covers the entire late image, even before imposing a finite count. On failure there is an actual closed injection under the open invariance assumption. The new example gives such an injection even with one answer on all closed arguments and one erasure behavior for all closed outputs in every open context. No assumption about the full fixed count is needed to use this example. The proof does not solve [the repeated-hole case](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829692809).

## Challenges

* **Keep the original state patterns.** A reader tried (λq.Ω)(s K). The pattern is erased, as permitted. A production in a surviving parse can occur zero or many times. Its bound heads must be bound below the state head itself. In particular an exterior y in (λy.s (y K))(λx.x) is not a required local head inside the pattern. This example does not test stability of an internal λv.v □.
* **Read every matching prefix.** The two requests s K and s K I overlap on a spine. Parse once, as either the long field or the shorter one with an extra argument. In the list of actual inputs there are separate occurrences. No equality, simultaneous replacement at nested roots, common origin of matches, or recovery of the coefficient is required.
* **Use rigidity on the input side.** If T(c) = λt.c(t K I) receives Ω it has the field Ω K I. Rigidity for an argument now assigned to t would be false. At the output on fresh s this term is entirely ordinary, even if no s survives. The recording uses two lists and a direct-reading equation, including after changes inside computed visible fields. It never classifies Ω as a required state head. In the nested test of §2 the input really consumes a binder.
* **Choose any fixed tuple.** At B(Y)=λs.Y s the expression Lₚ(Z)=Z suffices. A solution discarding everything gives a row in T whatever the fields, although a positive power on free Y can still contain an unprotected s. The proof uses the specified self-application and the convergence of finite reductions to its waves. It reads the full p parameter, including any copies in Lₚ and its exposed bodies. Replacing only the outer guard would be insufficient.
* **Clean syntax by matching all equal subterms.** Taking t = W u makes this invalid. The designated marks carry their own histories. A nested opposite mark cannot leave a label through its right edge as the operator of a guard. A label changed by a replacement is still an allowed argument of the protected eraser. The replay needs no arbitrary backwards alignment of residuals.
* **Require the full field before the first call.** This was too strong in the initial formulation of the single-input test. Y s with s free need not contain e₁(s) before consumption. The test and the example now require the smaller endpoint only after the first application is absorbed. Internal reductions of Y and of the operand before that point are permitted. After consumption the saved input may be larger than the endpoint. Induct on the size of the actual endpoint, and only at the right edge presenting the required field.
* **Use a closed classifier on open payloads.** A reader requested a direct proof here. Closed agreement uses the list's links. Survival of an open payload follows separately by replacing the entire application of its local head by a fresh letter in the actual generator syntax. Complete forest advances retain it. We need no reflection part of the list theorem. A different classifier realizing the same closed equivalence need not work.
* **Use independent choices in a repeated hole.** Two identical calls in the visible reading can have different hidden operands. For the product of F with itself one can exclude the proposed lifting identity even at one closed choice of p as soon as F needs its input. This failure is independent of the availability of an injection by other methods.

## Reproduction

Python 3.12.5 and Lean 4.33.1 from the repository root.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/retained_check.py | diff -u results/captured-arguments/retained.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.FiniteSections.Live FrontierResearch.Order FrontierResearch.OpenLabels.Fill
python3.12 -B ../experiments/captured-arguments/retained_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

[Finite test](../experiments/captured-arguments/retained_check.py) · [output](../results/captured-arguments/retained.json). It enumerates 3,822 terms of size at most seven with three free letters and all in-scope binder indices. It checks two thresholds from 0 to 2, with 18,657 tests of the equality criterion on normal inputs and 7,093 one-step preservation checks. For 48 other starts the independent parser traverses 272 states and 412 edges in total. The two computations at free variables in the nested example give matching literal normal forms of sizes 33 and 75. The finite forest control uses the ends I and K, not a compiler enumerating every term. It checks the bare input in the first three expanded open powers through five further steps each, with 6,811 states, 23,342 steps and separately 12 full developments. It also tests 13 endpoints in the analysis of λv.U v. A timeout is not used as evidence.

[Lean stdin](../experiments/captured-arguments/retained_lean.py) · 39 axiom reports, at most propext and Quot.sound.

* `Sat` checks minimum arities under all binders, separately for each free variable. `exactTest` proves the two-way substitution criterion by pure β. `project` and `freshHit` reflect this criterion through the library's arbitrary closed zero fillings when replaced names have threshold zero.
* `Took` factors the first argument through an actual abstraction reduct and substitution. `Link` relates both terms with separate saved arguments. `Link.follow` and `Link.path` track the relation through all parallel or finite reductions under the no-binder hypothesis after consumption.
* `smaller`, `transfer` and `oneHit` test the endpoint induction. The semantic hypothesis `Carries` asks for a smaller reduct of the padded argument inheriting all thresholds, even when the outside stack varies. The literal proper right edge of §5 suffices. `concrete` and `actualHit` prove the transfer for λs.Ω (eᵣ(s)) (D s) with arbitrary closed D and arbitrary r, without a premise about that operator's reducts.
* The general pattern grammar, transport, choice of fixed tuple, stages of the wait, injection, application to J and the nonlinear control are ordinary mathematics. No permanent formal module or paper added.

SHA-256 hashes follow.

```text
1dd478899b5b1ed6e83d3e8d0d74ede4dc236004c636831a562be9df0e8d786d  retained_check.py
fcf67678b36073bad6091ce96c7cd1d42eb749e8ddd49a6e3f671be3b92f1ac5  retained_lean.py
b90530b29af2dbd384fdfa0e7e164bd9c323db32208e01a145d2c416a380d100  retained.json
```
