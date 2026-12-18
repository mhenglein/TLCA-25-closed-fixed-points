# Checks on controller substitution

18 December 2026 · [Note](../notes/protected-evaluations.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7826748147) · base 3e5b7d589d99328ae887fc8c11806dee3bb0ab45, branch `codex/tlca-25-20261214`

## What is counted

Before installation only z may occur free in a submitted solution. Equality (1) is open. The promise after installation is existential over all such terms and uses β-classes. The construction counts these classes exactly and gives a closed injection outside them. The injection is verified after installation with the actual same generators and arbitrary closed arguments. In particular an internal rebuilding of the controller cannot be excluded as an unusual spelling of an ordinary choice. In §6 the price to the actual spelling matters. The simultaneous price condition is necessary at finite count, with no assertion that it is sufficient.

## Adversarial readings

* One independent checker tested controller recovery, the four-level root inference, the infinite set of codes and marked separation. It is essential to read the generator at a full stop at free t. In the decision compare also with the infinite right spine. An infinite preliminary search for completion of a single node would be unsound. The checker found the three-level counterexample in §3 for every closed normal Z, including the case where the head variable in Z has no operands.
* A second checker tested the descent after installation, the comparison of two carried inputs and the two-controller extension. Its reading supplies the truncation at a generation beyond all the marked work, including the case in which a mark survives only inside the arbitrary last argument. In §6 a dummy phase with no dummy left takes Dₙ, not I. The three leading binders then distinguish its operator from both exterior generators. This correction is incorporated. The raw minimum first bounds L. The input for the two simultaneous failures must then be chosen at L.
* A third checker tested the attempted history criterion on repeated projections. The binary expansion of §7 already has exponentially many copies within a single class of binder histories under the equations being tried. A further proposal to trivialize a larger history quotient with unused probes was not needed or relied upon. No collision of that quotient has been promoted to a contraction at a specified program.
* Other failed routes included charging only the programs seen in the submitted proof, reading the controller out of the last operand alone, and requiring a fresh state at every shift. The [moving-stage example](../notes/earlier-releases.md) invalidates the first. A code that ignores its last operand motivates the inspected rival. A uniform reduction on a variable survives later substitutions, so a release cannot simply expire at a later instance. Pending applications outside a self-application also permit work inside it. The count result is a reason to abandon the general coverage claim for open controllers.

The cited field, history, box and weak head arguments are used as ordinary mathematical dependencies. They have not all been formalized. These readings are directed checks, not a certification of the entire previous development.

## Reproduction

Python 3.12.4, no random inputs. Run from the root.

```sh
python3.12 -B experiments/protected-evaluations/trace.py | diff -u results/protected-evaluations/check.json -
```

The [script](../experiments/protected-evaluations/trace.py) checks masks by two computations, capture-checking substitution and a separate environment machine. The 789 single cuts use the actual D and tested Church encodings with one, two or three E prefixes for the small field λa.a k x. For each prefix exactly one cut lets three levels pass and none passes four. The masking and filling example uses Z = I. A first attempt addressed the wrong argument in the syntactic repair. The path now selects the operand of r r beneath q and k. The rival uses the corresponding small field with the controller built in. The tests include divergent arguments and dummy lengths 2, 5 and 12. Separately the exact normal six- and four-argument list generators with the ten layers are used for a front/back link at zero, at a variable and three normal fillings. These are bounded controls. They do not run a self-referential enumerator or search all fixed points.

With pinned Lean 4.33.1 and LEAN_NUM_THREADS=1 run

```sh
cd formal
python3.12 -B ../experiments/protected-evaluations/trace.py --stdin | lake env lean --stdin
```

The generated source reuses the compiler tests in [Nested cuts](../experiments/nested-cuts/trace.py). The initial simplification of the nested binders needed the renaming rule. With that correction the check passes without warnings. `ReturnChecks.expose` proves the forward β reduction of D D (data with n+1 prefixes) k for every n, closed operator and closed k. `closedField` specializes it to a closed operator ignoring k. Their reported dependencies are propext and Quot.sound. `prices` checks the final contradiction in §6 under the two transport bounds, additionally using Classical.choice. No count or reflection result is asserted to be kernel checked.

SHA-256 of the script and [bounded output](../results/protected-evaluations/check.json) respectively

```
9b1072709e5047b4074d23c39b0c0e53b81b71410786cac43d1bfbab0115c549
31f52b0364f68528ee001c5121757ea95c5aff5de12216d337b86cf28f4f12ca
```

**Remaining gap.** An actual fixedness proof can reconstruct a controller inside a closed traversal. Neither its open generalization nor its easy comparison to any generalized answer is guaranteed. The unrestricted question is open.
