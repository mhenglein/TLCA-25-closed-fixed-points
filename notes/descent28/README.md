# Fixedness certificates and two commands

28 December 2026 · S28 · [plan](plan.md) · [Q001](../../research/questions/Q001.md) · [review and corrections](../../reviews/descent28/README.md) · [source claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8144131104) · [revised test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8144678716)

**Open.** We can collapse the designated duplicate readers and account for **every** fixed value of a modified program, at the risk of also merging the two answers. A simpler related construction gives two specified commands in one operation. Separating the two outputs in this program would give the complete spectrum of positive finite counts and countable infinity by [C027](../../research/claims/C027.md) and [C001](../../research/claims/C001.md). Our tests do not establish separation.

| Question | Result | Evidence |
| --- | --- | --- |
| Can successful waits coincide while both retain their distinct indices? | No, for a revised dispatcher. This is a local fact about actual reducts. Its use does not bound the proof cost of comparing the decoded inputs. | [Wait review](../../reviews/descent28/waits.md), [Dispatch](Dispatch.md), [Pending](Pending.md) |
| Could complete histories alone force separation? | No, even the action and all-output hypotheses of the abstract path test admit a merger. | [Model](Model.md) |
| What if extra links are allowed only after a proof of fixedness? | Every unintended equality of represented labels lies over a fixed value. With an injective represented action and stationary targets the exact preimage rule survives, even before proving label separation. A total policy on proof records into the two designated labels accounts for every fixed point. | [Ordinary construction](selective.md) and [Pull](Pull.md) |
| Can two such rows live in one binary operator? | The two fixed sets are exactly {A,B} and {B}, **allowing A = B**. Every other row has infinitely many fixed points. Every row is injective. The only possible distinct inputs to the binary operation with equal outputs are (A,B) and (B,B). | [Construction and proof](two.md) and [Compass](Compass.md) |
| What is the remaining proof obligation? | For the omission rule, any join of A and B contains a smaller comparison of A with an actual payload sent to B by an additional A-row trial. This statement measures the literal decoded expression. We have no bound in terms of just its original fixedness proof. | [Detailed test](two.md#5-a-smaller-witness-for-a-mistaken-assignment) and [policy falsifier](../../reviews/descent28/duplicate.md) |

These results use the actual β calculus on closed untyped terms. The compiler and its use of numerical self-reference are ordinary arguments, as in [A115](../represented-actions.md). The Lean developments test specific implications under displayed hypotheses, including statements about all closed classes. They do not construct the numerical compiler or prove the separation hypothesis. The finite controls below do not sample the infinite installation. The [T3 comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145061249) changes the bottom of an earlier priced list. Its price increase is a warning against assuming descent by transitivity. Neither the old cost model nor a fixed key tester is required for our stated conditional count.

## Reproduction

Input [0a6150e](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0a6150eb4a42a319a9fdc12347564047fb71721c), base [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89). Lean 4.33.1 and Python 3.12.5. Run from the repository root.

```sh
LEAN_NUM_THREADS=4 python3.12 -IB experiments/descent28/replay.py --build
python3.12 -IB experiments/descent28/replay.py --extract Compass
python3.12 -IB experiments/descent28/controls.py
```

[Replay](../../experiments/descent28/replay.py) · [Inputs and transcript checksums](../../results/descent28/checksums.tsv) · [Results](../../results/descent28)

The first command checks 16 outcomes. Eleven Lean checks include five intermediate versions, five final inputs and the [Schedule](Schedule.md) extension of Compass (extract as Index). Each is compiled with warnings as errors on stdin and from a temporary file, with axiom reports and kernel replay. The formal dependencies are built first. Four archived failures reproduce only their diagnostics. Initial needed locally quantified parameters for strong induction. FirstRows needed explicit binder types for Call. FirstModel declared a proof as a definition, rejected by the strict linter. Issue failed on the ordering of literal patterns and a dependent case split. Their logs are not proof evidence. The second command extracts any one named Lean test, including these failures. The remaining outcome is the deterministic [control](../../experiments/descent28/controls.py) run by the third command.

The control checks two paths on actual syntax, four examples of a fixed-point unfolding, and the prescribed words for lengths 0 to 12 with and without merger. It uses [the existing reducer](../../experiments/route-c/beta.py). A path is a tuple of child indices with () for the root. The first attempt asked for the second unfolding at the root of F X₀ and failed. The correct step has path (1,), the argument. To reproduce the error replace `check(((1,), (parse(f), v))` with `check(((), (parse(f), v))` in the input. The test stops at that assertion after both T witnesses.

Finally an independent finite congruence closure tests five input symbols, 25 uninterpreted binary calls on these symbols, and 16 assignments of four A-row proofs. There are two assignments leaving the symbols A,B distinct and 14 merging them. The 10,000 ordered call comparisons agree with the exact formula. This finite, one-layer algebra assumes the listed fixedness equations and closes under the displayed calls. It does not interpret self-reference or entail a probability for the λ problem. No seeds, timeouts or failed searches are used as evidence of inequivalence.
