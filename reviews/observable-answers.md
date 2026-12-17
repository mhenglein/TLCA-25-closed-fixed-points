# Review of encoded answers

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797390416) · [Note](../notes/observable-answers.md) · base `8843adc19f2b749f86dee64fb1eccc0d12ba402e`

## What needed checking

* Is the copied front observed before or after substitution? The terminal may be under its binders. The nine local names of U must be instantiated, in particular the five front names. The reading uses I for these five even if the next actual head contraction would use a different packet or another front. It is the **first operand** in the stage that we read. This operand stays literal through the complete blocks. Reading the leading operator instead fails as soon as one block finishes.
* The step from one collision to paths needs the test on open terms. The initial normal-code version passed an independent check of the seven-binder cut and union of masks. A second check on the version with a changing packet identified a qualification in the restricted variant. A mask can leave a tag content referring to the tag binder, even if the original argument was closed. Allow that name in the hole, then specialize it in the decoder. The terminal application still has a rigid head and the two tag arities stay different.
* The proof about theories carries the update and the extra name through the **same open path** at each generating replacement. An arbitrary theory on closed terms need not permit an observer of a hidden argument. Neither extensionality nor a general projection from P is assumed. At an arbitrary history the program reads a predecessor. Only with a common return do we use the input itself to obtain a predecessor by a fixed power.
* Reading from J(v) as a variable is stricter than having access to v. A first approach used a syntax allowing head computations with protected copied operand and no restrictions on the other arguments. This rules out a format change, but need not give a decoder on the labels. In §5 track the derivation of the actual **argument** supplied to an applied label. At a whole-stage match the exterior also contains the private v. The strengthened induction permits it outside the terminal. Independent review confirmed that it never enters any required terminal data.
* The [proposed uniform bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797626235) on an infinite table was false. A common depth in (7) leaves a further comparison for each row. The [countdown counterexample](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797671061) uses the unwrapped operator and after any n steps still needs different normal forms on rows n and n+1. The transfer, theory proof and two finite conclusions have been rechecked. They take a maximum along a finite chain or over finitely many rows only. Neither counterexample requires a choice of representative for any unseen class.

## Reproduction

From the root use Python 3.12.4 and Lean 4.33.1 on one thread.

```sh
python3.12 experiments/observable-answers/trace.py | diff - results/observable-answers/check.json
cd formal
python3.12 ../experiments/observable-answers/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/observable-answers/trace.py) uses all 27 self-maps of three elements. Each element is represented by a three-way selector. It checks the exact exposed form, a complete block and two successive updates at the copied receiver. For each ordered pair it compares equality of actual expanded syntax at depths zero through two with an independent walk on ordered pairs until equality or repetition. Of 243 cases there are 81, 54 and 24 first meetings respectively. In 42 more cases the two orbits intersect but never at the same time. The other 42 have disjoint orbits. Four additional exposures include a raw redex and a divergent update or packet. The [counts](../results/observable-answers/check.json) include 2,235 contractions replayed by independent named and de Bruijn substitutions. The comparison of syntax does not establish nonconversion. That direction is the argument of §2.

**Lean question.** Does a single decoded path with equality at a row-dependent later time suffice to prove the exact finite-table equivalence, including existence of an ordinary closed program? `Answers.finiteTable` assumes the readout property `Reads` and the one-step equation between closed programs C, D and G. It synchronizes the row-dependent bounds, builds the two closed programs using `liftMap` and verifies their actions for any finite list of input-output pairs. This direction also works when the list is empty. The test uses [the project's iterates](../formal/FrontierResearch/Injective.lean) and reports only `propext` and `Quot.sound`. No new axiom. Establishing the readout hypotheses in the two applications, the path analysis and the fixed-point counts are ordinary proofs.

Driver SHA-256 is `8c547e807a4723b3f5f29a3fc42388b46b7c2093825fbc1a63ddcf6ae6879bce`. Output SHA-256 is `7f6fc5877f29d6362de8a855f944afd63e2eb2050e4e0b51925d5dcaa673f8c4`.

**Next test.** Can substitution of a state update which itself uses the encoder realize an actual finite count? Equality (1) is only a kernel statement. One still has to build all intended solutions, prove their separation and control arbitrary closed fixed inputs.
