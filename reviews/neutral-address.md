# Checks on the closed test and changing states

18 December 2026 · [Argument](../notes/neutral-address.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849519629) · [Closed trials](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7849944816) · [Growing argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850089433) · [Rates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850254745) · [Binders](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850354720)

Base 0cd562d32d790c0ddac588ddb12207fd1c5fad7b on `codex/tlca-25-20261214`. These are proof notes with directed independent reviews, bounded controls and four local Lean checks. No full counting or separation theorem was kernel checked.

## Scope of the result

* In §§2–6 a witness is a single term at two arguments, with two **closed** finite proofs. No common proof is required. The exact count uses existence of such a witness for the class. The obstruction in §5 instead needs a witness reducing forward to each printed spelling. An arbitrary conversion there would reverse the price comparison. Membership and lower bounds are distinct from the unrestricted count, which is infinite throughout these examples.
* §§7–9 keep the earlier eligible trials and admit additional printed spellings. Fixedness is required separately at positive return lengths other than one. The simple cycle test is necessary for a merger with the specified call. A matching cycle says nothing about whether that call is actually printed or identified. An injection for a different operator or a different hypothesis does not imply that the original program retains it.
* [Growing inputs](../notes/growing-inputs.md) already uses a growing divergent state for a different two-field program and [A015](../research/approaches/A015.md) uses a visible one. [Spine addresses](../notes/spine-addresses.md) gives the prior six-choice bound. Here the main additional steps are lifting two closed tests through independent generators, recovery at a freely chosen position of a returned spelling, the weight condition and extraction of a finite observation from a changing state. The field, prefix, generation replacement, normalization and noncrossing proofs cited in the note remain ordinary dependencies.

## Adversarial review and corrections

* One reviewer checked the mixed-field survival on arbitrary payloads and the disabled waves in §§2–3. In (4) one can also continue the entire canonical disabled comparison down to its one recursive call and neutral leaves in every other branch. Replaying at z then gives the same open canonical comparison. Both proofs need the exact guard which has a single controller site.
* A separate reading checked the 2m shift argument of §4. Stuttering can change histories internal to θ. Neither selected half of D D uses them. The proof now spells out the obstruction before all 2m choices are made. The same reviewer checked §8 including the single retained copy, the simple cycle cutoff and the larger promised decision with arbitrary positive θ-periods or normalizations. Their waiting-program counterexample to a bare zero decision is included there.
* Another reading checked the four-choice proof at an open spine in §1, the descent with early operands in §5 and the bounded installation in §6. The improvement in §1 uses the later marked cut before normalizing the selected spine. Weak head factorization by itself would not improve the estimate after an earlier boxed display had already been developed.
* Two readers independently checked the new §7. One checked (6)–(9), including the possibility of a mark in a converted last operand. The other checked transfer from positive depth and the extra binder l. Merely permitting a two-step change in the returned operand admits the entire injection. The simpler counterexample suggested during review is in §8. Finitely many closed β-classes alone do not bound their possible markings.
* The further reading of §9 checked the application of a mark, the choice of a separate N for each replay and the difference e−p. The treatment of a marked copy inserted inside another is explicit now. The final ordinary head observation uses (14), since the whole displayed call has no head normal form. At the reached position the β-class of the residual matters. Collapsing all unsolvables would lose the assertion.

## Reproduction

Python 3.12.4, no random inputs. Run from the repository root.

```sh
python3.12 -B experiments/neutral-address/replay.py
python3.12 -B experiments/neutral-address/growth.py
```

The first [run](../experiments/neutral-address/replay.py) checked 768 mixtures of the six generator sites at addresses 0, 2, 7 and 16 with three normal fillings. Exactly 2,304 of 4,608 tests found a stuttering disabled leaf after passing the ten old layers, leaving just 12 mixtures with no disabled exterior. A stuttering old payload was present in every case. The second [run](../experiments/neutral-address/growth.py) checked 75 seed applications and 23,928 weighted traces at up to three states, of which 2,430 matched. It uses functional predecessor graphs with weights around the cutoff and compares the unrestricted sum with the truncated test. The tests do not exercise every graph, construct an installed enumerator or detect every fixed point.

Use Lean 4.33.1 with one thread from `formal/`.

```sh
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/neutral-address/replay.py --stdin | lake env lean --stdin
python3.12 -B ../experiments/neutral-address/growth.py --stdin | lake env lean --stdin
```

Both passed without warnings, each reporting only propext and Quot.sound. `ClosedTest.leaf` and `ClosedTest.call` apply [Probes.pullRed](../formal/FrontierResearch/Probes.lean) to Ω substitution with arbitrary other names. The normal components and the root not being Ω in the call are hypotheses. The contradiction from the second probe is used as a hypothesis excluding that exact disabled reduction. The initial test needed the Factor namespace and direct rewriting of the two halves. `ReturnChecks.openCarry` and `ReturnChecks.openLifts` use the [bracket compiler](../formal/FrontierResearch/Generator.lean) and the traversal checks of [Nested cuts](../experiments/nested-cuts/trace.py) for any closed F and k. The former passes l l k for any closed l, the latter a fresh abstraction over k. In the first test a shift under two binders was needed to simplify the extra argument. The checked openings precede the choice of the particular installed field. They do not include the normalization or alignment arguments.

SHA-256 for the two scripts in command order

```
bb6d3bd6c97676f95fbb61ab9d9fa56dd72e10165eb5e477ddf6bb81fa9231b5  replay.py
e2a1fb2390121eff52efac3d2c895370e9b8a2057c21c17abece1634f3c2dfb9  growth.py
```

**Resume.** The next [scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850521598) asks whether the varying terms in (10) matter at all when every iterate still exposes literal unexpanded fields. Track the number of immediate children that must already have been present before any additional expansion. No implication from an arbitrary closed join to such an open comparison has been established.
