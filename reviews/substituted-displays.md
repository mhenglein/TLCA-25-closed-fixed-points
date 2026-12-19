# Review of substitutions at a protected return

19 December 2026 · [Argument](../notes/substituted-displays.md) · [Replay](../experiments/substituted-displays/replay.py) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859966035)

Reviewed against `cf026cc0fa622895e9b7f2adaabc4c453fb6cec4` on the issue branch. Main was `b93cc680`. This is an exploratory checkpoint on finite pure β. The unrestricted fixed-point count is open.

## Scope and corrections

* Two independent readings checked the damaged terminal and the use of finished fields. The passive D is demanded in the first tag. Thus two levels suffice. The open mask covering a subterm of r r q must have a positive stack since the specializing term is closed. This last observation is required at a bare Ω defect, where there need be no further complete level.
* A first expectation that the same result protects any later syntactic stop was too strong. The separate second tree can lose its discarded leaf as soon as the waiting argument has been supplied. The proof of failure in §1 compares weak head lengths before the two traversals, so the positive computation at Ω is only half the argument.
* A separate check of the unfiltered stream caught an overstatement about the late depth. Following all 2n original wrappers gives just an upper bound. The corrected minimum includes 1+h from a fresh exit. The inequalities used in (5) still hold. The infinite-tree argument in §3 computes the defect depths only to any prescribed finite cutoff on the promise.
* For §5 the four-operand stop retains t₀ in the second argument position. Counting remaining binders alone would give four on both sides. Mark only the stage, since the surrounding binder of a field can indeed supply a redex. A receiver reaching the local name cannot supply such a redex. Replacing the receiver by that name at a hit therefore costs zero.
* In §6 the first projection costs zero when every surviving unopened copy is off the selected chain. Otherwise the proof uses actual residual squares at the untouched copy. Arbitrary common reducts would not give that claim. The second weak head pass can cost a choice even at a fixed input, as the explicit proper D D example shows. The bound of four uses the earlier three-choice normalization result for the tag. Sharpness of four is unknown.
* The final review of (8), (11), (12) and the projection conclusion checked both arrow directions in (4) and the all-P hypothesis. The contexts can duplicate the inserted terms and can diverge on some inputs. Only the last conditional assertion uses separate fixed classes. A bounded comparison on whole field inputs cannot be applied directly to their unexposed functional parts.

## Replay

From the dedicated checkout with the pinned Lean environment and its existing imports available run

```sh
python3.12 -B experiments/substituted-displays/replay.py
export LEAN_NUM_THREADS=1
cd formal
set -o pipefail
python3.12 -B ../experiments/substituted-displays/replay.py --stdin | lake env lean --stdin
```

With Python 3.12.4 the first command gives

```json
{"one": {"bare0": 1, "stack0": 368, "stack1": 4, "tag0": 53, "tag1": 1}, "opposite": {"stack0": 2392, "tag0": 312}, "separate_second_copy": "two tags survive"}
```

For the mask counts the test uses exactly D and the compiled two-pass code of the small body λe x a.a e (a x) from [the earlier replay](../experiments/meeting-prefix/trace.py). It tests each of 427 sites, then all 2,704 pairs with one site in each D. Each replacement closes the original part over the surrounding binders if necessary, checking restoration by both named and index substitution. A closure machine checks the damaged weak heads, recognizing the stuttering Ω as a blocked operator. The number 0 or 1 is the first affected field, indexed from zero. A failure is a bare zero, a zero with a stack or a damaged tag. Hitting the step limit would fail the test. The separate second copy test uses the same small body. For the early D D example the test uses the six- and four-argument stage and the smaller selector of [the order replay](../experiments/route-order/replay.py). It checks the two finite paths with both Ω and a default as payload. No finite test simulates the full installation, its negative approvals or an absence of arbitrary β paths.

The stdin block uses the repository's `T`, `Par`, `Red` and `WeakHead.Head`. It checks simultaneous substitution, forward reduction, the one-round square and transport of one inside-first pass over any forward path. The output on the pinned toolchain is

```text
'FrontierResearch.InsideFirst.transport' depends on axioms: [propext, Quot.sound]
```

No new axiom or proof hole is used. The passage to a displayed field cost, the mask analysis, claims on contexts and the entry and exit estimates are ordinary arguments. The projection check makes no assertion about the spectrum.
