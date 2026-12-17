# Review of the image intersection argument

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7794116824) · [Proof](../notes/history-actions.md) · base `24c34fdb509c56faf62474fc6caa6ca7a44027d6`

**Status.** Ordinary proofs. The inputs are the literal histories of [Shifts §7](../notes/delayed-observations.md#7-infinitely-many-fixed-points-after-adding-shifts) in pure β. A second common complete history suffices if one tested position is actually periodic under H. No result here decides the separation of P,S in [Key feedback](../notes/key-feedback.md) or the [original count](../research/problem.md).

## Adversarial checks

* An initial approach attempted to force both fields independently on a common power. In the second field the fresh test only restores a changed wrapper on pairs. The first field alone gives the stronger intersection result. The second field is then solved by recursion, keeping the selector free in its body. An independent reader checked the replay under arbitrary substitutions, the time comparison forcing depth one and the single bound over all deep H outputs.
* Testing a second arbitrary periodic point does **not** force identity on the whole family. The operator retaining only its second projection in §2 is the counterexample. Dropping periodicity of the first point in favour of complete histories alone fails even for an operator with the upper bound two.
* A separate reader checked §4. Use one pair of tags per α-canonical operator text and a syntax-determining normal code. Taking arbitrary colliding pairs independently on the two sides of a join would lose disjointness. Each threaded argument in J remains in the required Γ-class, and no closed seed redex can sit in an outer generator redex containing the wrapper name. The search uses only finite enumeration evidence. There is no assumption that inequality of arbitrary tags is enumerable.
* The partial operation test controls each row on which the selected predecessor is unprinted. At the two axes the selected coordinates are necessarily different. Their open paths separate no later than the penultimate step, because the last fields there are entire installed G labels of **different free names**. The sharpness test needs a second S to Ω link in G or an equivalent child conversion. The one-step back expansion alone gives a child with Ω.
* A further review checked the extra case in §5 at Ω. It requires the actual two G print classes and normal t-headed front code in J. Replay changes one final operand and leaves any other appearances of Ω in the wrapper untouched.

## Checks to replay

With Python 3.12.4, then with Lean 4.33.1 in `formal/` and one thread, use

```sh
python3.12 experiments/history-actions/trace.py | diff - results/history-actions/check.json
cd formal
python3.12 ../experiments/history-actions/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/history-actions/trace.py) is deterministic. For the sharpness calculation it checks 28 axes with 350 literal β contractions using named and de Bruijn substitution. Both lists use Church indices, the second has a thread, and the tests include an open argument and divergent arguments. For these local identities S is represented by a normal pair and the two endpoint programs are short guards. This tests the reductions for the two-link example, leaving the actual self-referential enumeration and the upper bound to the ordinary proofs.

**Lean question.** Does the second-field recursion really give infinitely many H-fixed points even though we only see the equation for a power? The stdin theorem `ReturnCheck.feedback` assumes the equation at §2 with arbitrary closed x and r and a positive power. Its V at each x is the closed abstraction over r,s,b of the resulting body, expressed by application in A. It uses the actual untyped terms, ordinary `pointFixed`, the observer λz.z K I and [VisibleRecursion.Main.share](../formal/FrontierResearch/VisibleRecursion/Main.lean#L58). Conclusion `Infinite H` supplies pairwise different β-fixed classes indexed by naturals. The dependencies are propext, Classical.choice and Quot.sound. The production of the equation by replay, the full tag injection and the no-capture case were not formalized.

The same input checks `missedBox` with propext and Quot.sound. A unary context giving a binder at Ω cannot give Ω at a substitute. Apply this with m the projection of θ at the variable operand, after setting a to I and closing any additional parameters. Take Z = ⟨Ω,I⟩. This checks the last contradiction of §5 after the open generator comparison.

**Resume.** The new obstruction at (4) applies to attempted closures of a mixed change at any axes depth. It cannot distinguish an unprinted *fixed* position by time. A separate route would need a restriction on the actual negative trials of the printer or on how the return of a fixed point is proved.
