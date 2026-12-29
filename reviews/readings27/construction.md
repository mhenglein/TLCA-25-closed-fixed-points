# Independent review of R27 construction

## Verdict

The fixed-point mechanism and the two-observation classification are sound
under the paired-spectrum theorem. The construction does **not** have two
fixed states: its actual closed β-fixed-state set is countably infinite. It
has exactly two visible joint pairs, with one β-class above the special pair
and infinitely many β-classes above the default pair. The table row saying
`Fixed | 2` should therefore be read as “two visible pairs”, or relabelled;
as a literal fixed-state count it is false.

## Ordinary Table instantiation

Take `A = Y₀` and `B = Y₁`. This is the important point: Θ is the default
*output* selected by the paired-spectrum controller, not the `Table.b`
witness. For every `n`, the wrapper contraction gives

```
T Yₙ =β Yₙ,       Yₙ (λu.f u) =β Dₙ.
```

Thus both `A` and `B` satisfy `Fixed advance`; `D₀` supplies the special
readings, while `D₁` is discarded (`1 ∈ W`) and consequently its P/Q
readings are Θ’s default readings. The paired-spectrum result supplies the
`Accepts`, separation, and classification hypotheses of `Table`. No
fixedness of Θ under `T` is needed (and it should not be silently assumed).

For a `G`-fixed state, `fixedIff` gives a diagonal `⟨U,U⟩` with `T U =β U`.
`forced` makes `U P` and `U Q` periodic at their respective tests, so the
table applies. In the special branch, `opened U = opened A`; `oneReader`
then gives `U =β A`, hence exactly one state class over the special pair.
The other branch has the B/default visible pair. `A` and `B` witness both
outcomes, and `stateMany` supplies infinitely many distinct fixed states;
at most one can be the special state, so infinitely many lie over the
default pair. Since closed β-classes are countable, the actual fixed count
is exactly ℵ₀.

## Odd/even and arbitrary inputs

The iterate formulas are correct on pair representatives:

```
G^(2n)(x,y)   = (T^n x, T^n y)
G^(2n+1)(x,y) = (T^(n+1) y, T^n x).
```

Any positive return is a pair because every positive iterate of `G` is a
pair. For an odd return, both readers pass the two periodicity tests and the
relation `y = T^n x` makes their P/Q readings equal; hence only the two joint
choices occur. For a positive even return, the two readers are independent,
so all four combinations of the two visible choices occur, including the
two crossed/unreadable pairs. Crosses alternate under `G`, giving an
unreadable cross at every finite image depth.

The even observation map does descend on arbitrary inputs (for `2n > 0` it
is `(x,y) ↦ (P^n x,Q^n y)`). The `blind` counterexample correctly blocks an
odd observation map on arbitrary inputs: equal initial observations can
have different next odd observations. This does not contradict the odd
return theorem, whose periodicity hypothesis is essential.

## Guarded/hidden extension

`Paths.hidden` is a valid conditional structural lemma: a zero-headed `t`
preserves separation under the stated `Local R` assumptions. It does not
show that a proposed representation edit is `Local`, preserves the relevant
read map, or creates/avoids additional `G`-fixed classes. The hidden
extension is therefore a guard for a future construction, not evidence for
the fixed-count claim.

## Checks and limits

`Returns.lean`, `PowerFirst.lean`, and `Paths.lean` were each compiled
successfully with the repository Lean environment. These checks validate the
named conditional lemmas; they do not replay or independently prove the
paired-spectrum theorem. I found no counterexample to the R27 deductions once
`B=Y₁` is distinguished from Θ, but the result remains conditional on that
prior theorem and does not settle the full TLCA fixed-point counting problem.
