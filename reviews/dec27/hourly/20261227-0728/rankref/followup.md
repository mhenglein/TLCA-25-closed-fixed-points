# Follow-up review of `geometry.md`

H27-0728 private follow-up to `report.md`. I re-read
`20261227-0728/central/geometry.md`, `binding.md`, `Right.lean`,
`Witness.lean`, and the linear-wrapper invariant in
`notes/resolution/heights.md:281-331`. No repository files, builds, issues or
external records changed.

## Updated verdict

The narrowed statement repairs two objections from the first review:

* The target is `htR`/right depth of the erasure, not the semantic `b` measure.
  `Witness.permanent` can indeed conclude `i+1 ≤ htR t` for every ordinary
  reduct once its `visible` hypothesis is supplied. No marker-to-`b` theorem is
  needed.
* The births are fixed before `m`, and persistence is required only from the
  completed marked endpoint `n`. The reflexive reduct of the bare pre-opening
  `P` is therefore not a counterexample to this *new* formulation: it is not a
  reduct of an `m` whose fixed markers have already been installed.

For `u_j`, the ordinary argument is now a **conditional PASS** if the old
S-side region really has the stated universal protected-chain invariant:
closed/unsupplied child, variable-headed neutral pair, every paid field a zero
operator, and exactly one surviving occurrence under every subsequent
reduction. Under that invariant, arbitrary steps can work inside a field,
carry the child once, or copy a whole protected chain; they cannot erase all
copies or cross a paid zero as an operator. One copied branch retains the fixed
birth chain, and the lexical references give distinct births separated by
right edges. The previous generic erasing-context objection is excluded by
this explicit linear/no-erasure premise.

The masked `M_(r-1)` case is also conditionally sound, but the reason is not
merely “`w` is free.” The free hole prevents a beta step *inside* `w`; it does
not by itself prevent an enclosing redex from erasing or duplicating the
occurrence (`(λx.I) w` and `(λx.x x) w` do so without entering `w`). The
argument succeeds only if the `heights.md` linear-sort invariant is explicitly
instantiated for the entire masked exterior after every later reduction: the
atom occurs exactly once, is never supplied as an operator, and the actual
D-atom restored at `w` is also permanently variable-headed/non-lambda. Then
restoration simulates each exterior step and preserves the disjoint S wrapper
and its fixed chain.

## Remaining verification gap

The prose still overstates what the Lean files check. `Right.lean` defines
`OKR`, `CoversR`, `htR`, and preservation of `OKR`; it contains no `score`
definition or theorem that uniform marker scores are preserved. `Witness.lean`
contains `permanent`, but its premise is exactly

```text
visible : ∀ a, Path n a → Reaches (i+1) zeroR zeroR a
```

and it does not prove that premise from the S-side field/linearity invariant.
Thus `geometry.md:11-13` is an ordinary proof plan, not a checked Lean result.
The missing bridge is a concrete theorem that the protected-chain and
linear-mask invariants imply this `visible` condition for every decorated
continuation from `n`, including copying and arbitrary overrun work. Once that
theorem is supplied, `permanent` gives the requested every-reduct right-depth
bound.

**Final status:** `u_j` and masked `M_(r-1)` are both conditionally viable under
the strengthened universal S-wrapper/linear-restoration invariant. They are
not yet formally verified; the free-variable fact alone is insufficient, and
the `visible`/score discharge remains the decisive obligation.
