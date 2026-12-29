> This is the original assessment. See the [clarifications](../../notes/readings27/history.md) about the full value, the applied observer and complete domain derivations.

# Independent audit: complete-history bridge

Date: 27 December 2026
Audit base: `dde4abed7877944bdc96303978318f77dbe41b08` (the bridge notes identify
the underlying main base as `2d6fe3160a8816a06a16f183d0a870122a509a89`).

## First verdict

**Conditional PASS, with ordinary-proof gaps.** I found no counterexample to the
four focal implications (finite-core carry, projection to an arbitrary web,
truth-token transfer, or the choice of `m`). The finite-pool argument is
correct under the stated `Several tests` semantics. This is not a machine-checked
complete-history theorem: the recursive compiler/first-hit construction and
the web projection remain ordinary arguments, and the choice of `m` imports the
separate ParameterCut/common-output results.

## Independent checks

1. `notes/wave27/bridge/Stage.md` checks the literal beta identities for the
   ordinary transition, a fixed reply, and every positive excess argument.
   `notes/wave27/bridge/Carry.md` checks the abstract finite-pool pumping and
   the bound `C_s A_s <= f^(k+1)(Sigma)`. Running

   ```sh
   python3.12 -IB experiments/wave27/replay.py --build
   ```

   passed all 18 controls (including stdin compilation, axiom inventory and
   `leanchecker`; the three archived failures failed as expected).

2. For a finite core, a support `A_s` is finite. Closing the core under all
   domain/result tokens reached from `A_s` is finite because non-core result
   edges strictly lower the completion rank. Taking all legal subsets of that
   finite token set gives a finite pool closed under application to arbitrary
   legal arguments. Pigeonhole repetition of `A_s T^j` and the `extra` stage
   law therefore gives `B_s <= f^(k+1)(Sigma)`; the cutoff may depend on the
   selected witness, which is sufficient for membership in `Z = union f^k(Sigma)`.
   The reverse inclusion `Z <= B_s` follows from arbitrarily long ordinary
   prehistories and monotonicity. I found no finite-core carry error.

3. The arbitrary-web step is sound provided “the finite derivation” includes
   the positive derivations witnessing every token in the finite application
   domain `A_s <= [[M_s]]`, not only the top application witness. Retaining all
   clauses of every examined nonatom, completing by ranked single-clause tokens,
   and projecting each fresh token to an original single-clause token preserves
   legality/conflicts by induction on rounds. Induction on syntax then projects
   the *particular* positive judgment for `F^k W` back to the original web. It
   does not need to project the infinite intersection `Sigma`. This dependency
   is ordinary and was not checked by Lean; omitting those domain-membership
   derivations would be a real gap.

4. In the truth-token web, assign the fresh marker `b` the empty set and all
   other free names the chosen truth token. The cited truth lemma gives
   `theta in [[o x]]` exactly when `o x b` has a reduct without `b`. For an
   off-root row, `[[x]]=Z` and `Z <= [[m]]`; monotonicity gives the same token
   at `o m`, and the converse truth lemma gives actual loss at `m`. In the
   finite-count case `[[m]]=Z` in every multiple-arrow web, so the two
   directions are symmetric. This is semantically coherent, but relies on the
   cited Erasure-counts lemma rather than a new formal check.

5. For arbitrary fixed-point count, the selected `m` relies on the separate
   `uniformPower` theorem in the ParameterCut source: one fixed `m` works for
   every observer, and a loss at `m` transfers through a common positive power
   of `F`. For finite count, the selected least-term point `p` relies on the
   common-output theorem that `[[p]]=Z` in every multiple-arrow web. I treated
   both as cited dependencies, not as re-proved facts in this audit.

## Remaining risks / required wording

- The recursion-theorem compiler, totalized syntax generation, enumeration of
  bounded beta certificates, and the no-first-hit contradiction are not in the
  Lean checks. The no-hit argument is valid only with the stated restriction
  that a stage-`n` certificate uses entries at times `t >= -n`; the compiler
  must make the first-hit reply assignment at stage `n` explicit.
- The report should state explicitly that the projection core contains all
  derivations needed for `A_s <= [[M_s]]`, and that the finite-core theorem is
  applied in the completion before projecting the one selected judgment.
- Thus the bridge is a strong ordinary conditional obstruction to semantic
  “argument-loss” recovery, not yet a formal proof that a complete history can
  never contain a beta-fixed point. It also never derives beta equality from
  equality of interpretations.

## Scope release

Only this stand-alone review was written, under `the designated web review directory`.
No repository files, GitHub issues, branches, or prior review files were
modified or consulted.
