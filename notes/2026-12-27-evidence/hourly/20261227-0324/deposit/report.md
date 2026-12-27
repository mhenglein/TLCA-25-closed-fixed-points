# H27-0324 · Dual-growth deposit control review

27 December 2026, private review. Base `2d6fe3160a8816a06a16f183d0a870122a509a89`. Scope is the proposed `H/C/Z/W/R` control for #150/8110786484. No repository paths, branches, publication files or external records were changed. The assignment is released after this review.

## Verdict

The proposed control is **not a verified counterexample or a usable minimizer**. It has two separate problems.

1. The displayed `R R C(P) I` term does not come with a checked residual square showing that the stated `A₀` and `B₀` paths have a literal common endpoint. After the first three head supplies, the term has the schematic shape

   ```text
   Q_c[(R R) C(P) I, C(P)]
   ```

   The first component still contains an active recursive `R R` and a copy of `C(P)`, while the second component is another copy of `C(P)`. Opening the old P in one of these copies and supplying the recursive component are different residual choices. The assertion that “two Z supplies” on the right is the same square as “m openings followed by two R supplies” on the left has not been shown. The validated chain control in `C0/chain-proof/report.md` uses the more elaborate

   ```text
   R = λr d a i. Q_c(r r d a I, E[a])
   x = (λh i. R R C(h) h I) P I
   ```

   precisely to keep the incoming old argument, the delivered front, and the dormant visible copy as separate occurrences. Replacing it by `R R C(P) I` removes that occurrence separation. The finite C0 controls do not certify this shorter term.

2. Even if a literal square were repaired, the construction is an arbitrary approved row, not a proof about a genuinely minimizing row. The existing chain audit proves the analogous family has a long-height orientation. Under merger and the inherited field/delivery assumptions, the source is β-equivalent to the default answer, but its forward height is the minimum front height `L` (or larger after a positive chain). The row's score is therefore `i + a(x)`, strictly above the minimum score `L−2` once its index is later than the already chosen minimum. The fact that the dormant path has no reading does not change this. The height is a forward-reduction property, and β-equivalence alone does not provide a zero-height reading to the literal `P`.

## The exact reduction issue

Use an inert binary context `Q` to expose the residual shape, with `H` and `P` treated as closed atoms. Let

```text
C(t) = (λz d. z z (H d)) (λz d. z z (H d)) t
R    = λr d f. Q (r r d I) d
x    = R R C(P) I
```

The first three outer contractions are forced and give

```text
x  →  (λd f. Q ((R R) d I) d) C(P) I
   →  (λf. Q ((R R) C(P) I) C(P)) I
   →  Q ((R R) C(P) I) C(P).
```

Thus the recursive first argument and the direct guest are separate copies. A path that develops the `C(P)` inside the recursive first argument does not develop the direct guest. A path that performs the two `Z` supplies on the direct guest leaves the recursive first argument untouched. To establish a common endpoint, one must specify the exact marked redex set in each parallel round, including which copy of `C(P)` is the old operand and which is the guest. The current proposal does not do this, and the intended “same selected old P” is ambiguous.

Padding the final argument with `I` removes a possible free-variable concern. It does not remove this duplication ambiguity. It also does not supply the missing `E[a]` occurrence that the validated front construction uses.

## Front and gate issue

The undecidability argument can be used conditionally under the v2 admission rule to obtain an approved alias `e =β K` for an effective literal script, provided the finite gate is the only additional rejection filter. C0's chain-proof records this as an existential result. It does not identify a particular numerical `e`, and it does not by itself provide a context satisfying

```text
Q_c[z, C(P)] = F_c(z)
```

as a literal reduction with the old `z` untouched. A front obtained from an approved guest `u = W W C(P)` has the guest occurring inside that guest's own `F_e` packet. Replacing that occurrence by an arbitrary `D`, then setting it back to `C(P)`, is a new residual statement. It needs the front-delivery and linear-occurrence proof from the C0 chain construction. The proposed `R` body does not mention the delivered `E[a]` front, so the approval of `u` is currently disconnected from the claimed `Q_c` semantics.

If the intended `D` is the minimum front `E[P]`, then `R` must carry an explicit `E[a]` argument, as in the validated chain control. If `D` is instead literally `C(P)`, the approved guest and its key test do not establish that it is an actual front of `F_c(z)`.

## Height and dormant-path classification

Suppose the missing square and front equation are granted, and suppose an approved link makes `x =β b(e)`. At `e =β K` this gives `x =β P`, but the relevant height is the least *forward* reading to a literal `P` through the old fields. The chain audit's corresponding family has `a(x)=L`, while the minimum defining `L` has score `L−2`. Each additional horizontal block raises the hidden old depth and retains the same lower bound. Consequently the family is useful as a word-growth control but cannot be selected as the minimizing approval needed by the first-switch argument. A claim that “x has a free arm to `Q_c[x,C(P)]`” establishes fixedness or a β path, not a short forward reading to `P`.

The “dormant” route is therefore classified as an arbitrary approved/fixed row until a minimum proof is supplied. It cannot be used to charge a true minimizer merely because its visible guest is never opened.

## What survives

The longer C0 chain construction remains a valid conditional control. It demonstrates unbounded growth of labelled words along a fixed horizontal path, and a separate visible sibling can carry matching words. This is compatible with the earlier warning that equal histories do not imply equal positions. It does not establish a finite-count result, separation, or coverage.

The proposed shorter control would become useful only after all of the following are supplied and independently reviewed.

* A literal residual table for `R R C(P) I` identifying one old `C(P)` occurrence and one guest occurrence in every `A₀/B₀` round.
* A front-delivery theorem proving the exact `Q_c[z,C(P)]` equation from the v2 installation, with no hidden reduction of `z`.
* A proof that the resulting row is a genuine minimizer, or a new argument that dual growth excludes every minimizer without using this row as one.
* Separation and coverage for all closed β-fixed points, if the construction is intended as a solution of Q001.

No such end-to-end proof is present. Status is **UNKNOWN for the control, unusable for the minimizer attack**. Bounded controls or the undecidability existence argument do not close these gaps.

## Follow-up review of `central/deposit.md`

The longer control in [central/deposit.md](../central/deposit.md) repairs the first objection under its stated front and field assumptions. Its table keeps the unique seed `D_j` inside `y_j` before any `R` supply:

```text
y_j = R R D_j I
A_j: develop that unique D_j to D_(j+1), then perform the R supplies
B_j: perform the two Z supplies on that same D_j
```

The three outer R contractions then give `Q_c[y_(j+1),D_(j+1)]`. After this duplication, the two copies are named explicitly, so the subsequent projected square is meaningful. This is a material repair of the shorter `R R C(P) I` presentation. It is still conditional on the ordinary linear front-delivery lemma, exact v2 occurrence bookkeeping, and the claimed residual commute. The report's schematic first three supplies alone did not establish these facts.

The carrier invariant is also sound as a raw-growth control. A reduct of `Z = λz d.z z (H d)` keeps the two bound `z` uses neutral. A reduct of `C(t)=Z Z t` is generated by a `Z`-application or a pending `λd` whose body remains a `Z`-application applied to a term. Substitution for surrounding variables cannot change this because the Z terms are closed. Thus the carrier never becomes a lambda-headed `δ` or an `Ω` field, and a `C` payload can retain arbitrarily many hidden `H` layers without becoming a visible old field. The `B P` blindness argument in the central note therefore blocks the earlier exterior-charge inference.

This does not change the minimization verdict. The construction is deliberately a non-minimizing row. Under merger, the free route through `Q_c[x,C(P)]` gives the field floor and forces the forward height to the minimum-front level `L`, while the row's index is later than the already selected minimum. The hidden `Z Z` carrier cannot supply a literal `P` or an Ω-headed field and therefore cannot lower the score. It demonstrates that both syntax regions can grow while the required visible old/print transition remains absent.

The updated result is therefore **PASS as an adverse raw-growth control, still conditional on front delivery and residual commutation, and irrelevant to the minimizer contradiction**. It refutes any general size or charge argument that ignores carrier visibility. It does not refute the two-region theorem, establish separation, or classify all closed fixed points. Prior objections to the shorter control are retained because the longer table is a different, repaired construction.
