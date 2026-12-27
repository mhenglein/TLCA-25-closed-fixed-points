# Low-height filter after an overlong continuation

H27-0423 · private review for #150, base `2d6fe3160a8816a06a16f183d0a870122a509a89`.

## Verdict

The proposed filter is valid at the recorded endpoint under the protected-old-wrapper and displayed-field hypotheses. It is false if stated for **every arbitrary further reduct** while keeping the original completion length `d = l + t_j - j` fixed.

The counterpattern is already the candidate's own field recurrence. It applies when the recorded path is tight, as it is for the canonical repeated K-field chain by equation (6). Let `C[z]` be a K-equivalent field context on the chosen old chain, with a marked paid R in the current field context. At a recorded endpoint let

    Y_d = C_d[P]

be the completed term at depth `d`, where the marked R is in the retained outer context and `d < L - 1`. The old wrapper is protected, so reducing its literal bottom P one more time to a field `C[P]` gives the further reduct

    Y_(d+1) = C_d[C[P]].

The marked R survives in the outer context. `Y_(d+1)` is still a closed zero. Under the candidate's own saturation equation (heights §5, equation (6)),

    a(Y_d) = d,
    a(Y_(d+1)) = d+1

as long as `d+1 < L`. Thus an ancestor of the same selected host has height strictly greater than the original recorded completion length. Appending P to the zero-headed field leaves an extra root argument. The retained-key head-arity invariant keeps `Y_(d+1) P` outside every `A(h)` and hence outside the finite-height alternatives `a(Y_(d+1) P) <= d`.

This is the requested overlong continuation. It does not require a new carrier or a reset collision. It is simply one more old opening below the already paid field. The first marked R can be taken from any stationary opening whose result bracket is retained outside the next literal bottom, as in stationary.md's `R[l_k] W` root. The same example works with `d` replaced by any completed prefix below `L-1`.

If the recorded display is not tight, all that follows from the display alone is `a(Y_d) <= d`. In that case one extra opening may still leave the height at or below `d`. Any use of the filter must therefore either establish tightness for the chosen chain or carry the actual current height, rather than only the display length.

## What survives

At the **recorded endpoint**, and for an ancestor on the actual displayed path, the closed-zero classification in `branch.md` is useful. A closed zero on that path is either a whole displayed field or the `Ω k V` prefix. The former is a K-field spelling, and the latter becomes the same field on application to P. The current recorded reading therefore gives a bound at most `d`, subject to the ordinary residual and protected-boundary premises. For a zero ancestor that has received `e` additional old openings, the safe bound is `min(L, d+e)`, not `d`.

The filter can propagate backward through a residual square only with the number of additional openings included in the target cut. A protected old wrapper gives the same one-step recurrence on the alpha and beta sides. Fresh relabeling alone does not preserve the height, and an arbitrary reset can copy or erase a host. The full route transport in `central/Route.lean` addresses word provenance, but it does not stop the extra old opening demonstrated here.

For the ineligible closed-zero omission, no-escape still holds. A closed zero cannot expose a lambda at its root, and an external substitution cannot enter it. This prevents a hidden ineligible carrier from paying a visible host. It does not justify applying the original low bound after an unrestricted continuation that adds another eligible field around that host.

## Reproducible check and limits

`overlong.py` checks the exact recurrence for every `3 <= L < 32` and every `d < L-1`.

The argument assumes the candidate's field recurrence, tightness of the repeated K-field chain, and the ordinary claim that the paid R is outside the newly opened bottom. It is not a counterexample to the recorded-endpoint theorem. It is a counterexample to the stronger quantifier over arbitrary further reducts with an unchanged completion length whenever that tight chain occurs. A repaired use should either freeze the target at the recorded cut or add the number of subsequent old openings to the height budget.
