# H27-0324 vertical residual-grid control

## Verdict

The requested adverse control exists for the finite list wrapper used by the
project's resolution interpreter. A single short right route can increase the
old input and the list exterior at every grid step. This does not instantiate
the self-enumerating v2 candidate and does not challenge the conditional
two-region lower bounds. It shows that those bounds alone cannot rule out
simultaneous growth.

## Closed term

I used the exact finite `attach` wrapper from `experiments/resolution/payments.py`
for the field shape

    attach(k, y, P) = Ω k V(k,y) P.

The following closed terms are compiled with the repository's de Bruijn
`bind` helper.

    G = I I
    Z = λz. G (z z)
    d = Z Z
    c(t) = (λw.I) t
    R = λr t. attach(c(t), r r (G t), P)
    u_j = R R (G^j d).

`G` is an application-headed wrapper. It contains an inner identity redex,
but the control leaves that redex idle. The selected redex in `G^j d` is the
unique deepest `d = Z Z` occurrence. Thus one beta step gives

    G^j d  ->  G^(j+1) d.

The terms are closed. The syntax of `c(t)` keeps the argument visible while
remaining beta-equivalent to the fixed closed alias `I`.

## Two actual paths from each source

For every j in the tested finite family, the source `u_j` has an R R redex at
the operator position and one selected `d` redex in its final argument.

The right path `B_j` contracts only that `d` redex. It has q=1 and ends at

    u_(j+1) = R R (G^(j+1) d).

The left path `A_j` contracts R R in the first round, then the newly exposed
outer redex in the second round. It has p=2 and ends at the literal field

    attach(c(G^j d), u_(j+1), P).

The selected old child is therefore exactly the next right-path input. The
field's key and both list-key occurrences retain the current `G^j d`, while
the old child contains `G^(j+1) d`. This is the requested duplication into
the printed/list side and the old-input side.

## Reproducible check

Run from this directory.

    python3.12 -IB literal_grid_list.py

The check ran eight stages and asserted exact syntax equality for both paths,
closedness of every source and endpoint, and strict growth of both measures.
The output was

    j  u_j  u_next  literal-list exterior
    0  7145 7151    3588
    1  7151 7157    3600
    2  7157 7163    3612
    3  7163 7169    3624
    4  7169 7175    3636
    5  7175 7181    3648
    6  7181 7187    3660
    7  7187 7193    3672

The source input grows by six syntax nodes per right step. The list exterior
grows by twelve nodes per left endpoint. The finite wrapper is the same
`attach` implementation used by the project controls, rather than a primitive
pair stand-in. `literal_grid.py` gives the smaller pair version and confirms
the same mechanism with 12 stages.

## What this does and does not show

This is a genuine beta residual grid with a literal finite field target and a
one-round right route. It does not use the installed `B₀ = λx.x M x D I (x x)`
as the operator generating the source. It uses a custom closed recursive
operator `R` whose body deliberately retains `t` in the key/list and places
`G t` in the old child. Consequently it is a counter-control for any generic
claim that a short right path forces one region to stay bounded.

The remaining v2-specific question is whether the actual `B₀` residual
projection can realize this same split while preserving the approved field
and minimizing-height hypotheses. This control supplies no separation,
coverage, fixed-point count, or minimizing trial. It is therefore an
adversarial mechanism, not a solution to Q001.

## Files and scope

`literal_grid_list.py` is the primary check. `literal_grid.py` is the smaller
pair-wrapper control. No repository files, branches, publication files or
external research records changed. The scratch assignment is released after
this report.
