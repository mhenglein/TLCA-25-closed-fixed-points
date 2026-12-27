# Residual-input branch review

## Question

Can repeated nonfree pairs which all land inside the one residual input
`x_w` of the final front be turned into a strictly cheaper approved trial, or
into a shorter display at the minimizing index? The notation and hypotheses
are those of H27-0524 `tail.md` and `gap.md`. The fixed v2 schedule, merger,
minimum, visible switch, and protected residual grid remain assumptions.

## Verdict

No such descent follows from the present hypotheses. There is a structural
family that preserves the exact displayed front and its field height while
placing all additional fields in `x_w`. The argument does not prove that the
family is admitted by the full self-enumeration. It shows that the residual
case cannot be closed by height, beta fixedness, or the literal preload gap.
The remaining unresolved issue is whether the actual approved records force a
root-free or otherwise constrained `x_w`.

## Attempt 1: fixedness and a cheaper row

Let `e =β K`, let `x_w` be a closed fixed input at `e`, and take `r < w`.
The ordinary congruence calculation gives

```
x_r := F_e^(w-r)(x_w)
F_e(x_r) =β x_r
F_e^(r+1)(x_r) = F_e^(w+1)(x_w)                 (1)
```

The last equality is literal syntax with the usual right-associated iterate.
Thus a front at `r` could have exactly the same protected field spine as the
front at `w`, if the row with input `x_r` were approved. This is a useful
adversarial shape, but it does not yield a cheaper row. The binary schedule
assigns an index from the complete record, including `p`, `q`, both source
lists and `T`. It does not assign the index from the semantic field count.
The key gate can reject a certificate at either index. Confluence supplies a
finite join for `x_r` and `F_e(x_r)`, but does not place that join at an index
below `w` or preserve the needed literal endpoint. Therefore (1) is a
counterexample to provenance inference, not an installed-row counterexample.

The H27-0524 literal preload gap rules out the special case where both rows
are approved and `x_r` is literally the nested field term. It says nothing
about one approved row whose input computes a large residual spine by beta
reduction. Treating the gap as a general row-order lemma would be circular.

## Attempt 2: height cannot force a strict decrease

Under merger, the existing field bound gives

```
a(F_e(y)) = min(L, 1 + a(y))
```

for closed `y =β P`, where `L` is the common finite height. Hence a residual
input with `a(x_w)=m` contributes `w+1+m` displayed fields in the literal
front, up to the fixed offset convention. For any `w` with `m=L-1-w ≥ 0`,

```
w + a(x_w) = L-1.
```

The total therefore attains the same minimum for arbitrarily many choices of
the split between printed prefix and residual input. A concrete symbolic
family is `x_w = F_e^m(P)` under merger. The calibrated height argument gives
`a(x_w)=m`, while `x_w =β P`; its outer field roots can be generated inside the
residual before the common continuation. This is exactly the shape that the
tail decomposition permits. It does not assume `w=i`, `D=δ`, or `H=f`.

The inequalities from `gap.md` remain compatible with this family. They can
make an earlier index's input height large, or a later index's remaining
height small, but they do not compare `w+a(x_w)` with `i+h` strongly enough
to force a strict inequality. A computed residual can have large semantic
height without carrying the literal roots used by the preload contradiction.

## Attempt 3: shorten the input representative

Because `x_w =β P`, one can replace it by `P` in a beta certificate and use
confluence to obtain a common endpoint. This does not produce the same
literal front. It changes `F_e^(w+1)(x_w)` to `F_e^(w+1)(P)`, and the free
delivery proof only gives a reduct of a selected packet. There is no theorem
that the replacement preserves the marked field root, the exact old-wrapper
position, or the record's approval gate. If one instead uses the literal
`F_e^m(P)` representative, its syntax length increases and the shortlex index
can increase with it. Consequently neither representative gives a certified
row at a lower index or a shorter display at index `i`.

This also explains why the rank gap does not solve the residual case. The gap
argument counts literal application prefixes in an earlier submitted input.
The residual alternative counts roots manufactured during the input's own
reduction. The schedule has no admission field recording that distinction.

## Attempt 4: shared source and copied residuals

The repeated pair found in `x_w` is a pair of physical direct hosts in one
common reduct. Residual ancestry is still many-to-one and many-to-zero. An
enclosing beta can copy an open residual into two arguments, for example
`(λz. pair z z) x_w`, or erase one copy, for example `(λz.I) x_w`. Each
surviving copy can receive a different closed environment after the copy.
The marked endpoint and the protected outer fields do not provide a common
substitution for those copies. A proposed descent that reuses one source
environment for both repeated pairs therefore assumes the missing
compatibility result.

## Limits and next test

This is not a counterexample to Q001 and does not claim that the symbolic
family is admitted by v2. It is a decisive obstruction to the proposed
implication “repeated pairs in `x_w` imply a cheaper approved trial” under the
current stated assumptions. To close the residual branch, prove one of the
following for every approved key-equivalent input:

1. a root-free certificate on the relevant residual path,
2. an index/record-length bound for **computed** as well as literal field
   spines, or
3. an occurrence-sensitive compatibility theorem giving the same closed
   argument and environment for both repeated pairs.

The most targeted next experiment is a finite labeled reduction starting from
`x_w = F_e^m(P)` with two independent copies of one marked inner host. It
should test whether the same actual supplied argument is forced at both
depths. A successful shared-argument theorem would attack this report's
Attempt 4. Without it, the residual branch remains open.

## Evidence and status

The equations above are ordinary beta congruence and the field-height
recurrence in `notes/resolution/heights.md` §5. The literal identity in (1)
is independently checked by the existing private `delivery/switch.py` shape
probe. The H27-0524 `tail.md` and `gap.md` reviews were read in full. No
repository files, branches, project records, external systems, or publication
files were changed. This worker releases its scope after this report.
