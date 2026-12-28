# Hostile profile check and a correction

28 December 2026 · [Final result](../../notes/commands28/surface.md) · [Stronger control](../../results/commands28/surface/Cofinal.txt)

The report below is preserved as written. One correction matters. On an invalid **even** record, plain point F would not satisfy Row in general since the first clause requires the literal nest of height H. The actual select uses nest F H (point F), as in the final argument. Odd records still use point F. The first attempt to use clocks directly at u while protecting t failed due to the two target instances. The repaired Spelling proof uses an arbitrary source tag under the fixed gate. Cofinal strengthens this to arbitrary lower limits on the row index. Its actual statement can be read with --extract Cofinal. The step from the earlier printer to this one is [here](surface-compiler.md).

# Profile audit plan

Question: does `PricedTable.src` support the stronger J28 claim that one
installed operator has, for every closed tag `t`, minimum paid left cost
`p(t)` on the protected class, while every easy raw endpoint is strictly
more expensive, assuming `p` is beta-invariant, bounded by `H`, and its
sublevels are uniformly c.e.?

Evidence to seek:

1. Reconstruct the formal notion of a paid comparison (`reach`, `easy`,
   `Depth`, `Powers.limit`) and check arbitrary tag spellings, arbitrary
   right reductions, and endpoint versus class quantifiers.
2. Check that `Row`/`Book` and the ordinary printer can cover all fixedness
   proofs and repeat every sublevel certificate, with default point rows.
3. Check both classifier heads through `Book.shape` and `Book.injective`.
4. Search for off-by-one failures at `p=0`, raised targets, and easy
   endpoints after right reductions. A counterexample or a missing compiler
   lemma ends the route; otherwise record the exact conditional theorem and
   its remaining ordinary construction assumptions.

Stop after a decisive verdict; do not modify the repository or publish.

---

# ProfileAudit verdict

## Result

**PASS for the mathematical price theorem; CONDITIONAL for the actual
closed-term installation.** I found no counterexample in the two classifier
heads, in arbitrary beta spellings, in arbitrary right reductions, or at the
zero/high boundary cases. `PricedTable.src` proves the core result from a
`Book`, but leaves the ordinary `Plan` and `Program` compiler as hypotheses.
The ordinary compiler is a finite syntax computation under the stated
uniform-c.e. assumptions and is not formalized by this source.

The issue target was comment `8156339915` (28 Dec 2026): bounded
beta-invariant `p`, uniform c.e. sublevels `p(t) <= j`, and a finite ceiling
`H`.

## What is actually proved by the source

`reach F t i y` is

    exists u, Beta u t and Compare i (X F u) y.

Thus `Book.shape` applies to every starting spelling `u =beta t`, not only to
the literal `t`. Its `Exact` result gives, for every raw endpoint
`y : End c`, `p(t) <= i` whenever `reach F t i y`; and for every endpoint (raw
or not), `easy F t y` plus `reach F t i y` implies the strict `p(t) < i`.
`Book.shape` also supplies cofinally many service hits at exactly `p(t)`.

I checked a stronger per-spelling attainment statement independently: if
`u =beta t`, there is an entry endpoint reached from the literal `X F u` in
exactly `p(t)` protected rounds and it is `Service F ... t`. The only detail
not exposed directly by the existential `Hits` statement is that the clock
path must use the protection for `t`, not for `u`; `check.src` reproves the
clock lemma with an arbitrary tag under `protect F t`. This closes the
varying-spelling concern.

The strict easy bound is not lost under raised targets or right reductions:

* `higher` transports `easy F t y` to every `nest F k y`.
* `carries` transports it across a zero/free path in the forward direction.
* `Book.height` classifies every raw entry as either easy or freely connected
  to a `p(t)`-raised target. For a sublevel row with `u` not beta-equivalent to
  `t`, `other` gives easy at `X F u`, then `higher` and `delivery` give easy at
  the raw entry.
* `Powers.limit` handles arbitrary right reductions and gives the strict
  inequality by `Nat.lt`; there is no off-by-one exception at `p(t)=0`.

The exact boundary is therefore:

    min { i | some u =beta t and some raw y have
                    Compare i (X F u) y } = p(t),

and the same lower-bound statement holds for every fixed spelling u; the
independent readback shows exact attainment from each such u as well. Any
easy endpoint reached from the class costs strictly more than p(t).

## Why the printer can satisfy `Book`

Use closed de-Bruijn syntax and a tagged finite record code. At row `i`,
decode a record selected by an infinite computable schedule (for example the
2-adic valuation of `i+1`). A record is one of:

1. a closed `x` and a finite checked proof `Beta x (F x)`, producing
   `nest F H x`;
2. a closed `u`, a number `j`, and a finite witness for the uniform c.e.
   predicate `p(u) <= j`, producing `nest F j (X F u)`.

If the record is invalid, output `point F`. Every valid record gets infinitely
many rows with unbounded validation time, so `jobs`, `full`, and `marks` hold.
For `marks`, the certificate at `j=p(t)` is eventually found; no minimum
oracle for `p` is required. Beta-invariance is used only in `Book.height` to
replace `p(u)` by `p(t)` for a matching spelling. `point F` supplies the
default/right rows and is easy at every tag.

The worker receives a syntax code for an arbitrary closed `x`, builds the
literal syntax of `F_x`, validates only finite proof/c.e. traces, and returns a
normal syntax code for the selected term. A finite register machine plus a
de-Bruijn tree reifier under two fresh binders gives this by ordinary forward
beta reduction; it never evaluates the represented `x`, `F_x`, or printed
payload. Diagonalizing at `x=K` supplies the actual closed classifier. This is
the ordinary construction described in the existing `late.md` and `price.md`
compiler sections, but it is an assumption outside the Lean source.

## Head and singleton checks

`Mark.menu` supplies both the plain classifier and its coated variant.
`Book.shape` uses the corresponding `Frame`, `pointEasy`, and collapse proof;
`Book.injective` handles the plain head through `Links.injectiveIff` and the
coated head by canceling the zero `omegaTerm`. Consequently the installed
operator is both `Unique F` (one closed beta class of fixed points) and
injective modulo beta.

## Reproducible evidence

* `PricedTable.src` SHA-256:
  `aabbd99cee56e33fafafe1cb2671fbd0ad30d45e3b827ca464ed331a463fe693`.
* Exact replay: `LEAN_NUM_THREADS=1 lake env lean --stdin
  -DwarningAsError=true -j1 < PricedTable.src`; exit 0.
* Independent stdin append `check.src`: arbitrary-spelling lower bound,
  strict easy bound, cofinal hits, per-spelling exact attainment under a
  generalized clock, and raised-easy transport; exit 0 with the same Lean
  flags. `check.src` SHA-256:
  `525065651e01c3c5978d2ddb4cde621c24e9aeac9ba554901cd0d1f620a84ef8`.
* The source has no new repository, GitHub, or publication changes. All
  artifacts are private under `profileaudit/`.

## Remaining assumption / next question

The result is not an end-to-end verified closed term until the ordinary
register-machine compiler is written out and replayed for the new record
scheduler. The exact formal theorem currently assumes `Plan` and `Program`;
it does not itself construct them from a c.e. index for the sublevel sets.
The next decisive check is a standalone ordinary compiler readback for the
two record kinds above, including the no-evaluation normal-code invariant.
