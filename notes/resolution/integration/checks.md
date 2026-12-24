# What was checked for the December research batch?

[Integration scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8033823773)
and [review follow-up](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8034199958).
The source batch consists of 89 commits from
[6fc6f21](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/6fc6f21876ff944854a57b7189972feb6c1d8a2c)
through [fb1898b](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/fb1898b0a75af66649ad063bf440d0065a7d7314).
The notes are exploratory. [TLCA 25](../../../research/problem.md)
remains open.

## Review and corrections

* An independent Opus 5.5 integration review checked the patch,
  dependencies, publication freeze, scripts and claim boundaries.
  It sampled the finite table argument, default histories,
  fixed-point choices and decoder arithmetic. It did not verify
  the proofs in all 98 original notes.
* The link to the fixed endpoint example in [Changing
  observers](../moving-observers.md) now uses the revision containing
  the source. [Dependencies](../README.md#scope-and-dependencies)
  identify the material that came from other branches. Keep these
  pinned commits available.
* A separate Opus 5.5 review of [overlapping guards](../overlapping-guards.md)
  §§2–5 checked the residual order, the composition argument, shifts,
  and the last composite, taking the usual development identities as
  given. The review did not extend to the arrow analysis in §6.
  It also checked the correspondence in [lifting word
  equations](../lifting-word-equations.md) §§3–5.
* The [independent review of growing marks](guard-review.md)
  records a failed stronger equality, a Lean check and three small
  finite tests. It covers the unsolvable case at the level of
  ordinary arguments, subject to the stated scope.
* Some notes refer to consultations. These were working reports by
  parallel AI research agents, with the mathematical arguments under
  consideration recorded in the notes. The original reports and the
  exploratory Lean inputs are held separately. Their hashes identify
  inputs. They are not external peer reviews or reproducible Lean
  builds from the repository alone.

## Reproduction on a clean committed checkout

From the repository root, use Python 3.12 and a fresh output directory
outside the checkout. The command below uses a shell variable for it.

    out=$(mktemp -d)
    python3.12 scripts/reproduce.py --output "$out/receipt"

At fb1898b the infrastructure gate and all three registered experiments
passed on Python 3.12.5. The pre-existing A092 line reference warning
does not affect the results. Full formal library rebuild **not run**
for this batch. The formal source tree is unchanged.

## Additional examples

The registered experiments do not run the exploratory scripts below.
Use the commands from the repository root. Several scripts import
a neighboring module, so Python must include the script directory.

    python3.12 -IB experiments/dec22/delivery.py
    python3.12 -B experiments/resolution/canonical_spectrum.py
    python3.12 -B experiments/resolution/hidden_web.py
    python3.12 -B experiments/resolution/multiple_arrows.py
    python3.12 -B experiments/resolution/nested_guards.py
    python3.12 -B experiments/resolution/ranked_paths.py
    python3.12 -B experiments/resolution/rigid_carrier.py
    python3.12 -B experiments/resolution/shift_products.py
    python3.12 -B experiments/resolution/supply_windows.py
    python3.12 -B experiments/resolution/two_directions.py 5 4 14
    python3.12 -IB experiments/resolution/sel_search.py
    python3.12 -IB experiments/resolution/gridcheck.py
    python3.12 -IB experiments/resolution/guard_squares.py

The first ten completed successfully for both the integrator and an
independent reviewer at fb1898b. The next two restore the original
source bytes cited in [Partial tables](../partial-tables.md) and
[Dense products](../dense-products.md). They returned the order-two
witness and the expected 158 positions and 19,683 comparisons. The
last example adds the 5,376 ordered pairs in the guard review.
These runs exercise the stated inputs only.

## Temporary checks

At fb1898b the references in notes/resolution matched 147 distinct
Lean inputs, ten Python texts and six reports by SHA-256. The Lean
inputs were replayed with Lean 4.33.1 from formal/ using
lake env lean --stdin with the existing imports. On the first pass
146 completed and one timed out. A separate replay of the same
Rows.lean input in [Tower clock](../tower-clock.md) passed.
The extra check in [the guard review](guard-review.md) was run
separately. No exploratory file was added to the library.
