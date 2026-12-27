# D26-2316/B · Ordered A/R nesting on the one-binder old-P lineage

26 December 2026 · private read-only review · base `2d6fe3160a8816a06a16f183d0a870122a509a89`

## Verdict

**Local PASS for the exact path; Q001 and separation remain UNKNOWN.** On the
actual eight-step path, an old `P = B B` contributes two ordered `A` prefixes
to each surviving `B` root in the next `P`. The old left half is retained only
as the payload of the inner `A[l]`; the old right half is the actual copied
suffix. Both next `B` halves receive the same ordered chain. No `R` prefix is
created on this carrier path: `R` is placed at the result root of a selected
redex, outside the inserted `B` copy. Guards and pending `t,u` supplies do not
cross the closed old slot.

With `A[w]` denoting one ordered bracket whose payload is the word `w`, the
surviving carrier has the exact form

    old P:       (l, r)
    first B M:   v A[l] r
    next P B:    A[s] A[l] r        (both halves)

Here `l` and `r` are the old left and right `B`-root words, `s` is the actual
`s`-binder word, and `v` is the body prefix on the first `x` route. The `v`
and the surrounding result prefix are not between the new `B` root and `r`.
Thus each old start adds exactly two carrier brackets (`A[s]`, then `A[l]`)
to the next `P`; an extra selected internal contraction can only add more.
If the initial old `P` is counted as start 0 with no pre-existing carrier,
the lower bound after `t` starts is `2t`; in the installed trace the initial
carrier already has one `A`, so `P_n` has `2n+1` carrier brackets and the
intermediate `B M` has `2n+2`.

For the recursive all-bracket charge `br` (which also counts brackets inside
payloads), the same equation is more precisely

    br(next B) = br(s) + br(l) + br(r) + 2
                 (plus any retained internal prefixes).

Therefore the unconditional charge lower bound from this path is
`br(next B) >= br(l) + br(r) + 2`; the two-wrapper statement is the exact
ordered-prefix increment. The stronger one-binder mass estimate in the
schedule review gives, with original-letter mass `mu`,
`mu(next B) >= 4 (mu(l) + mu(r))` under its stated noncrossing and supply
hypotheses. The finite trace below supplies the sharper equality for its
canonical interiors.

This is the exact ordered-nesting statement needed by the relay. It is not a
global bound on arbitrary reductions: it assumes the designated surviving
old-slot lineage, the stated eight-round path, no crossing/erasure of that
closed copy, and the actual `B` supply to `s s`.

## Why the two prefixes are forced

The pinned controls are `experiments/resolution/payments.py` and
`padded_minimum.py` at `779e9762f19ac47d5ebc4315a6453ad8c396325a`. Their
`advance` operation contracts selected descendants first. If `a` is the
application word, `w` the operator's binder word and `v` an occurrence word,
the two label rules are

    inserted argument root:  v A[w] ...
    contraction result root: a R[w] ...

At the old `B B`, the left `B` is the selected operator and the right `B` is
the supplied value. Every live `x` occurrence in the body therefore receives
the right half with an `A[l]` prefix. The first such selected occurrence is
the `B M` route, giving `v A[l] r`. The `R[l]` prefix belongs to the result
root of the `B B` contraction and is not on the inserted `B` root.

The exact path then restores the decoder guards and supplies `B` to the
unguarded `s s`. Substitution at both `s` occurrences prefixes each copy by
`A[s]`; the earlier `A[l] r` is unchanged. The two pending supplies `t,u`
are consumed later and the independent terminal `P` is selected separately,
so neither can replace or erase this old-slot carrier. Guard contractions are
identity work outside the carrier. Internal work can decorate the payloads,
but cannot remove an already inserted `A` prefix. This proves the two-prefix
lower bound under the stated lineage/barrier hypotheses.

## Direct labelled trace

`depth/trace.py` replays three successive openings from
`field(0,candidate(0))`, using the existing `path`, `advance`, `B`, `D`, `P`
and exact round supplies. It records only the selected `P` and `B M` roots;
the existing `advance` assertions check each bare parallel reduction. The
five initial `B` sites are

    010011010001, 0100110110, 0100110111, 10, 11.

For the unperturbed term, the ordered `A` payload charges on the carrier are:

| old `P` level | each `P` half | `br` of each half | `B M` carrier | `br` |
|---:|---|---:|---|---:|
| 0 | `[8]` | 9 | `[9, 8]` | 19 |
| 1 | `[68, 9, 8]` | 88 | `[88, 68, 9, 8]` | 177 |
| 2 | `[542, 88, 68, 9, 8]` | 720 | `[720, 542, 88, 68, 9, 8]` | 1,441 |

The corresponding next-level carrier is obtained by prepending `[s,p]`,
where `p` is the old selected-`P` binder charge and `s` is the `s`-supply
charge: `[68,9]`, then `[542,88]`, then `[4334,720]` in the four-level
reference run. Consequently the selected-P bracket charges are

    9 → 88 → 720 → 5,776,
    p_(n+1) = 8 p_n + 16.

Counting integer leaves rather than brackets gives the independent mass
check `19 → 177 → 1,441 → 11,553` and
`mass_(n+1) = 8 mass_n + 25`. The larger-than-four growth is therefore not
an artefact of a generic two-binder source; it occurs on this exact one-binder
path. It remains only a local replay, not an approved/minimizing collision.

## Perturbed-label falsification attempts

The same trace was run after wrapping the live initial `B` label at site
`010011010001` by one synthetic `A` or `R`, and after wrapping unrelated
terminal site `11` by `A`.

* Live `A` wrapper: `P` carriers are `[8,0]`, `[74,10,8,0]`,
  `[590,96,74,10,8,0]`; bracket charges are `10,96,784`, with the same
  recurrence `p' = 8p+16`. `B M` charges are `21,193,1,569`.
* Live `R` wrapper: the same two new outer `A` prefixes are added, while the
  synthetic `R[0]` remains as the terminal suffix. This confirms that the
  two-prefix lower bound is independent of the marker kind already present;
  it does **not** show that an `R` can be generated on the actual carrier.
* Unrelated terminal `A` wrapper: all carrier sequences and charges are
  unchanged through three levels, as expected from the closed-slot barrier.

These perturbations are label tests, not reachable alternate reductions. They
falsify neither the local lower bound nor the global candidate; they do show
that the two-prefix conclusion is not relying on the default preorder labels.

## Limits and unproved dependencies

1. The trace does not verify candidate-v2's controller/interpreter, approval,
   key gate, minimizing status, `P =β b(K)`, or a first switch into a print.
2. The formula `A[s] A[l] r` applies to a designated surviving lineage. A
   common reduct may erase/replace the marked occurrence, or an unselected
   short-side step may alter its history; no global residual rectangle or
   first-switch transport lemma is proved here.
3. The trace's exact `8p+16` recurrence is for this canonical finite control.
   For arbitrary interior work only the structural two-prefix lower bound and
   the nonnegative-mass one-binder estimate are justified; do not promote the
   measured recurrence to all approved records.
4. No Lean test was needed. No repository files, branches, issues, builds or
   public records were changed. The publication freeze is intact.

## Reproducibility

From any shell with the pinned checkout available:

    python3.12 hourly/20261226-2316/depth/trace.py

Private evidence hashes:

    trace.py   be7a09400bf86a19402d9f126e6934f2ddb44f5af025cb2d051172aacd5c6ed8
    trace.json 2ca23469b7f7a82cf59072bb19fc5bcc79583c6f969ff685f0edfd61418f02ea

Released to the coordinator with no retained ownership.
