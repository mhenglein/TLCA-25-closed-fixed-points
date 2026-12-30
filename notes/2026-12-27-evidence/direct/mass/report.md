# D26-2108/M · One-binder lineage mass replay

## Question

Does the high-multiplicity obstruction in B2 test 5 disappear when the
selected old start is required to be the actual one-binder

    B = λx. x M x D I (x x),   P = B B

with the exact second argument `B` and the exact `s` supply along the same
lineage? The target is the proposed fourfold ancestral bound
`M_(k+1) ≤ 4 M_k` for the ordered-prefix bracket mass used in B2 test 4.

## Route and source

I used the pinned repository at `779e9762f19ac47d5ebc4315a6453ad8c396325a`
and the existing labelled parallel-reduction controls in
`experiments/resolution/padded_minimum.py`, `payments.py`, `heights.py` and
`walk_words.py`. No repository files were changed.

The private replay is [one_binder_trace.py](../../../../experiments/dec27/direct/mass/one_binder_trace.py), and its
compact output is [one_binder_trace.json](../../../../results/dec27/direct/mass/one_binder_trace.json). It starts
with the exact closed term `field(0, candidate(0))`. It repeatedly applies the
existing eight-step `path(candidate(0), B, D, P)` inside the uniquely rebuilt
candidate old slot. Each step is applied by the existing `decorate` and
`advance` routines, which preserve the ordered prefix labels and perform the
selected parallel β contractions. The exact v2 construction hash supplied by
LB is `7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c`,
though this replay uses the already pinned repository control rather than
materializing the candidate installer.

At every level the round-6 selected redex has argument exactly `B`, and its
contraction creates a literal `P = B B` in the old decoder slot. In round 7
that literal `P` is selected. In round 8 the residual literal `B M` is selected.
The script asserts these syntactic identities before recording the labels.

## Result

The one-binder restriction does not imply the fourfold mass bound. The exact
bracket charges are

| nested old-slot level | selected `P = B B` binder charge | selected `B M` binder charge |
|---:|---:|---:|
| 0 | 9 | 19 |
| 1 | 88 | 177 |
| 2 | 720 | 1,441 |
| 3 | 5,776 | 11,553 |

The ratios for the selected `P` starts are approximately 9.78, 8.18 and
8.02. The ratios for the selected `B M` roots are approximately 9.32, 8.14
and 8.02. Every selected start uses the exact one-binder `B`, the exact
second argument `B`, and the exact `B M` successor. This is a concrete
counterexample to a generic claim that an actual one-binder start forces
`M_(k+1) ≤ 4 M_k`.

The relevant local events are also recorded by address. For example, at level
0 the selected old start is

    01001101000001001101

and its `B M` successor is

    0100110100010011010000.

At level 3 the corresponding addresses are

    01001101010011010100110101001101000001001101
    0100110101001101010011010100110100010011010000.

## Limits

This is a local syntactic replay. It does not prove that the source is a
genuine minimizing approved record, that its key passes the gate, that
`P =β b(K)`, or that the selected mismatch reaches a print. Therefore it does
not settle separation or Q001. It shows that the one-binder and exact-supply
conditions alone cannot repair B2 test 4's unresolved product bound. The
remaining route must use minimization, approval, the first-change condition,
or a stronger invariant tied to the same residual grid. A bounded replay is
evidence against the generic bound, not a result about all approved trials.

## Reproducibility

From the repository root, with Python 3.12,

    python3.12 direct/mass/one_binder_trace.py

The replay output SHA-256 is
`d37de2f58dc87d83bd3a709ba0d5733ca54960caf6608548ffd39ba3c06a6c22`.
The private script SHA-256 is
`ab0fb721fe27329f81caafe5b1bee3809710eefdb2896cb1cdccf61251706741`.
The imported repository files were checked at the pinned revision with hashes

    padded_minimum.py  a77a58aabd23240c46b5fd21b8e5623cf2569e659958fdc7a14211c36368291f
    payments.py       e960aecd3e8a470d93540e165fd72a734681ea1028d59122d812647dcdbd71e1
    heights.py        0864138174a7c479f716323ef2435d75529ece6334324e6a4dc8bedd830d6b32
    walk_words.py     9ac905ab4da5df572c4a480262a5e92109e8bf88f9695736a008bd387a15d281

No Lean test was needed. No repository path, branch, issue, candidate, or
publication state was changed. This review is released to C0 with no retained
ownership.
