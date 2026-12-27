# D26-2108/M · Successive-opening affine recurrence

## Question

Can the exact successive `P` openings refute the proposed eightfold affine
recurrence when the opening is the actual one-binder

    B = λx. x M x D I (x x),   P = B B

with its exact second argument and supply, including the guards and the two
final pending supplies in `D`?  I distinguish original integer-leaf mass from
the repository's bracket charge throughout.

## Route

Starting from the exact closed `field(0, candidate(0))`, I replayed the
existing `path(candidate(0), B, D, P)` for four successive openings in the
uniquely rebuilt candidate slot.  The unmodified controls are the pinned
`experiments/resolution/padded_minimum.py`, `payments.py`, `heights.py`, and
`walk_words.py` at `779e9762f19ac47d5ebc4315a6453ad8c396325a`.  The path
asserts at every opening that round 6 supplies the exact `B`, round 7 selects
the literal `P`, and round 8 selects the resulting literal `B M`.

The exact path handles the r-supply guards in round 6 and marks the old `P`
and terminal supply separately in the last two rounds.  Thus the replay does
not replace `t,u` by free placeholders or omit pending guards; they remain in
the closed decoder term and are consumed by the repository path.  After each
eight-step path I re-anchored at the unique next candidate slot.

For a word `w`,

    letters(w) = number of integer leaves in w
    brackets(w) = charge(w)

where `charge` is the repository's recursive `A`/`R` bracket count.  These
are intentionally different: wrappers change bracket mass without changing
letter mass.

## Default replay

Let `p_n` be the mass at the selected `P` root and `m_n` the mass at the
selected `B M` root at opening `n`.  The first four openings give:

| n | `p_n` letters | `p_n` brackets | `m_n` letters | `m_n` brackets |
|---:|---:|---:|---:|---:|
| 0 | 19 | 9 | 39 | 19 |
| 1 | 177 | 88 | 355 | 177 |
| 2 | 1,441 | 720 | 2,883 | 1,441 |
| 3 | 11,553 | 5,776 | 23,107 | 11,553 |

Every listed transition is exact in this local replay:

    p_(n+1)^letters   = 8 p_n^letters   + 25
    p_(n+1)^brackets  = 8 p_n^brackets  + 16
    m_(n+1)^letters   = 8 m_n^letters   + 43
    m_(n+1)^brackets  = 8 m_n^brackets  + 25.

Also `m_n = 2 p_n + 1` for both mass choices in this trace.  The offsets are
therefore not a ratio artifact: they are constant at each actual successive
opening.  The earlier apparent high-multiplicity obstruction remains (the
factor is eight, up to a fixed offset), but it does not invalidate the
parent's exact affine recurrence.

## Varied initial interiors

To test whether the offsets were caused by default labels, I perturbed the
initial closed term at each of its five syntactic `B` sites, one at a time.
I tested both (a) one extra `A` wrapper, changing bracket mass only, and (b) one
extra integer leaf at the live first site.  The four non-live sites did not
enter the selected lineage in this replay.  The live-site results were:

| perturbation | `p_0` (letters, brackets) | `p_1` | `p_2` | `p_3` | `m_0` (letters, brackets) | `m_1` | `m_2` | `m_3` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| one `A` wrapper | (19,10) | (177,96) | (1,441,784) | (11,553,6,288) | (39,21) | (355,193) | (2,883,1,569) | (23,107,12,577) |
| one integer leaf | (20,9) | (185,88) | (1,505,720) | (12,065,5,776) | (41,19) | (371,177) | (3,011,1,441) | (24,131,11,553) |

The same offsets hold after either perturbation:

    P:  letters +25, brackets +16
    B M: letters +43, brackets +25.

For example, the wrapper case has `p_0^brackets=10` and
`p_1^brackets=96=8·10+16`; the integer-leaf case has
`p_0^letters=20` and `p_1^letters=185=8·20+25`.  This is evidence that the
interior decorations copied at the second opening contribute a fixed
constructor constant, while the inherited `l,r` mass is the part multiplied
by eight.

## Verdict

I found no counterexample to the exact eightfold affine recurrence.  The
stronger one-binder/exact-supply condition does not reduce the factor to four;
instead, the local successive openings support the following sharper form:

    next-left-letter-mass  = 8 * current-left-letter-mass + 25
    next-left-bracket-mass = 8 * current-left-bracket-mass + 16

for the selected `P` lineage, with corresponding `B M` offsets `43` and `25`.
The varied-label replay makes the fixed-offset part robust to the tested
initial interior changes.  This is still a bounded syntactic replay, not a
proof for every approved/minimizing record: it does not establish key
approval, minimality, `P =β b(K)`, or separation.  The first missing step for
the global claim is an ordinary derivation that the same constructor counts
and copied-right-`B` invariant hold for every admissible approved lineage,
rather than just this exact closed path.

## Reproducibility and release

From the repository root (Python 3.12):

    python3 direct/mass/varied_labels.py

Private evidence:

    varied_labels.py    ccf3036c8c43b9f665a574ef526f88c4dea6d4e44961e4ea0da79d4018fccd47
    varied_labels.json  6195cd420ddba256fcd4cf3a0e8d8c434b037e1e68a19b72d4792919740550aa

The earlier one-binder evidence is preserved in `report.md` and
`one_binder_trace.json`; no repository, branch, issue, candidate, or
publication state was changed.  This follow-up is released to `/root` with no
retained ownership.
