# H27-0728 twins report: BB R/A coupling on the old line

Date: 2026-12-27 07:28 London
Base: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Scope: private finite provenance probe only. No repository files, Lean builds,
issues, branches, pushes, or external writes were made.

## Question and setup

The question was whether the `R` emitted by the original v2 `B B` firing and
the `A` carried by the next `B` operator can be separated by copying,
supplying, or consuming a containing redex, when the `B B` is the designated
old `s s` line. The independent `x x` terminal in `B` was not selected.

To make the old-line origin literal, the probe starts with

```text
((lambda s. s s) B)
```

and fires that supply once, obtaining `P = B B`. A passive tag is appended to
the immediate lambda word of the left `B`, then the root `B B` is fired. The
tag therefore identifies the same BB firing in both its result `R` and its
substitution `A`; it is not a fresh mark on the terminal `x x`.

## Evidence

`canonical_marker.py` reproduces the following selected heads from the old
line, using the ordered-history reducer in
`experiments/resolution/padded_minimum.py`:

```text
old-line supply: bare=P; BB binder word= (3, A[(1,)], 5, TAG)
BB: head ""
BM: head "0000"
i:  head "00000000"
l:  head "0000000"
d:  head "000000"
```

At the BB endpoint the root word is

```text
[0, R[1], 2, R[3, A[1], 5, TAG], 6]
```

and the next BM operator (path `00000`) carries

```text
[11, A[3, A[1], 5, TAG], 4, A[1], 5]
```

Thus the BB `R` and the next-operator `A` are syntactically distinct
emissions, but they contain the same BB binder tag. The tag is not merely
being inferred from a matching bare word.

The tag-containing bracket counts after the successive canonical events were:

| after event | R brackets | A brackets | observation |
|---|---:|---:|---|
| BB | 1 | 4 | BB `R` plus its copied `A` emissions are present |
| BM | 2 | 12 | BM's `R` wraps the BB `A` payload; copying increases A occurrences |
| i | 3 | 12 | consuming the BM operator promotes the payload into the new R history |
| l | 4 | 10 | some A occurrences are consumed, but the BB tag remains nested in R |
| d | 7 | 13 | both the outer BB R and nested tagged history remain |

This gives the strongest finite local result: along the actual old-line
`BB → BM → i → l → d` spine, the allowed copy/supply operations preserve the
whole tagged package, while the first consuming binders may remove individual
`A` occurrences only by retaining the same tag inside an `R` payload. No
separation of the two tagged emissions was observed in this spine.

## Adversarial context attempt

`context_search.py` generated 266 small one-hole lambda contexts (including
identity, erasing, supplying, and duplicating contexts) and attempted a
breadth-first search through four single-redex continuations, excluding the
post-BB `x x` branch. It did not complete before the coordinator's stop
request; the process was interrupted inside `advance` while exploring a large
copied term. Result: **UNKNOWN**, not a negative result and not evidence for a
global invariant. No counterexample was obtained before interruption.

## Verdict and limits

**Conditional local coupling only.** In the explicit old `s s` supply and the
first five canonical events, a containing operation that treats the BB
contractum as one surviving argument either carries both emissions, copies
both, or erases the entire package. Internal `i/l/d` consumption can change
which bracket carries the marker, but the marker is retained in the surviving
history. This supports retaining a paired-history invariant for this narrow
spine.

It does **not** prove that the two emissions have one physical host in the
shifted `A₀` endpoint, nor uniqueness of a source region. They start at
different syntax nodes, and a complete shifted-square argument must still
show that the actual residuals cannot be directed through different surviving
slots. The unfinished context search leaves copying/supplying by a genuinely
containing redex open. This report must therefore not be promoted to a solved
claim or a counterexample.

## Release

All private scratch ownership is released at 07:34 London. Parent `/root` may
use or discard `canonical_marker.py`, `context_search.py`, and the evidence in
this report. No path in the repository is claimed.
