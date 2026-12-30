# H27-0017 · Same-origin fork at the d selector

27 December 2026 · #150 · Q001 · base `2d6fe3160a8816a06a16f183d0a870122a509a89`

## Question and scope

The previous H26-2316 graph test required a common-word substitution
`W = w[a]`, `W' = w[b]` on one actual ancestry.  The handoff asks whether the
old path's d contraction can defeat that coupling: its labelled result has two
identical d-binder payloads under an `R` and an `A`, with the original d-body
occurrence between them.  I used the pinned `payments.py` /
`padded_minimum.py` controls only, with no repository edits, build, Lean run,
or controller/minimizer claim.

## Verdict

**A one-sided cut is impossible at this actual contraction when the two
brackets have the same binder origin.  Different tails are possible, but only
through their own independent origins.**

The two equal payloads are not two unrelated syntactic copies.  They are the
result and argument marks of one β contraction, both carrying the same source
`lambda d` binder word.  A valid substitution square changes both payloads
together.  It may change the body-occurrence and operand tails independently.

This gives a coupled condition for the graph argument, but not a global
exclusion: the condition must be transported along one surviving residual
carrier, and a later reduction may erase that whole carrier or copy it.  It
does not permit an `R`/`A` split with different d-binder origins.

## Actual labelled reduction square

After the first two selected old-path rounds of `candidate(0)`, at the actual
address `000000`, the next redex is the third-binder redex

```text
                 (lambda d. d) D
app word = 6,    binder word w = 7 R[8 R[9] 10] 11,
                 body occurrence word m = 12,  D-root word e = 21.
```

The local labelled β step is not a schematic rewrite.  The control's
`advance` implementation uses the binder object once for the result mark and
again for every inserted argument mark (`padded_minimum.py:51-58,61-77`).  It
therefore produces exactly

```text
6 R[w] 12 A[w] 21
```

namely

```text
6 R[7 R[8 R[9] 10] 11] 12 A[7 R[8 R[9] 10] 11] 21.
```

For two label assignments `a` and `b` to that same original binder, the
commuting square is

```text
       ((lambda d.d)^w D^e)[a]  --beta-->  6 R[w[a]] 12[a] A[w[a]] 21[a]
                 |                                      |
                 | same assignment change              | same assignment change
                 v                                      v
       ((lambda d.d)^w D^e)[b]  --beta-->  6 R[w[b]] 12[b] A[w[b]] 21[b].
```

The private check instantiated `w[a] = 101` and `w[b] = 202`; the two output
words were respectively

```text
6 R[101] 12 A[101] 21
6 R[202] 12 A[202] 21.
```

The proposed one-sided output

```text
6 R[101] 12 A[202] 21
```

is neither side of this square and cannot be produced by this one contraction
with one binder origin.  It would require editing the labelled residual after
the contraction or assigning two origins to the one `lambda d` binder.

## What is and is not coupled

The source origins are visibly distinct:

| component | origin | consequence |
|---|---|---|
| `R[w]` | result residual of the selected `lambda d` | shares `w` with every inserted copy |
| `A[w]` | argument inserted at the bound `d` occurrence | shares `w` with `R[w]` |
| `12` | the original body occurrence `d` | may have a different assigned tail |
| `21` | the supplied `D` operand | may have a different assigned tail |

Changing only the last two labels in the check gave the actual output

```text
6 R[7 R[8 R[9] 10] 11] 301 A[7 R[8 R[9] 10] 11] 401,
```

so “the two d payloads stay synchronized” must not be strengthened to “the
whole word has one tail.”  The strongest valid local condition is:

> For one selected redex `(lambda d.M) N` with binder history `w`, every
> surviving residual carrier retains `R[w[sigma]]` and `A[w[sigma]]` (one `A`
> for each surviving bound occurrence) for the same side `sigma`.  The
> surrounding application, body-occurrence, and operand tails may be
> `q[sigma]`, `m[sigma]`, and `e[sigma]` independently.  Later copying or
> erasure acts on the entire carrier; it cannot change only the `R` payload or
> only the `A` payload.

Thus the old `Z` and `Y` path demands can be treated as a synchronized pair
when they descend through this d event.  Positive cycles found separately for
`Z` and `Y` are not enough unless they are witnessed on this same binder
origin and surviving carrier.

## Boundary control

Syntactic identity alone is insufficient.  A negative control with two
siblings whose bare redexes are both `(lambda x.x) I` but whose binder nodes
have distinct origins lets `advance` contract the left sibling only; the
right sibling is unchanged.  Therefore the coupling conclusion is specifically
about residual origin, not equal spelling or equal numeric mass.

## Checks and limitations

Command:

```text
python3.12 -B hourly/20261227-0017/fork/checks.py
```

Result: `PASS`.  The check verifies the exact address, binder/body/operand
origins, the two assignment squares, rejection of the mixed word, independent
tail changes, and the distinct-origin negative control.  It relies on the
existing `advance` assertion that the labelled output has the same bare term
as the corresponding parallel β reduction.  `checks.py` SHA-256:

```text
0f14784518d627a1acf9a4113232d17383a6eab6dd35187e1d264403071dd77f
```

This is a local labelled-control result.  It does not verify the full v2
controller/interpreter, approval schedule, separation, minimization, or any
fixed-point count.  It also does not prove that the coupled carrier survives
an arbitrary common reduct; whole-carrier erasure/replacement remains the
global residual obligation.  No minimization claim is made from this example.

## Release

All H27-0017 fork scope is released.  No repository paths, branches, shared
ledgers, or external records were changed or retained.
