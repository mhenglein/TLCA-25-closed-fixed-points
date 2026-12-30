# H27-0017 · One relay pays every mixed period

27 December 2026 · #150 · Q001 · base `2d6fe3160a8816a06a16f183d0a870122a509a89`

## Verdict

**Yes for the ordered periodic-graph test. Five ordinary `R π R` relay layers
suffice uniformly for every finite period made from arbitrary `Z/Y` blocks.**
The result is a symbolic path/positive-cycle construction. It does not assert
that the installed controller has a minimizing approved record, that a print
is a fixed point, or that Q001 is settled.

Four layers are not enough for this uniform construction: the all-`Z` period
has only length-two tokens, so a four-token edge has weight zero. The actual
four-layer control also leaves the all-`Z` graph certified while producing a
positive mixed cycle. Thus five is the minimum sufficient *uniform tile depth*
here, not a lower bound on every conceivable four-layer construction.

## Symbolic path language

Use the blocks from `phase/report.md`:

```text
Z = ARRRRRAA
Y = ARRARRAA
```

At one surviving original carrier, one ordinary closed `R π R` layer offers
the four outer tokens

```text
T = { RR, RRA, AA, AR }.
```

Inductively, a `k`-layer relay offers every concatenation of at most `k`
tokens from `T` at that same carrier. This is a language statement: each
layer prefixes one of the four tokens and keeps the old carrier. It does not
expand the `2^k` choices or materialize an exponentially large lambda term.
The finite closed control in `../joint/relaycheck.py` read back this shape for
layers 0 through 3 and found 1, 5, 21 and 85 distinct right-origin paths.

Define the block-to-token map

```text
τ(Z) = RR · AA · AR · RR
τ(Y) = RRA · AA · RRA.
```

Both encoded blocks are a four-letter rotation:

```text
τ(Z) = Z[-4:] ++ Z[:-4] = RRAAARRR,
τ(Y) = Y[-4:] ++ Y[:-4] = RRAAARRA.
```

More generally every block is `p RRA`, with `p` equal to `ARRR` or `ARRA`.
Therefore, for any finite mixed word `W = b₁ ... bₖ`,

```text
τ(W) = RRA · p₁ · RRA · p₂ · ... · RRA · pₖ
     = W[-4:] ++ W[:-4].
```

So repeating `τ(W)` is the same periodic word as repeating `W`, just with a
phase shift of four symbols.

## Uniform positive cycle

Repeat the token stream `τ(W)` five times and cut it into consecutive groups
of five tokens. Every group is a path available in one fixed five-layer relay,
and its symbol length is at least

```text
5 · min(|RR|, |RRA|, |AA|, |AR|) = 5 · 2 = 10.
```

The graph edge for such a path has weight `|v| − 8`, hence every edge has
weight at least `2`. All groups end at the same original carrier letter. If
`q = |τ(W)|` is the number of tokens in one period, the five repeats give `q`
edges, consume `5|W|` symbols, and return to the same phase modulo `|W|`.
Consequently they form a directed cycle with total weight

```text
Σ(|vᵢ| − 8) = 5|W| − 8q ≥ 2q > 0.
```

This applies to every finite `W ∈ {Z,Y}*`, including pure `Z`, pure `Y`, and
arbitrary mixed words. It is one ordinary relay term reused for all periods;
the period is only used to choose which already-available five-token paths to
read. No switch to a print or other changed payload is used.

## Finite direct controls

The existing small controls agree with the symbolic result:

| relay layers | period | graph result |
|---:|---|---|
| 4 | `Z` | `CERT`, potential maximum `3` |
| 4 | `Y` | positive cycle, weight `+8` in 3 edges |
| 4 | `ZY` | positive cycle, weight `+8` in 5 edges |

The direct period readback checked all 1,022 cyclic mixed patterns through
nine blocks for the four-letter rotation and five-token cuts. The separate
`demand.py` run found all 16 four-block `Z/Y` words at one original letter
(1,258 paths total). These finite checks support the symbolic argument but are
not its proof.

The neutral-frame closed control in `../joint/relaycheck.py` ends at the same
frame after every relay layer. Its `not tree(expected)` assertion is useful
context: the construction supplies a positive cycle separately for each
period, not one common complete binary fork. That distinction prevents this
result from being misread as a same-origin minimizer or as an exhaustive
fixed-point witness.

## Checks and limits

- `python3.12 -B checks.py` — **PASS** (`checks.log`).
- Readbacks: `demand.log`, `phase-controls.log`, and
  `../joint/relaycheck.log`.
- No Lean run was needed; no repository files, branches, issues, approvals,
  admission rules, builds or publication files changed.
- The result is conditional on the ordered `Z/Y` path model and the graph edge
  convention in `phase/report.md`. It does not verify the full v2
  interpreter/controller, minimization, gate acceptance, `P =β b(K)`, or a
  genuine switch. It only shows that a successful finite-period potential
  cannot exclude such a switch using this relay-path test alone.

## Release

All H27-0017 relay paths are released. Nothing in the repository or external
records was changed.
