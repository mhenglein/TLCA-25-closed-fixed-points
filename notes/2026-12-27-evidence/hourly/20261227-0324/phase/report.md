# Phase-frequency referee report

27 December 2026, H27-0324. Private review of `central/graph.md` and
`central/Phase.lean`, on main `2d6fe3160a8816a06a16f183d0a870122a509a89`.
No repository, issue, branch, or publication files changed.

## Verdict

The sharp local frequency statement is **PASS under the graph-walk and
visible-route premises in `graph.md`**. For a fixed stream period and a fixed
response policy, `Phase.frequency` applies to the actual finite walk. It allows
arbitrary nonnegative beta response lengths, including responses longer than
the alpha suffix, and it does not require the path to be simple. The only
size premise used by the theorem is `a ≤ 9` on each alpha suffix.

The window consequence is also valid with one phase qualification. A hit with
`a = 9`, `b = 0`, and `d' mod 8 = s+1 mod 8` is a nine-letter alpha route that
starts at stream phase `s`. This follows because `d` includes the initial R,
so after the zero-length beta replacement the route position is `d'-1` and
the nine letters begin at `d'-1` modulo eight. Therefore a positive hit count
for each `s = 0,...,7` realizes every length-nine window of the chosen
constant period.

Running the argument on the two permitted constant periods

```
A = ARRRRRAA
B = ARRARRAA
```

realizes eight windows for `A` and eight disjoint windows for `B`, hence 16
windows in total. Running it on a mixed period `AB` gives a hit at offset 3
modulo eight. Since the phase is tracked only modulo eight, its actual phase
modulo sixteen can be either 3 or 11. The two possible additional words are
`RRRAAARRA` and `ARRAAARRR`, so at least one of them is forced. The same
argument can be run on `BA` if the residual construction supplies that period
as a separate route.

Under the longest-matching beta policy, `b = 0` means that the selected
`beta_z` has no nonempty route matching the next stream symbol at that phase.
Thus each forced alpha window has a witness node `z` with no matching beta
initial bracket **at that phase**. A phase-independent claim that the beta
word has no matching initial bracket anywhere is stronger and does not follow.

## Checks and limitations

`Phase.lean` compiles through the private Lean slot without `sorryAx` after
the modular-credit repair. Its `frequency` theorem is an arithmetic result
about a `Walk`; it does not construct the walk or prove the residual
factorization. The ordinary obligations remain those already stated in
`graph.md`: the long route must factor through a definite fresh `z`, every
replacement must be a compatible beta route in the same support, and the
chosen sequence of A/R blocks must exist in the actual marked residual.

The finite graph has finite vertices, while the collection of route-labeled
edges can have parallel edges. The positive-cycle inference is applied to the
actual finite walk, whose alpha edges satisfy `a ≤ 9`; no bound on arbitrary
unused graph routes is needed. Oversized beta responses only increase the
required number of zero-response hits. Repeated vertices are exactly what
permits the cycle extraction and require no return after one period.

This is a necessary diagnostic for the conditional minimizing-trial argument.
It is not a separation proof, a coverage proof, or a classification of Q001.
