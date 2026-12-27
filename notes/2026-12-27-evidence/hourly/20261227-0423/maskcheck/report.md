# Masked endpoint and closed-zero provenance review

H27-0423, private review of `central/square.md` and `central/live.md` at base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. I read the residual-grid and
wrapper arguments in `notes/resolution/{padded-minimum,heights,retained-key}.md`.
No repository files, branches, issues or external records changed.

## Verdict

**PENDING, with a conditional positive result.** The masked endpoint argument
is valid if the previously proved one-wrapper linearity statement is used as
an explicit hypothesis and the projected path is restricted to exterior
redexes. Under those conditions, masking the wrapper by one fixed fresh atom
commutes with every selected exterior contraction, and appending the same
continuation gives one literal open endpoint. The present `square.md` states
this conclusion but does not yet spell out the substitution/position lemma
that makes the claim literal. The residual identity `A_j/B_j=A_(j+1)` alone
only gives a residual comparison of the full terms. It does not by itself
show that the list-only restrictions have the same redex positions after the
wrapper is erased, or that all masked contexts use the same free/bound atom.

## Masking the incoming wrapper

The exact useful lemma is the following. Let `E_j[-]` be the list exterior
with the one incoming old wrapper replaced by a hole, and let `W_j` be the
actual closed wrapper. Suppose a selected residual script `R_j` has no step
inside the hole, every operator and occurrence selected by `R_j` is in the
exterior, and the exterior template uses the hole linearly. Then, for any
term `X` that is capture-safe in the fixed context,

```
E_j[W_j] --R_j--> E_(j+1)[W_(j+1)]
E_j[X]  --R_j--> E_(j+1)[X]
```

with the same de Bruijn output after the same idle slots and the same residual
selection order. The proof is induction on the serialized contractions.
At a contraction outside the hole, substitution is a homomorphism in the
hole. A contraction whose argument contains the hole is harmless only when
linearity guarantees one occurrence and the operator does not inspect the
argument's head. A contraction inside the hole must be omitted from `R_j`.
Thus `W_j` may receive internal work on the full path, but that work has no
effect on the masked exterior. The linearity/sort argument in `heights.md`
supports exactly this, since the tracked wrapper is used once and its payload
can reduce only internally. `square.md` should cite that lemma here and
define one common fresh free atom, with alpha/de Bruijn normalization, for all
`M_j`.

Once this lemma is supplied, the claimed common `N` follows by composition.
Take the fixed exterior restriction from `M_(r-1)` to the chosen printed
root, then prepend the restricted paths `M_s ->* M_(r-1)`. Because the same
masked atom is used and all steps avoid its hole, each composite has the same
syntax `N`, not merely a beta-equivalent term. This remains true if the full
paths differ by work inside the actual wrappers, because that work is omitted
before masking. Without the no-hole-step and linearity premises, a wrapper
can be copied, erased, or used to create a different exterior redex, and the
literal common endpoint does not follow.

There is a second bookkeeping point. If “fresh inert variable under the list
 binder” means a free variable, its de Bruijn level must be fixed relative to
the common outer context. If it means a bound list variable, the same binder
must be shown to occur at the same depth in every `M_j`. Otherwise the terms
are only alpha-related presentations. This is a routine repair, but it should
be stated before claiming a literal `N`.

## Marked words inside closed zeros

This part passes under the stated definition. If `Z` is closed and no reduct
of `Z` has a lambda at its root, then every reduct of `Z` has the same zero
property. A beta step strictly inside `Z` stays under its root context. A
substitution inside `Z` can use only variables bound in `Z`, because `Z` is
closed. Hence a marked syntax node or history letter inside `Z` remains in a
descendant of that zero. If a redex above `Z` substitutes the whole current
argument, each copied occurrence is a separate reduct of `Z`, so the mark is
inside one copied closed zero. If the redex erases the argument, the mark has
no descendant. No step can expose the marked node as an exterior constructor,
and a zero cannot be consumed as an operator because its root never becomes a
lambda.

This proves confinement of marks through copies and internal substitutions.
It also justifies the branch cost argument's “at most one selected copy on a
nested zero chain” statement. It does **not** prove that a marked node survives
every arbitrary continuation. Erasure may remove it, and duplication may
produce several disjoint copies. A common residual join or a conditional
statement about a retained marked print is still required. The stronger
sentence in `live.md` saying that a particular host remains in every further
reduct should be read with that quantifier restriction.

## Remaining obligation

To promote the square argument from conditional to verified, add a short
ordinary lemma with the three premises above, instantiate it for the actual
`B_s/A_s` exterior projection, and state that all `M_s` use the same fixed
hole in the same context. Then the common masked endpoint and the closed-zero
mark confinement are sound. The source-site/live-word bridge and the
edge-to-witness count remain separate obligations in `live.md`.

Status: **PENDING**, no concrete counterexample to the masked construction
under the linear exterior hypothesis, but the literal endpoint is not yet a
consequence of the current text alone.

## Revised verdict after `interfaces.md`

The masked-endpoint part is now a **conditional PASS**. `interfaces.md`
introduces one fixed open edge `μ_s`, states the hole-substitution induction,
and composes `μ_s` with one fixed continuation `ν` from `M_(r−1)`. Given the
project's literal marked-corner identity and the §4 linearity invariant, this
does produce the same masked syntax `N` at every layer. The earlier concern
about silently comparing unrelated beta-equivalent endpoints is addressed.
The closed-zero paint invariant also passes. It correctly handles internal
steps, copying and erasure, and only claims descendant confinement, not
survival in every reduct.

The overall source-site bridge remains **PENDING** for one concrete reason.
`Live.liveStep` is a word theorem. In `interfaces.md`, `hB` is described as a
word table for freshly numbered `u_(k−1)` and is explicitly extended by
singleton words for unused numbers. The call with `site` therefore proves

```
Via (subst hB field) [] t
```

even when `site` has no corresponding syntax position in `u_(k−1)`: an
arbitrary extension can assign `hB site` a singleton. The `align` hypothesis
only equates route languages at that word. It does not establish a residual
position map or a descendant of the marked current site. The sentence that
“their positions in `u_k` agree by the common marked corner” is the missing
lemma. It must state a physical residual-position relation, prove that the
site used by `liveStep` belongs to the domain of the predecessor table, and
show that `G_(k−1)=B_(k−1);G_k` maps that same position into the predecessor
field. Word equality, route equivalence and arbitrary singleton extension do
not imply this.

Consequently the revised status is **PENDING, with the masked endpoint and
closed-zero confinement passed conditionally**. To close the remaining gap,
replace the arbitrary table extension in the live-step instantiation by an
explicit marked residual-position map (or add a theorem that every chosen
`site` has a surviving predecessor position). The numerical `Frequent.lean`
checks do not address this physical-position implication.
\n+## Final finite-support check
\n+The new finite-support section and `Support.lean` close the dummy-table
objection under their stated conditional premises. The domains `Us`, `Mid`
and `Prev` are finite images of actual syntax paths. `supportStar` preserves
`Supported` through the real scripts, so `bSupport` concerns the actual
endpoint table produced by `B_(k−1)`, rather than an arbitrary singleton
extension. `actualStep` first derives `Mid site` from `fieldSupport`, then
returns `Prev t` together with `Via (hB site) [] t` and
`Via (subst hB field) [] t`. The predecessor letter therefore comes from a
real predecessor-domain node and contributes directly to the composed
predecessor field. A dummy table entry cannot pass this finite-domain check
unless its letter is itself in `Prev` and is a genuine contributor.
\n+This is a **PASS for the finite-support/dummy-table lemma**. It remains
conditional on the ordinary v2 grid premises that the tables are the actual
three script endpoints, that `align` is the residual-square route identity,
and that copied `u_k` positions are identified by the stated syntax-path
relation. `Support.lean` does not prove those grid facts, but it removes the
arbitrary-unused-number gap. Overall status remains conditional rather than a
full Q001 proof.

## Final depth/frequency check

The two-sided deletion argument is arithmetically sound under the stated
`depthAllowance` premise. An interval of `W+1=2nB+1` indices loses at most
`2nB` indices, so an `a*` remains; an undeleted member of any frequent-index
set has at least `B` members on each side. With `Nmax=2n^3` and the displayed
strict margin, the `p=9` window bound follows (indeed with ample slack), and
`W<b` gives the required in-range and tail inequalities. The product
`(2B+1)(B+1)>2^n` is also correct for both parities of `n`.

The common-extension claim is a conditional **PASS**: the note explicitly
uses one fixed print/extension and the whole E-chain, so the `(a,k)` positions
are distinct by field depth or layer, provided the preceding common-print
lemma really realizes every stated `T(k,a)` in that same extension. The
remaining quantifier condition must be kept explicit: the frequent sets and
`a*` must be formed from a canonical, stream/policy/starting-route-independent
`T(k,a)` before the live walk is chosen. If “mixed path” makes `T` depend on
those later choices, the note's sentence that `a*` is chosen beforehand does
not prove the needed independence, and the two-sided conclusion is only
**PENDING** until that bridge is supplied. Under the stated stationary-charge
and common-print premises, no separate arithmetic or simultaneous-extension
counterexample remains.
