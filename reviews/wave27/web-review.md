# Independent skeptical review of the W27 bridge

27 December 2026. Scope: `bridge/report.md`, its cited multiple-arrow,
common-output, erasure-counts, A019/A111 and ParameterCut records, and the
four bridge Lean inputs. This is a review of the bridge, not an endorsement of
Q001 being solved.

## First verdict

**PENDING, with a useful conditional result but no completed proof.** The
finite-support transfer is mathematically plausible and closely follows the
finite-core arguments in `notes/resolution/common-output.md` §2 and
`notes/resolution/multiple-arrows.md` §4. However, the bridge never supplies
the key instantiation that turns those arguments into the actual `C_n`, `M_n`,
`T_n`, `A_n` construction. The web projection and recursive no-hit compiler
are also cited as ordinary arguments rather than independently checked. The
truth-token step is plausible once exact interpretation equality is granted,
and #194's `uniformPower` theorem really does provide the needed one-way loss
transfer, but neither closes the semantic gap nor yields beta equality.

## What the Lean files actually establish

* `Stage.lean` **passes**. Its `ordinary`, `halt`, and `overflow` theorems
  check the literal lambda-beta transition, fixed reply, and oversupply
  identities. They depend on `propext` and `Quot.sound` only.
* `Carry.lean` **passes**, but `HistoryCarry.Stage.cut` assumes the important
  facts as fields: a finite list `pool`, closure `orbit pool`, the size bound,
  and `small : le x (M n)`. It proves a conditional finite-pool repetition
  lemma; it does not build that pool from the bridge's multiple-arrow web.
  Its inventory uses `propext`, `Classical.choice`, and `Quot.sound`.
* `StageFirst.lean` has an unsolved `passSplit` goal. Its printed downstream
  declarations contain `sorryAx`; this is an abandoned failed attempt, not
  evidence for the bridge.
* `Probe.lean` is an API probe with unknown identifiers. It supplies no
  mathematical evidence.

Thus the checked pieces are real local identities, but neither the recursive
compiler nor the semantic support transfer is formalized by these inputs.

## Main gap: finite-support transfer

The report's best idea is the following conditional route. Start from a
finite membership support (A_s), carry it through

`L_n = A_n · T_n^n`, `A_(n+1) = L_n · H`, and
`B_n = C_n · A_n`,

then use rank descent outside a finite core to obtain finitely many possible
whole values. Pigeonholing the values (A_n·T_n^j) gives a repeated segment;
the ordinary syntax then sends the oversupplied segment to `u_n`, hence to
`f(Σ)`. This is a sensible extension of `common-output.md` §2.

The missing proof obligation is concrete: construct a finite `D` and prove
that it satisfies the hypotheses of `Carry.Stage.cut` for the actual semantic
objects. In particular, the bridge must state and prove:

1. what `V`, `le`, `app`, `f`, `M`, and `C` are in the multiple-arrow model;
2. that every `A_n` and every intermediate `A_n·T_n^j` lies in one finite
   `D`, even though the arguments `T_n` change with `n`;
3. closure of `D` under all applications used by the carry, including `H`
   (and the relevant `J`/domain tests), not merely closure of result edges;
4. that all finite domains and results needed by an application witness are
   retained, with legality and the rank-decrease hypotheses preserved; and
5. the `small`/`M_n` inequality and the stage laws used by `Carry.Stage.cut`.

The sentence “collect the finite core and all tokens obtainable by following
result edges” is a promising construction, but it is not itself a proof of
these five points. Multiple-arrow application has domain conditions as well
as result tokens, so a support containing only observed results is not enough
without an explicit finite-support lemma. Once this is supplied, the
pigeonhole calculation appears sound; until then the report's conclusion

`⟦entry⟧ = Z = ⋃ k, f^k(Σ)`

is conditional rather than established.

## General-web projection

`multiple-arrows.md` §4 gives an ordinary finite-positive-witness projection
from an arbitrary web to a completion of a finite core. That argument is
relevant, and the report is right that it need not preserve an arbitrary
intersection. But the report applies it to every selected token of
`C_s M_s`, not just the least-term witness used in the cited note. It should
spell out, for each selected token, that:

* all clauses read by the application and abstraction derivations, together
  with their domains and results, are in the retained finite core;
* the projection is identity on the selected old token and preserves/refects
  each membership step for the closed terms `W`, `F^k W`, `C_s M_s`, and the
  carried terms; and
* the finite-pool/rank argument remains valid after completion, with no hidden
  use of a uniform completion for infinitely many tokens.

The cited §4 is an ordinary argument, not a checked theorem, and its displayed
application is narrower than the bridge's claim. This is a repairable gap,
but it is the central semantic gap.

## Recursive history and no-hit logic

A019/A111 justify the general totalizer/recursion-theorem mechanism and the
first-hit style of finite-stage assignment. They are explicitly ordinary
syntax arguments in their reviews. The bridge adds two simultaneous hit
families: cross-row meetings and hits on members of `S`. `Stage.lean` checks
what happens after a text has already been supplied; it does not check the
compiler, the bounded proof schedule, `r_n` canonicalization, or the claim
that a late hit can always be pulled back to a stage with distinct/nonzero
roots. The narrative is plausible, but a short standalone “first hit is
impossible” lemma should be written with the mixed cases (prior merger,
zero-root, and different times) explicit. This is a second unverified
ordinary step, not a Lean failure of the local identities.

## Truth token and the #194 connection

The truth-token implication is sound in outline if the missing equality
`⟦x⟧ = Z` is available. The exact semantic chain should be stated:

1. if `o x b` loses `b`, assign `b` the empty set and each other free name
   `{θ_i}`; `erasure-counts.md` §2 gives `θ_i ∈ ⟦o x b⟧`;
2. prove `Z ⊆ ⟦m⟧` from `Σ ⊆ ⟦m⟧`, monotonicity of `f`, and `F m =β m`;
3. monotonicity in the input transfers `θ_i ∈ ⟦o x b⟧` to
   `θ_i ∈ ⟦o m b⟧`; and
4. use the converse direction of the truth-token lemma to recover an actual
   reduct of `o m b` without `b`.

Because `o` and `x` are closed, no extra free-name issue arises in this
application; if the report intends abstraction over additional markers, it
must state the fresh-variable/substitution step. The general truth-token
semantics in `erasure-counts.md` are ordinary model reasoning; the restricted
Lean reflection check there does not formalize the whole family of completed
webs.

The connection to PR/#194 is genuine but limited. The checked `uniformPower`
theorem says that for every closed `F` there is a fixed `m` such that, for a
given observer and a loss witness at `m`, some depth `n` works uniformly for
all closed `v` and both open substitutions `x,y` at
`o (F^(n+1) v)`. A complete history supplies the required predecessor, so this
does transfer a loss at `m` to every history entry (with the stated off-by-one
handled by using the exact `n+1`). It does **not** prove that history entries
interpret as `Z`, that the iterate is fixed, or that different entries are
beta-convertible. `finiteTest` from the same work is a separate conditional
finite-count test and is not a replacement for the support-transfer lemma.

## Bottom line and next falsifier

The bridge is a meaningful conditional semantic indistinguishability result,
not a solution of Q001. Equal interpretations in multiple-arrow webs do not
identify beta classes, and infinitely many computable histories do not imply
infinitely many fixed points. The next decisive repair is an explicit finite
support/closure lemma instantiating `Carry.Stage.cut`, followed by the
finite-witness projection for arbitrary webs. If either cannot be stated with
all domain/result clauses retained, the proposed `Z` equality fails at that
point. Even if both pass, a separate beta-level invariant is still needed to
turn the construction into a contradiction to a finite fixed-point count.
