# Keeping the input out of operator position

22 December 2026 · [Question #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Projection check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7932635162)

## One missing rigid term suffices even for abstraction outputs

The [two-colour proof](covered.md) prevents a recursive child from firing at its boundary by proving that the child cannot reach a binder. Sometimes the position itself prevents any such application. This removes the zero-output assumption in that case.

Let F be closed and m a reduct of F z for a fresh z. Assume both conditions below.

* Every reduct of m contains z free.
* In every reduct of m there is no subterm z U with z the designated free variable. This includes occurrences under binders.

Suppose some closed v and closed rigid A satisfy (C) of [covered.md](covered.md#claim). In full, from every reduct of F v we can reduce further to a term with no literal A anywhere. Rigid means each one-step reduct is the same term up to α. Then the closed map obtained by abstracting t in

    D_t = λu p d. m[d A t d / z],             X(t) = D_t A t D_t

injects all closed β-classes into the actual fixed classes of F. As in [the driver definition](left.md#the-driver), d is bound intentionally and the other names are fresh.

**Proof.** The three head steps give X(t) →* m[X(t)/z]. Use the halves, calls and finite trees of [the reduction grammar](left.md#all-finite-reducts-including-reductions-under-partially-supplied-binders). Keep a parse, even when the term has several parses. If a template is the variable z itself, a resulting unary node can just be identified with its child.

The only place where that grammar relied on a zero child was a redex with the child as its operator. Such an application would already show a subterm z U in the current template. Consequently every step inside an instantiated template is either inside one child or projects to a step of the template with z free. The same holds in a half, where d is bound and a pending d A t′ d cannot reduce at its head. The last head step plugs the right half into those pending calls. This preserves the grammar by induction on the old parse. Children remain closed even if they can become abstractions.

Mark the pending A occurrences of each parse at a putative common reduct in red and blue. Coincident marks imply the two original parameters have a common reduct, by reading their siblings two applications up. With inequivalent parameters assume the marks never coincide. Every half retains a pending mark because every template retains z. New marks arise only from the surviving copies in the right half, with rigid stutters keeping positions.

For each red template q, apply (C) to q[v/z] and project the path through the input. All masked heads in the resulting open template are bare z. Thus the template itself has no A. This is the special case checked by `OpenMarker.passiveCleanup`. Advance the finite red parse from the inside out. Red steps in templates copy or discard entire fillings. Each filling contains a pending A, so a proper ancestor of a filling is too large to equal A. A mark from the other parse cannot be the external A of a partially supplied call, whose immediate operator is a binder instead of the required bound variable. A proper subtree of A is too small. Hence every blue pending mark lies inside a red tag field.

A tag field stays in place under internal steps. It can be copied, discarded through the unused parameter or moved from a pending field to an external one as d fires. No reduction detaches its contents from the red fields. Thus while we repeat the cleanup with colours exchanged the blue marks remain inside red fields. Every red mark now lies inside a blue tag field. Each field is preceded by a marked occurrence of its own colour, using the left half for an external tag. The earliest mark of either colour would have a still earlier one, a contradiction. This proves injectivity. ∎

## Consequence for the original installation

Use [Meeting prefix §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#1-a-tag-with-a-known-origin) with its actual D and F. In the template B_D[z] the sole input occurs in a z, with a bound at the root of the field. The initial stage puts that wrapper in its w slot. The stage program passes w once and intact to its successor, including during partial supply. In its normal body w occurs as a whole operand. Substitution for preceding parameters cannot fire or inspect w. The tail and new prints have no free z. The root binder for a is never applied in the open template. These facts give both hypotheses, also by the [old wrapper reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#1-the-list-and-the-new-terminal).

Use the prior **upper bound of two** for this same F. For every closed input v and every finite list of rigid closed terms there is a reduct of F v all of whose reducts contain disjoint copies of the list. Otherwise apply the theorem with the single rigid marker λc.c A₁ … Aₙ. This conclusion needs no separation of P from S. It leaves both possibilities open. Merely printing a spelling such as (λw.S) A with w unused would give only a transient occurrence, since a single step can erase that argument. The proof here uses the upper bound directly.

## Why retention alone fails

Set I = λx.x, K = λx y.x, Ω = (λx.x x)(λx.x x), N = λb c.I and

    F = λz a.a I (Ω (z N)).

Every reduct of F z retains z. At v = I a reduct of F v is λa.a I (Ω N), which omits K permanently, hence (C) holds by confluence. But any fixed X satisfies X N =β N I (Ω (X N)) =β I. Thus X =β λa.a I (Ω I), which is itself fixed. The range test alone cannot give injectivity for a child supplied an eraser. Even a hidden occurrence below Ω can have this problem.

There is a separate exact rotation when F =β λx.S (x N₀) with S and N₀ closed. Put R = λx.x N₀ and G = λy.R (S y). Then R and S restrict to inverse bijections on the fixed classes of F and G, by their two fixed equations. If G has divergent open head, [the cofinal criterion](covered.md) applies to G. Inferring such a factorization merely from seeing x used at one argument in some subterm is invalid.

[Finite tests](mask-checks.md) include a root-variable example with z a and the displayed eraser. The case where a child can fire with an argument depending on a surrounding binder needs a separate analysis.
