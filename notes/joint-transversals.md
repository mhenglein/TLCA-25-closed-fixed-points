# Recognizing a difference without finding an infinite transversal

14 December 2026 · [A112](../research/approaches/A112.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697830527) · [Review](../reviews/A112.md)

Write = for β-conversion on closed terms. Let P be a computably enumerable (c.e.) β-closed predicate. A transversal here means a computable infinite sequence of members of P in pairwise different β-classes. Let D be a c.e. relation between members of P, invariant under β in both arguments, certifying **distinct** classes. Think of its pairs as undirected edges. Test the following condition.

    For every closed Z some closed H,x,y satisfy
         H Z ∈ P,        (H x,H y) ∈ D.                              (1)

**Result.** Condition (1) does not imply a transversal, even with fixed x,y and a single closed term interchanging the two outputs everywhere on P. The example works for the common fixed set of two closed injections. If instead one can enumerate disjoint independent sets covering at least one end of each edge, (1) does imply a transversal. These are ordinary proofs.

## 1. From rows to individual inputs

For P the fixed classes of F, (1) implies the positive version of [A109 §6](choice-orbits.md#6-when-the-alternatives-are-recognizable). Use the identity G at any array cell, so the alternative inputs are periodic. Conversely, the argument there removes the requirement on suffixes. Thus the positive version requires the following on **every** row with the open law Yⱼ f = f (Yⱼ₊₁ f).

    Some j,G,H and G-periodic x,y have
         H (Yⱼ G) ∈ P,        (H x,H y) ∈ D.                          (2)

In passing from settlement to membership postcompose H by the indicated number of applications of F. Both alternative outputs are fixed, so D is unchanged. In (2) the variables x,y are existential, even if a version of (1) can use fixed witnesses.

For any c.e. P,D as above, (2) on every row implies (1). Fix Z. By the [totalizer](../research/approaches/A019.md#a-general-waiting-argument) make a computable row. At n do a bounded scan for a certificate as in (2) at j ≤ n on the very syntax of the row. Ordinarily return λf.f (Yₙ₊₁ f). On a hit return the constant function with value Z. Some first hit occurs since otherwise the open law holds everywhere and a finite certificate is eventually seen. Now

    H (Yⱼ G) = H (G^(n−j) Z).

Take H′ = λw.H (G^(n−j) w). Both x and y have preimages under this power by periodicity. They give the required witnesses for H′. This is a statement about all rows. A successful observation on one given row alone need not work on any other.

The [simultaneous coding](choice-orbits.md#6-when-the-alternatives-are-recognizable) also works directly under (1). Given disjoint c.e. sets U,V, totalize a term Zₑ whose program first finds witnesses for (1) at Zₑ. This search always succeeds. Record

    zₑ = H Zₑ,        aₑ = H x,        bₑ = H y.

All three are computable members of P with (aₑ,bₑ) in D. On entry in U return x, and on entry in V return y, counting any earlier signal. Until then, on discovering zₑ = aₑ return y, and on discovering zₑ = bₑ return x. Either latter return is impossible. Therefore zₑ = aₑ iff e ∈ U and zₑ = bₑ iff e ∈ V. In particular equality on certified P-members is many-one complete. A predicate P with finitely many β-classes would have decidable equality on such inputs. The triples need not distinguish different indices.

### Coding alone does not suffice

A separate control distinguishes even fixed endpoints in the coding statement from (1). Let Ω = (λx.x x)(λx.x x). Translate a closed term X to W(X) = λz.T(X), using a fresh z and the following rules, with u fresh and unused.

    T(x) = x
    T(M N) = (T(M) z) T(N)
    T(λx.M) = λu x.T(M)

Each β-contraction is simulated by removing the extra binder against z and then contracting the ordinary redex. Conversely every reduct under the outer binder has grammar

    t ::= x | λu x.t | (t z) t | (λx.t) t

where x differs from z and u is unused. Substitution for an ordinary variable preserves the grammar with bound names chosen fresh. In the third form a head contraction against z yields the fourth form. In the fourth form contraction is ordinary substitution. Internal steps are covered by induction. Erasing the unused binder and z argument in the second and third forms and reading the fourth as an ordinary redex sends each step to equality or a β-step. Confluence now gives W(X) = W(Y) iff X = Y. No reduct contains Ω, since the only subapplications between variables have distinct variables.

Take P to be the β-saturated range and D to consist of the edge W(I),W(K) up to β, where I = λu.u and K = λu v.u. The same two-signal program with possible returns I,K gives simultaneous coding after translation, with these fixed endpoints. It needs no H. But H Ω ∈ P would give a reduction of H Ω to an Ω-free term by confluence. Lift this reduction to H w for fresh w by [inert substitution](../formal/FrontierResearch/Probes.lean#L79). Internal Ω steps leave Ω unchanged and no copy can become an abstraction. Since the endpoint contains no Ω, no w remains in the lifted endpoint. Thus H is constant on closed inputs and (1) fails. This control concerns the general predicates of this section.

## 2. A sufficient condition for a transversal

Suppose there are uniformly c.e. pairwise disjoint β-closed sets Cᵢ such that no edge has both ends in any single Cᵢ, and every edge has an end in their union C. This includes a finite vertex cover, by taking the finitely many separate singleton classes. One does not need to decide membership in C.

Given an already constructed finite list of distinct elements of P outside C, produce another one. Totalize Z whose program first searches for H,x,y as in (1), also finding an i with one endpoint, say H x after relabelling, in Cᵢ. This succeeds. Use the following further searches at that same witness.

* If H Z enters Cᵢ return y.
* If H Z enters any other Cⱼ or equals an earlier list member return x.

Each return contradicts independence, disjointness or previous avoidance of C. Thus H Z belongs to P outside C and avoids the whole list. Computing its syntax requires only the first, always successful search. Start with the empty list. This constructs the claimed transversal.

In particular it would suffice to recognize a consistent choice of sides of a matching by c.e. sets. An abstract bipartition supplies no such enumerations. The example below even permits a computable operation taking a vertex to its unique neighbor.

### A different sufficient condition

If induced matchings in the graph of D have bounded size, (1) still gives a transversal. The bound need not be known. Here an induced matching has disjoint edges and no further edges between their endpoints.

Simultaneously totalize terms Zᵢ. On each actual syntax obtain the first witnesses Hᵢ,xᵢ,yᵢ for (1), recording zᵢ = Hᵢ Zᵢ and the two endpoints of its edge. Dovetail the witness searches. In one common schedule search for i ≠ j with zᵢ = zⱼ and a D-edge between some endpoint at i and some endpoint at j. Symmetrize D for this test. On the first success the two indicated programs return the arguments selecting those two endpoints. This would identify the two ends of an edge, impossible. These are programs sharing the same deterministic search on their syntax. Individual computation of zᵢ needs only its own witness.

Thus the edges at indices giving any one output class form an induced matching. They cannot even share a vertex, since an edge at i incident to a shared vertex would itself be a cross edge. Consequently the equivalence on indices given by zᵢ = zⱼ is c.e. with classes of bounded size. Let m be the greatest size occurring infinitely often. Discard a finite initial segment containing every index of a larger class. In the remaining tail search successively for disjoint m-tuples of distinct indices certified equal within each tuple. There are infinitely many. Different tuples give different classes by the bound m in the tail. This is an existential conclusion about a computable sequence. No algorithm for finding m or the starting cutoff is being asserted.

In the absence of a transversal the same construction computes, for any given n, **n edges of an induced matching** by finding n certified equal outputs. The matchings obtained separately this way need not fit together.

## 3. The slots and the links

Take a computable list X₀,X₁,… of all closed terms. Use I = λu.u and K = λu v.u. They have different normal forms. Let [e] be the Church numeral for e and ⟨x,y⟩ the Church pair. For a side i = 0,1 put

    t(e,z,i) = ⟨[e],⟨z,[i]⟩⟩.

In group e use six slot names, labelled by z = I,K,Xₑ and i = 0,1. Keep the six formal names distinct even when their represented terms agree. Write s* for the slot on the other side at the same z. Within each group link

    t(e,I,0) — t(e,K,1),        t(e,I,1) — t(e,K,0).

We always allow equality of represented terms in β. Projection and the different normal forms of numerals show that β cannot change group or side. The equality it permits on each side is exactly equality of the z terms. Thus no slot is connected to its own opposite so far. The Xₑ term can agree with at most one of I,K.

Use further links generated by the following construction. Maintain a graph on group numbers, initially empty. This graph deliberately treats a whole group as a single vertex, whatever has happened inside. Let Wᵣ run over all c.e. sets of formal slot names. Revisit each r until it acts. At stage n visit r ≤ n still waiting, in increasing order, using the first n steps of the corresponding enumerations. Act if two slots s,t have appeared in Wᵣ with

1. their groups in distinct current components,
2. the least group number of each component at least r.

Choose the first such pair in a fixed ordering of this finite data. Insert an undirected edge between their groups and add both slot links

    s — t,        s* — t*.

Mark r finished. Components in the graph of groups are computed using just the finite edge set so far. No β-inequality is tested.

**Finite components.** Every edge joins different components, so the final graph of groups is a forest. A component containing group e at a given stage can grow later only by an action r ≤ e. Each such requirement acts at most once and each merger is of two finite components. The final component of e is finite.

**No opposite pair collapses.** A finite path of slot links and β-equalities beginning and ending in the same group reduces to a within-group connection. Indeed, its projection to the forest, dropping stationary steps, is a closed walk. For a nonempty walk take an immediate backtrack. Between the two traversals only within-group steps occur. The path must come back on the same slot link. The other link on that edge would require a within-group path between opposite slots. Erase the excursion and induct on the length of the projected walk. This proves the assertion for every group, including when Xₑ has no normal form. The relation on slot names is invariant under * since all links, including β-equalities, occur with their opposites.

**No infinite c.e. selection.** Every infinite Wᵣ contains two different slot names that are connected. If r acts, its two chosen names qualify. Otherwise omit the final components containing a group number below r. These have only finitely many slots. Choose two remaining names of Wᵣ in different final components. Their group minima are at least r at every stage, and when both have appeared the requirement must act. This is a contradiction.

## 4. The terms

Use [C021](../research/claims/C021.md) to obtain a closed classifier J with kernel the equivalence generated by β and exactly the slot links above. Here are explicit list conventions. Use positive Church numeral indices, with successor and doubling. Give each j ≥ 0 an ordered link (pⱼ,qⱼ) by a total computable listing with repetitions. For example use a stage and position code, including the permanent links of that stage's group and the new links emitted by all visits at that stage. Pad a missing position by the first permanent link of group zero. At index n = 2ᵃ(2j+1) output pⱼ if a = 0 and qⱼ otherwise. The links between n and 2n therefore add exactly the desired pairs up to β, plus trivial pairs. This calculation on codes is representable on numerals followed by [decoding](../research/approaches/A029.md#2-enumerating-all-the-open-proofs). Congruence permits the actual unreduced numeral arguments. C021 supplies the upper bound as well as the identifications. Any path with endpoints represented by slots can be compressed to one through slot names by combining consecutive β-steps. Thus an excursion through other syntax adds no new connections.

For a formal slot s write J s for J on its represented term and put

    p(s) = ⟨J s, J s*⟩.

Let P be the β-closure of these values. By projection, the kernel of p on slot names is precisely the slot connectivity of §3. The forward implication uses the first coordinate. The reverse uses invariance under *. Thus P has infinitely many classes by finiteness of each group component. A transversal in P would, by searching for a matching slot for each term, yield an infinite c.e. set of pairwise unconnected slots. This contradicts §3.

With L,R the two projections, put σ = λv.⟨R v,L v⟩. Then σ p(s) = p(s*) and these terms are different, so σ is a fixed-point-free involution on P. Take D to be its graph on P up to β, a c.e. relation. For Z = Xₑ take

    Hₑ = λz.⟨J t(e,z,0), J t(e,z,1)⟩.

Here the notation inside the pair means applications of J to the displayed tags. Then Hₑ Z ∈ P, and Hₑ I, Hₑ K are partners by the permanent links. Thus (1) holds, even with H computable from a written Z and x,y always I,K. In fact each P-class belongs to a single edge, although there is no c.e. family of sets as in §2.

## 5. Realizing the example by two equations

Apply [A105 §1](joint-images.md#1-a-fixed-first-equation-and-a-variable-second-equation). Two closed injections have as common fixed classes precisely

    P′ = { ⟨v,k⟩ | v ∈ P }

for a constant k, also the intersection of the images. Each injection separately has infinitely many fixed classes. Projection would turn a transversal in P′ into one in P. Replacing Hₑ by λz.⟨Hₑ z,k⟩ and σ by λw.⟨σ (L w),k⟩ proves (1) with the corresponding partner relation on P′. All witnesses and all asserted exclusions refer to the full β-classes on closed terms.

This proves that the recognizable alternative condition, even with a closed involution, does not by itself supply a computable infinite list of mutually different solutions. It **does** force infinitely many classes, by §1. The construction has not achieved this example for the entire fixed set of a single operator. The usual tagging of extra solutions in [A105 §6](joint-images.md#6-changing-the-first-component) would yield a transversal if even one selector missed the predicate at k. Can the fixed set of one closed operator be infinite with no computable transversal? [Q001](../research/questions/Q001.md) remains open.
