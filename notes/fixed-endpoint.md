# One periodic point with prescribed histories and operations

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7800340078) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7800415087) · [Two directions](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7800461568) · [Histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7800537887) · [Review and controls](../reviews/fixed-endpoint.md)

**Yes to the [fixed endpoint question](nested-lists.md#6-what-the-narrower-schedule-still-requires).** A closed β-injection F can have just one periodic class p and a two-sided orbit of pairwise different classes Xᵢ with

    F(Xᵢ) = Xᵢ₊₁,        Θ(Xᵢ,p) = Θ(Xⱼ,p)      for all integers i,j.

In fact a single closed map sends **every** Xᵢ to X₀ and fixes p. There is a closed inverse to F on this orbit together with p. Every partial computable operation of finite positive arity on the numbered positions and p can be implemented on its domain by a closed term. The class p is the **only** periodic class on the whole space of closed inputs, including divergent ones. Thus even these reversals against a genuine fixed point give no second fixed point.

Here Θ(u,v) is the least equivalence on closed terms containing β and u=v and respecting application on both sides. It respects every closed context by abstracting a hole. Equality without qualification is pure β. Periodic means equal to a positive iterate. The proof is ordinary mathematics. We obtain the separation by accounting for **both paths of a join** and for the predecessors of a specified point. [The original spectrum](../research/problem.md) remains open.

## 1. The general construction

Let V be the closed terms modulo any computably enumerable (c.e.) equivalence ≈ containing β. Supply a c.e. partial function d from V to V, meaning that the graph on written representatives is enumerable, single-valued up to ≈. The graph may equivalently be given by enumerated pairs generating it up to changes of representatives. Assume **no directed cycle**, including no self-loop. Backward paths can be infinite. The map may be nowhere defined.

Supply in addition a uniformly c.e. family of partial functions

    Tⱼ : (V ∪ {*})^m → V ∪ {*},

where the arity m is a positive integer specified with j. Require consistency on the indicated classes, including the distinguished extra input *. These are promises at the level of the data. The construction does not decide them.

There are closed F,X and p, with X(v) denoting application of X to a representative, having the following properties.

1. X(v)=X(w) iff v=w in V. No X(v) equals p. Write X(*)=p by convention, with no assertion about applying X to a special extra term.
2. F fixes p and has no other periodic point. F(z)=p iff z=p. For v in V,

       F(z)=X(v)   iff   z=X(u) for some u with d(u)=v.                 (1)

   Globally F(z)=F(w) iff z=w or z=X(u), w=X(v) and d(u),d(v) are both defined and equal. In particular F is a β-injection if d is injective on its domain.
3. A single closed program on j and encoded tuples of the indicated names gives X(Tⱼ(...)) whenever the table has a value. A call on any tuple of m closed inputs has a value in the named set {p} ∪ X(V) **only** on the specified tuples. Tuples are built using the actual Church pair constructor. This does not require arbitrary inputs in place of the entire tuple to equal tuples of their projections.

These conclusions concern all inputs to F. They do not claim that every nonperiodic trajectory of F is named.

**Example.** Take ≈ to be β. Use the normal numerals for a computable numbering of the integers, with d the two-sided shift on them alone. Use all partial computable tables on this numbered set plus * by a universal enumeration, leaving other arguments unspecified. These tables are consistent since the numerals are pairwise different. The claim at the start follows by (1) and the unary tables. In any theory identifying Xᵢ with p, application of the table taking i to j and * to * identifies Xⱼ with p. Indeed any two unequal elements of the numbered set together with p generate the same principal theory, since one can prescribe arbitrary values there. All these points have unique predecessors. More generally, use pairs of numerals and arbitrary closed labels, advancing just the first component by the same shift, to get complete disjoint orbits indexed by all closed β-classes.

## 2. Printing the links

Use the literal [A123 list](finite-without-return.md#2-normal-generators) L with the spine indices of §3. Write L(M) for the installed abstraction with a single old wrapper containing M. Define

    F(z) = L(⟨0,z⟩),       X(v) = L(⟨1,v⟩),       p = L(⟨2,I⟩).

Use the indicated literal spellings for comparisons. Here I is the identity, and numbers in tags are distinct normal numerals. Pairs are λs.s u v with fresh s, nested to the right. Use fixed-length tuples, for example chains of pairs ending at I. The program for table j is L on a packet ⟨3,j,tuple⟩. In the following instructions the colour is attached **to each occurrence** of both ends of its link. Use the actual written v wherever syntax is needed. The colour v refers to its ≈-class.

| Instruction | Link | Colour |
| --- | --- | --- |
| Data | ⟨1,v⟩ — ⟨1,w⟩ for v≈w | v |
| Action | ⟨1,v⟩ — ⟨0,X(u)⟩ for d(u)=v | v |
| Anchor | ⟨2,I⟩ — ⟨0,p⟩ | * |
| Periodic proof | ⟨2,I⟩ — ⟨0,q⟩ for certified phases q | * |
| Table with output v | ⟨1,v⟩ — ⟨3,j,tuple of names⟩ | v |
| Table with output * | ⟨2,I⟩ — ⟨3,j,tuple of names⟩ | * |
| Unused address | ⟨4,I⟩ — ⟨4,I⟩ | * |

A certificate consists of a nonempty finite cycle of actual closed terms q with a chosen phase and a positive integer c. For each phase require a supplied join

    q = L(⟨0,q′⟩)

at sum of budgets at most c, where q′ is its successor in the **written** cycle. The two budgets count parallel β rounds to the same term, with idling permitted. We take every verified certificate. Checking finite scripts is decidable. In particular every β-periodic point of F has such a certificate, by listing its orbit in reverse and using Church–Rosser. There is **no** common bound on costs or periods.

All links are realized under L. It follows immediately that p is fixed. Every certified q maps to p, so every periodic class is p by following its written cycle. Each table and every specified action holds, and X respects ≈. We have not used any separation here. In particular, a premature identification with a certified point could make an entire orbit equal to p. The rest of the proof prevents this.

## 3. Charging a match between different colours

Fix a computable numbering assigning distinct nonnegative integers to written syntax. For an action into v let l be the number of the **written target**. Book the following savings at both ends of each active instruction.

* For an action into v take (l+2)².
* For a certificate at price c take (c+2)².
* For other active instructions take 1.

These are lower bounds on savings when comparing different colours. Nothing is required for a match of two copies of one raw print.

### Reading the two paths

The [joint projection](ordered-links.md#2-actual-joins-including-unfinished-reductions) applies to joins of L(M),L(N) with any given budgets. It produces matched finite expansions, including through unfinished head blocks. Each corresponding token pair has a join with those same budgets, before charging. Use M,N as the old token sources and the **raw programs** at the relevant indices for all other sources. For clarity, a front expansion at level k moves the previous token to a new first child at level k+1, adding the first print of instruction k at the old root. A back expansion appends a new child with the second print at level k. In the latter description it is the **print index** that is k, the new child is at k+1. Both expansions add exactly one token with the colour of instruction k. The two resulting trees have the same shape, so they have added the same number of tokens of every colour.

The change of numerals below leaves that projection valid. It uses normal generators with the same five and three head contractions. The inserted successor with variable argument and the two open endpoint programs are normal. Deterministic head prefixes do not work in an argument before moving it. Thus each print is projected at the unnormalized iterated successor, exactly as required. Realization and the [kernel calculation](finite-without-return.md#reading-a-finished-forest) use only the two expansions and the ability to normalize the indices when finishing a forest.

If the two old tokens have different colours, for the first colour v there must be a matched pair with v on one side and a different colour on the other. Its two tokens are either old or from different raw ends. Indeed one fixed raw end always has the same colour, even if the underlying β-class has another origin. We need a join of the **intended literal packets** at a strictly smaller total budget whenever a raw end occurs in this match.

### Forcing both charged prefixes

Use [spine numerals](key-projection.md#3-replaying-a-comparison-at-a-free-base) and separate programs for the two sides δ. Put

    I = λu.u,        Nₖ = λh.h I … I      with k+1 operands,
    u₀ = N₀,          uₖ₊₁ = λh.uₖ h I,
    Vδ(t) = t I Cδ t ⟨t,δ⟩.

Use fresh binders and fixed distinct normal terms for δ. Here Cδ is closed normal. At free t the whole last line is normal. Use Vδ(uₖ) as the raw end. The dispatcher will reach a binder with a finite known forward decoding cost b to the **literal packet**. Crucially, the final tag ⟨Nₖ,δ⟩ is discarded just as the first binder of the whole call is exposed. No earlier head step consumes it. The choice of side uses Cδ, independently of the discarded tag.

In a projected token join first normalize all copies of uₖ in each raw source to Nₖ. This costs at most **one** parallel round per raw source, by induction contracting uₖ h in the successor together with the development of its operator. The [parallel rectangle](join-cost.md#1-what-changes-when-we-apply-f) keeps the same bound on that side and adds at most one to the other side. Apply it successively to both sources when necessary.

The new endpoint is a binder. Old packets are literal pairs. Between different normalized raw programs a common application before the binder is impossible. By [exact weak-head factorization](../research/claims/C019.md), at any such endpoint the last operand remains the normal tag, and the two tags are distinct. We have excluded equal raw origins above.

Each normalized raw arm has only one possible contraction at a time through

    Nₖ I Cδ Nₖ ⟨Nₖ,δ⟩   →*   I Cδ Nₖ ⟨Nₖ,δ⟩   →   Cδ Nₖ ⟨Nₖ,δ⟩.

This spends at least k+3 rounds including the k+1 successive I I contractions. From here take the remaining weak-head path to the first binder, keeping the remaining budget from that binder to the same endpoint. This follows by [Budget.factor](../formal/FrontierResearch/Directed/Budget.lean#L84) since the endpoint is a binder. Advance this binder to the actual intended packet by its b rounds, adding at most b to the opposite budget by the rectangle. Do both prefix deductions **before** these last advances.

Consequently from total price h we get a packet join at total price at most

    h − ∑(k+2−b),                                                        (2)

summing over raw arms. This only uses a budget for each matched pair separately. We never add prices over siblings.

### Literal dispatch and sparse addresses

Here are implementation details for the finite cost assertion. Use a fixed interpreter Eval on canonical Scott numbers with a forward reduction to the exact term numbered, even for nonnormal outputs. One can compute a normal tree of bracket abstractions and then release the literal redexes by the [compiler](../formal/FrontierResearch/Generator.lean), as in [Fixed changes §1](fixed-changes.md#1-a-list-printing-tagged-calls). There is no need to normalize the output itself.

Choose Cδ = λn.n I Dδ I n, giving Dδ I Nₖ at the indicated numeral. Dδ takes a guard e and a number n. Write the dispatch computation using the [guard on applications](finite-without-return.md#2-normal-generators), now replacing applications M N by e M′ N′ recursively, leaving already normal subexpressions alone. This makes Dδ normal. When e is I the inserted heads merely give an extra identity step on the head path. More explicitly each I M′ N′ has the same head calculation after removing I, and head substitution can carry copies of the same administrative steps. This argument works under pending arguments.

Read k as in [Key projection §3](key-projection.md#3-replaying-a-comparison-at-a-free-base) by counting the I operands with a final sentinel. Compute the desired syntax number m, then rebuild it with the [Scott accumulator](stopping-printers.md#the-list-and-what-a-comparison-sees). In unguarded notation the tail recursion is

    Yₜ (λr n t a.n (a t) (λj.r j (λz s.s t) a))

with Turing's fixed point Yₜ, counter the calculated Scott number, t initially literal zero and continuation a equal to

    λv w s.(Eval v) s.

The accumulator constructors are normal with t free and left unchanged. On each successor the selected continuation calls the loop with a new literal constructor on the untouched accumulator. On zero it calls a with the accumulated numeral. For a possibly unreduced counter use the weak-head computation of the Scott number on two fresh variable branches and substitute the actual branches. The recursive count argument need only be convertible to the next Scott number. All inserted identity steps act on the same spines. In particular before taking the final tag we have the w binder followed immediately by the s binder. The resulting first binder has the literal numeral for m in the fixed guarded continuation body, independent of how that number was computed. Removing remaining guards and decoding at this numeral gives λs.M s for the intended literal pair M. One β step gives M up to renaming. This final step would not be justified for arbitrary outputs. This proves the claimed forward cost b is computable from the packet syntax and fixed continuation by search.

Finally choose k as a pairing of a finite candidate number and an arbitrary padding number. The candidate specifies an instruction in §2 with all finite proof data supplied. In a table or action enumeration use a finite stage and an entry there. Use the [literal self-reference construction](contractive-tails.md#1-contracting-all-the-lists-together). From a template and its own numeral the program constructs both guarded dispatchers with that numeral installed, hence the full literal L, F and all required label spellings. Checking supplied finite paths uses this literal syntax. Computing the two packet texts for an eligible candidate uses **no padding number**. Neither their code calculation nor the forward decoding bounds require executing the self-referential list. At a given address use the candidate only if k+2−b meets its booked saving on each side. Otherwise use the filler, whose tag cannot match any other packet in a crossing. All computations of the two outputs terminate. Every intended instruction occurs since arbitrarily large addresses are available for it. No circular bound on the running time of a dispatcher is required.

## 4. Why no colours merge

Let s(v)=(l+2)² where l is the **least** syntax number in class v. A print of an action into v saves at least s(v). Write A(v) for all ancestors of v, including v itself, using any finite number of d steps. For a certificate of price c put

    w(v,c) = c + ∑_{t ∈ A(v)} max(0, c+1−s(t)).

This finite integer need not be computed in the program. Distinct classes have different least syntax numbers. Only indices l<c can contribute, each by at most c+1. Thus

    c ≤ w(v,c) ≤ c + c(c+1) < (c+2)².
    d(u)=v    implies    w(u,c)+c+1 ≤ w(v,c)+s(v).                       (3)

Indeed A(u) is contained in A(v) and omits v by acyclicity. The extra summand at v covers any shortfall of s(v).

Consider all the following joins, varying representatives, certificates and budgets. Use h for the sum of the two budgets in the join.

* X(v) against a different colour, either X(t) with t≠v or p, at price h.
* X(v) against a literal phase q of a verified certificate, at price h+w(v,c).

Here v is in V. Any unwanted equality gives such a join by confluence. Suppose we have one of minimum price.

In the second case change the opponent to L(⟨0,q′⟩) by the certificate at extra cost at most c. Two joins sharing a source combine by a parallel rectangle there at cost at most the sum of both costs. In the first case the other label is already literal. Write C=c in the second case and C=0 in the first. The two labels now compare within h+C. Their old colours are v and a different colour, with * used for the old ⟨0,q′⟩ even if q′ has another description. Read a crossing involving v by §3.

The tags agree in the matched packets since the literal packets join. At tag 1 equality implies ≈ and would force the same colour. Tags 2 and 4 have only colour *.

**Tag 3.** Both tokens are printed. Their indices j agree. If all corresponding arguments have the same colours, the outputs have the same colour by consistency of the table. Thus at least one pair of argument names has different colours. Read their join at the same budgets since rigid pairs project without work. It is a first-kind join after swapping if necessary. Each print has saved at least one, so the new price is strictly below h+C, which was at most the original price.

**Tag 0.** The token of colour v comes from an action u→v, with **printed** X(u) in the field. It saves at least s(v). The opponent has four possibilities.

1. A printed X(t) from an action to another colour. Thus t≠u by functionality of d. Read a first-kind join at price below h+C.
2. A printed p. Again we get a cheaper first-kind join.
3. A printed phase r with certificate bound c′. The new second-kind price is at most h+C−s(v)−(c′+2)²+w(u,c′), strictly below h+C by (3).
4. The **old** phase q′. This is possible only in the second case of the minimum. It has the same certificate and bound c as q. The new second-kind price is at most h+c−s(v)+w(u,c), strictly below h+w(v,c) by (3).

This contradicts minimality. A new phase and an old phase need different arguments. In particular the old phase gets no print saving. Even if the same spelling occurs at multiple places, each charge concerns only the given origin.

This proves distinction of all the names and separation of the ordinary colours from the certified phases. By §2, p is still the sole periodic class.

## 5. Exhaustion of the preimages

Use the exact list kernel on the set of β-classes of packets. Only take equivalence closure of the links there. Here is the full component test.

* Each ⟨1,v⟩ belongs to the component of its colour and all packets of that form of the same colour are linked. The anchor has ⟨2,I⟩.
* A tag 0 packet attaches to the component of v just when the argument equals X(u) for an action u→v. It attaches to the anchor just when the argument equals p, since every certified phase already equals p. Distinction and functionality prevent two different assignments to the same vertex.
* A tag 3 call attaches to the stipulated output component on a table entry. A second assignment on the same vertex has the same input names by tuple projection, hence is consistent by distinction and the table hypothesis. A call matching no entry is isolated.
* The filler is reflexive with a separate tag. Other isolated vertices give no passage.

Every path starting at an attached vertex therefore stays within the assigned colour, and incidence connects the vertex to that colour. This proves (1), the full kernel and both directions of the table claim. No cancellation in a larger theory was used.

### What the histories count

On the integer orbit together with p we can send any specified finite subset of positions to p and all other positions to a selected numbered position. These are equality tests on that set. No normal Boolean output is needed. Even installing every such table cannot force periodicity for F.

The [earlier moving control](nested-lists.md#5-a-single-periodic-class-and-an-inverse-on-moving-orbits) failed to reverse a comparison against the actual fixed endpoint. Here even an entire shift around p can be reversed on the specified inputs. Equalities of the principal theories alone therefore do not imply a second β-fixed class.

**Remaining gap.** The potential (3) pays for every crossing with an old phase because no data vertex repeats along a predecessor path. A named cycle could repeatedly confront a certificate whose cost exceeds the available saving at every step. With these periodic trials a prescribed periodic name would immediately equal p. Even using only fixedness proofs, a second fixed name would itself qualify. No proper selection of certificates covering every other closed solution has been justified.

**Next test.** Can every actual fixedness proof at a protected second name be forced to contain a bounded witness of that colour, even after arbitrary changes of representative? One also needs a sound way to assign every remaining genuine fixed input to the other colour. The unmodified action has count one.
