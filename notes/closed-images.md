# A constraint on the entire intersection of closed images

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7812905959) · [Closed inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813023610) · [Arbitrary hits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813190361) · [Review](../reviews/closed-images.md)

For **every positive m** there is a closed β-injection F with m distinct fixed classes such that **any closed program taking all its values in the intersection of the images of the positive powers and hitting any one of those classes is constant on closed inputs**. At the same time, a closed program injects all closed classes into other fixed classes of F.

The constraint also applies to the [proposed swap](moving-phase.md#1-two-schedules), conditional on its survival, after a specified change of decoder. In the original spelling we get the same constraint at every unsolvable hit. The [previous theorem](cycle-certificates.md) required preimages with a variable free. Here the choices of preimages can depend on the closed input and depth in an entirely arbitrary way. Section 5 transports the conclusion to other systems.

These are ordinary proofs for finite untyped terms in pure β. The fixed-point counts in the first paragraph are lower bounds, and the total there is countably infinite. Neither survival in the full schedule nor coverage of the square follows. [TLCA 25](../research/problem.md) remains open.

## 1. A finite test

Use either [schedule](moving-phase.md#1-two-schedules), with the original decoder or the new one in §3. A **zero** has no abstraction reduct. A term is unsolvable if it has no head normal form. In particular it may expose binders.

    F[x] = L(⟨0,x⟩),       Xᵢ = L(⟨1,i⟩),       p = L(⟨2,I⟩).

Here L is the normal-generator list. The action links pair ⟨1,i⟩ with ⟨0,Xⱼ⟩ for j = σ⁻¹(i) in a finite permutation. The anchor links ⟨2,I⟩ with ⟨0,p⟩. Releases link ⟨2,I⟩ with ⟨0,q⟩ for certain certified q. Filler has tag 4. All releases give q = p. In the fixed-proof schedule release every q with a fixedness proof. In the rate schedule use the [delayed releases](moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test) below a fixed integer threshold B ≥ 2. Use the sparse action addresses in both.

The list kernel gives injectivity and F permutes the finite **named** set consisting of the Xᵢ and p. Its complement is preserved in both directions. A surviving position has Xᵢ ≠ p, and all such positions are distinct. A printed tag-0 packet always has a named second field. Only an action can print a surviving one.

Let k(i) be the least address of an action into i, starting at zero. Put i₀ = i and iᵣ₊₁ = σ⁻¹(iᵣ). Use d(A,B) for the least parallel rounds from A to a common reduct with B, allowing any finite reduction on B. A round contracts any subset of the initial redexes inside first.

**Theorem.** Take a template Y(z) with no other free names, having at least two values on closed inputs. Suppose for some n ≥ 0

    for every closed zero c there exists a closed w with Y(c) = Fⁿ[w].

Suppose Y(t) = Xᵢ surviving at some closed t. In the original program take t unsolvable. With the decoder in §3 **any t works**. Then

    d(Xᵢ,Y(t)) ≥ ∑_{r<n} (2k(iᵣ)+4).                                    (1)

At a zero t add 2l+4 to the right, where l is the first proof release address, excluding the explicit anchor. No search procedure for preimages and no uniformity in n is assumed. Even a finite list of exceptional **output classes** at which we do not require the image hypothesis is allowed. They need not be named.

In particular, if the hypothesis holds at arbitrarily large n, the given hit rules out variation. Indeed the left-hand cost is fixed and finite. This applies to every family of periodic values, even with no common period. It applies also to complete histories which never repeat.

## 2. Selecting a predecessor

Start with the [finite tree at h waves](cycle-certificates.md#2-a-finite-tree-at-a-given-price), where h is the left side of (1). The tree can be reached from Y(t). Each label is a finished forest under a binder a. An existing slot is a wrapper a M. Its M is a pending print or a decoded pair. At tag 0 there is a child label for an action or the explicit anchor, and a leaf for a release. New action children at address k require at least 2k+4 waves after the parent is born. This counts the expansion to the address and a serial prefix before decoding. No intermediate state of the rest of the decoder is stored.

As in [the open argument](cycle-certificates.md#3-reading-an-open-predecessor-inside-the-tree), lift the Y(t) path to Y(z). At its endpoint R, disjoint subterms of the concrete tree are replaced by applications with head z and zero or more arguments. Call these replacements masks. They include every occurrence of z. Substituting t in each mask reduces to the corresponding concrete part. To see this, keep each copy of t together, and when used as operator absorb the application into the mask, retaining the operands on the free side. Other exterior steps transport the masks by ordinary substitution. The same description works inside ambient binders, with fresh local names.

Use the following fact about matching R(c) with a literal F[w] at a closed zero c, for w **outside** the named set.

> The original packet ⟨0,w⟩ of F[w] must agree with an existing decoded tag-0 packet in R(c), with second field V(c) obtained by inserting c into the corresponding part of R. In particular V(c) = w keeping any local names free, and V(t) reduces to the original second field in the concrete tree.

For the original program and unsolvable t the [earlier inspection](cycle-certificates.md#3-reading-an-open-predecessor-inside-the-tree) applies. A masked subterm in the concrete tree is unsolvable. This excludes cuts in normal syntax or pending prints, all of whose subterms have head normal forms. A damaged exterior stage or suffix cannot finish on filling with a closed zero. Its head would be a zero with a stack, unable to give a finished stage or terminal with the local a in the operator spine. The argument in §4 gives the details also for the larger class of masks. Finish a join with F[w]. Its original slot survives. It cannot meet any new print, since a print with tag 0 has a named field. The old slot therefore meets one of the indicated existing packets. For the new program §§3–4 prove the fact for every t.

### Why one packet works everywhere

Let n be positive. Take the finite list of possible fields V from that inspection. Use one predicate per field, on closed inputs x,

    ∃ closed w,   Y(x) = Fⁿ[w]   and   V(x) = Fⁿ⁻¹[w].                  (2)

Leave ambient names free in the second equation. Add the finitely many tests Y(x) = A for the named values and any allowed exceptions. These predicates cover all closed zeros. Indeed outside those equalities the preimage at one step is unnamed, so the matching fact applies. Each predicate is computably enumerable and β-invariant. For any such finite cover of the zeros, one predicate holds on **every closed input**. Otherwise choose a miss per predicate. A [self-referential wait](one-context.md#1-a-local-test-equivalent-to-both-laws) returns the chosen miss of the first predicate verified on itself, also watching for an abstraction reduct and returning Ω if that wins. No outcome is possible by invariance and confluence. This gives an uncovered zero.

Variation excludes the equality tests. Fix a successful V. Thus F[V(x)] = Y(x) for every closed x and V varies on closed inputs. Its values are convertible to closed terms by (2). In particular V(t) equals the surviving predecessor X_{i₁} by injectivity. Hence the concrete field was an **action child**, ruling out both release and anchor. Apply the argument again to V in exactly this child, **before** doing any new join. Ambient names cause no problem. All comparisons use the open terms with these names kept free and their values have closed representatives. In particular a nonconstant field cannot lose z. The masks inside it have the original specialization property. This proves (1) by n descents in the same tree.

At a zero t the original copies need not swallow any arguments. Each is a closed zero. The final varying field must still contain a copy, including when n = 0. The [final inspection](cycle-certificates.md#3-reading-an-open-predecessor-inside-the-tree) locates it inside a release leaf, giving the extra charge. For arbitrary t we use no such step.

The same matching proof gives the **open** version for the new decoder at all t. Assume Y(z) has no z-free reduct and is Fⁿ[T(z)] with z free. At each comparison the distinguished packet needs z, so cannot meet a closed print. The strict check below also applies to neutral heads with z free. The existing field now equals the required open predecessor directly. Its specialization is the named predecessor as before. This does not use (2) or variation on closed inputs.

## 3. Checking the normal program before use

Use the [literal dispatch](fixed-endpoint.md#literal-dispatch-and-sparse-addresses). Write P for the old closed normal Cδ, with side δ fixed. Use the following new Cδ in the raw and pending calls.

    Nₖ = λh.h I … I                (k+1 operands)
    P = λn.n I Dδ I n
    Cδ = λn.n I U P n
    Vδ(t) = t I Cδ t ⟨t,δ⟩

Here I = λx.x and U is a closed normal term computed from the **syntax** of P. We will have U P →* P. Moreover, in the weak-head run of U P before the final use of P, each node of the supplied P is visited in head position in some copy. This includes subterms normally ignored by the calculation of the packet.

To construct U, let m be the largest head arity in P. Parse recursively at subterms of the form

    λx₁…xⱼ.b M₁ … Mₖ

with b a variable. For each path to such a head build a list of normal arguments. Supply each binder with the same selector

    B = λv₁…vₘ c.c v₁ … vₘ.

Every encountered b will therefore supply B, even for a reference to an earlier binder. Pad the k operands with m−k copies of I. Supply λv₁…vₘ.vₛ to follow the sth operand, then continue the list for that child. At the selected head finish with λv₁…vₘ.I instead. For m=0 this final argument is just I. At a free p write Tⱼ(p) for p applied to the jth list. Now put

    U = λp.T₁(p) (T₂(p) ( … (Tᵣ(p) p) … )).

The bodies have variable heads. Each test at P consumes exactly its list and returns I by weak-head steps, so the next continuation is demanded. All intermediate binders and left application prefixes on a selected path are used. In particular traversal of a supplied argument forces the occurrence in the original body that provided it. This proves the assertion about visits.

### A masked print

Replace arbitrary disjoint subterms by neutral masks as in §2, with z free or filled by a closed zero. A mask cannot supply a binder. On the weak-head calculation the steps outside masks agree with the intact calculation up to a first demand for a masked part, if any. This follows by following the head and its argument stack, propagating masks through substitution. A masked application on the spine itself also blocks. Any computation requiring a later binder therefore makes it through these steps only if no such demand occurs.

Start at the raw Vδ(Nₖ) or at any stored prefix stop, up to the start of Cδ Nₖ ⟨Nₖ,δ⟩. Allow cuts already made in Vδ(t) before inserting Nₖ. If the result can expose a binder, by weak-head factorization the following must happen.

* The remaining serial prefix passes the call to Cδ. Its n I demands the whole supplied numeral, since each I of the spine acts on a further argument. A cut in the I supplied to n likewise blocks.
* The tests demand every node of the supplied P. Even cuts in U cannot remove a demand and still expose the binder. The intact run either encounters a cut and blocks, or continues through all the same tests. Unused parts of test arguments are discarded. The final p must be used, and the program P itself demands its numeral by n I. Thus the run continues at the original P with an intact numeral.
* The discarded tag can still contain masks. The old program consumes this final operand by a binder ignoring it, immediately before exposing the packet binder. The **first weak-head binder** therefore reduces to the original literal packet. We only infer convertibility for arbitrary other reducts.

The last step uses the original forward decoding proof, also when the packet contains divergent terms. The tests matter even when the packet head can be exposed without examining either field. Merely forcing a pair binder leaves passive fields vulnerable to replacement.

### Dependence on the new spelling

The modified dispatcher is normal, as is Vδ(t) at a variable. It has exactly the same forced k+3 initial contractions, the same final tag convention and the same form at the first packet binder. As in the original [address calculation](fixed-endpoint.md#forcing-both-charged-prefixes), book the actual post-binder cost b for the new packet text. It is computed from that text and the fixed continuation, independently of address padding. To obtain literal self-reference from an enumerator index, first form both P texts, then their test suites, then both generators. These operations on finite syntax require no run of the dispatchers. Thus one uses the same recursion theorem and sparse placement. The inserted tests are finished in the decoding wave. The age and terminal estimates in §2 are unchanged.

In particular the list kernel, address comparison, delayed release bounds and [two-delay construction](moving-phase.md#4-two-delays-on-the-same-orbit) still apply. They use normal generators, unchanged exterior and prefix steps, actual b and literal packets. None requires an upper bound on the remaining time to the first packet binder. Taking m prescribed one-cycles in the rate schedule gives the first paragraph.

## 4. What can be damaged outside a packet?

We justify the matching fact in §2. A solvable t could supply an entire piece of a generator. Use the [actual generators](finite-without-return.md#2-normal-generators), with local a and s(t) = λh.t h I. Write E,D for the two raw prints Vδ.

    f₀ = λf g t y u.f f g t (a E(t)) ((f f g s(t) y (g f g s(t))) u)
    g₀ = λf g t.(f f g s(t) (a D(t)) (g f g s(t))) (g f g t)
    Hₖ(M,W) = f₀ f₀ g₀ Nₖ (a M) W,              Gₖ = g₀ f₀ g₀ Nₖ.

A tail W at k is Gₖ or a stage H at k+1 applied to another tail at k. At a finished forest generators and indices are literal, and payloads M can still reduce.

### Removing the contents of masks

Finish a join using cofinality on the literal F side. In R(c) each mask begins with a closed zero followed by operands. Steps inside can be ignored, since no such head can supply a binder. With z free the same holds. At the finished endpoint every surviving mask is inside a payload. For a closed zero look at the retained head subterm itself. Every closed exterior subterm is normal or the outer abstraction. Recursive spines contain the local a. No exterior ancestor of a payload can be a zero applied to a stack either, since on its left spine there is no closed zero. With z free use absence of z in the exterior.

Thus we can compare with whole masks replaced by inert letters. Restoring the concrete parts of the source replays all exterior steps and still gives a finished endpoint. Carry each hole with its local substitutions. Equivalently use a fresh variable applied to the list of local names and restore with a corresponding abstraction. No steps inside a placeholder are needed, and the extra applications for the local substitutions can be contracted upon restoration.

### Reading blocks with holes

Use the [finished forest induction](finite-without-return.md#reading-a-finished-forest) on the target, tracking damage in the source. At H the weak-head prefix must stop at a boundary of the five-step blocks. A neutral blockage cannot give the required literal generator head, and the intact stops have five through one arguments. The restricted suffix operates separately on the final spine. An entire masked stage or tail cannot reach its required form.

Follow the arguments f₀,g₀,Nₖ of the first operator along the root call f f g t. Each completed block passes them unchanged unless a whole occurrence there was replaced by a hole. Such a hole either blocks a required head step or persists in the corresponding argument to the end. The final arguments must reach the literal generators and numeral. The original arguments are normal even with inert letters, so must be intact. An index built by successive s operations may first be normalized. A damaged successor cannot normalize to the right numeral. After inserting Nₖ the administrative step in λh.Nₖ h I substitutes a fresh h, erasing no hole. Iterating this calculation gives the assertion for inherited successors, including when some step is blocked. Thus only the **first operator** could introduce a damaged print, and later root blocks use intact generators. With no block even the first operator must be literal.

Each front block places the old wrapper once in a child and retains the old suffix once. Neither y,u supplying them nor the surrounding child and tail spines can be holes. To check this use the tail comparison below. A neutral instead of a wrapper cannot reach a wrapper headed by a, and an intact wrapper travels as one piece. This also excludes a hole at a new wrapper or its head.

* A tail application still splits. Its stage operator cannot expose a binder, since this would replay on the intact stage. It cannot reach a finished terminal, whose immediate operator can expose a binder. Compare both children with smaller targets.
* A terminal reaching a terminal takes no head step before the restricted suffix and needs intact normal components. To reach a tail application it must complete the three terminal head steps. An earlier stop would, after restoring the holes, leave an immediate operator admitting a binder, which cannot give a stage. After the three steps check the smaller right tail g f g t **first**. It forces the supplied f₀,g₀ and index to be intact. The first g of that call might have served as a damaged first operator, but the later g supplies a forced intact argument from the same source. Replacing either whole occurrence by a neutral would fail the corresponding head or argument test. Then check the new child by the stage argument.

In this induction the arguments of a stage are forced before examining its smaller tail. At a terminal producing a tail application, the assertion at the smaller right tail forces the initial arguments of that recursive call. The smaller children have the same description with possible successor indices and arbitrary wrapper data. Thus the reasoning also works if many front blocks precede the smaller comparisons.

Consequently each final payload comes from an existing M or a print. A print introduced by a damaged first operator may have holes in E(t) or D(t), with an intact index up to normalization. Normalize the index copies there before testing convertibility. Restoring the neutral masks with their actual operands cannot unblock a head. Section 3 shows that any such print or old pending print matching a binder packet gives its original listed value. This uses only the specified stored stops.

Finally consider an existing decoded pair. A neutral hiding its binder, bound head or an application on the head spine cannot give a pair. A damaged normal tag cannot reduce to a normal tag. Thus only an original tag 0 with its second field available can supply the unnamed value. That field in the source is the V in §2. This proves the matching fact.

## 5. Transport and limitations

Let H be a closed system on a finite tuple, with closed maps S,T and some ℓ ≥ 0 satisfying on all closed inputs

    S F = H S,       T H = F T,       T S = F^ℓ,       S T = H^ℓ.

Take any tuple Y(z) whose closed values lie in every positive image of H. If Y(t) = S Xᵢ surviving, then Y is constant on closed arguments, with t as in §1. Indeed T Y has its values in every image of F by intertwining, and hits F^ℓ[Xᵢ], a surviving position. It is constant by (1). T is injective on the image of S by injectivity of F^ℓ, and every Y(x) belongs to this image by S T = H^ℓ. This works down any finite chain. For two successive changes compose the S maps forward and the T maps backward. The two intertwining laws give both composite laws with lag the sum of the lags. Apply the argument once to the composite.

### Changing the program for a whole power

There is a stronger open conclusion for a change of presentation. Suppose for some n

    H(x) = Fⁿ[x]    for every closed x,       Y(z) = H(T(z))    with z free.

If Y(z) has no reduct omitting z then (1) and the zero surcharge apply at the same hits as in §1, **even if all closed values agree**. H may change with n. With arbitrarily large n a hit forces open constancy. This includes arbitrary words presenting the power on closed inputs.

Join H(Ω) to Fⁿ[Ω] with Ω = (λv.v v)(λv.v v). Finish the n nested forests along the original packets. This needs only finitely many continuations by cofinality, working inside surviving slots. Every other print in each of these forests can be finished to a pair. Pull back the H path at Ω. Every marked copy is exactly Ω, since its only contraction returns it unchanged. Thus the result with x free still has the n nested forests, with possible changes inside their other data. The controls and pair tags contain no Ω. The innermost original Ω may so far be either x or literal Ω.

Apply (2) with Y = H and the list of fields of the first restored forest. For zeros c and positive n, Fⁿ[c] is unnamed since c has no binder and F preserves the complement. One field agrees with Fⁿ⁻¹[x] at every closed x by injectivity. At Ω this field must be the original, since every other tag-0 field there has a named value. Repeat in that field down to depth n. Hence each original field agrees with the corresponding power on closed inputs. At depth n the closed action is the identity, so the innermost Ω was x, by testing at I. For n = 0 the bound only needs the last mark argument.

Substitute T(z) in this presentation. It needs z since Y does. Each original field retains z by wrapper persistence and on filling t has the prescribed value by the preceding equalities. Compare to R openly as in §2. Cofinality works also on a finished forest with arbitrary data. Its distinguished packet needing z cannot meet a new closed print on the R side. This identifies the existing field in R openly with the next original field. On filling t that field gives the surviving predecessor by injectivity. The same descent proves the bound.

### Two overstatements

1. Constancy on closed arguments does **not** imply open constancy here. Let D be a normal-generator list identifying all closed inputs, with common value a. Every open D(z) needs z by survival of its old wrapper. At an expansion of Xᵢ exposing the anchor packet replace its field p by D′(z), where D′(z) is an openly varying family constant at p on closed inputs. For example in the fixed-proof schedule take D′(z) = R R z with R = λr z.F[r r z]. This works also at threshold B > 2 by the [two-step estimate](cycle-certificates.md#4-consequences-for-interpolation-and-counting). The new family takes only Xᵢ on closed arguments and needs z by persistence of the changed slot. It cannot have preimages under all powers with z free in the new program.
2. Even open preimages on the **other system** need not transfer openly. Take H(x,y) = (F x,D y), S x = (x,a), T(x,y) = F x and ℓ = 1. All four laws hold on closed inputs. Put W = λw z.D(w w z). Then (Xᵢ,W W z) has preimages under every H power with z free, always takes the value S Xᵢ on closed inputs, and needs z by [open transport](open-transport.md#2-keeping-the-whole-open-family-apart). The rate schedule supplies actual surviving examples for both tests.

### What remains

The proof cannot be applied to an arbitrary solution by treating its constant family as varying. In particular at a named value the named equality test can itself cover every input. At p a selected packet can also enter arbitrary released code. Thus this method neither separates p from the proposed swap in the fixed-proof program nor counts points outside the names. The next question is whether an **unlisted** periodic return forces a varying family of periodic values containing it. Such a family would already give infinitely many by the range theorem if the period were bounded. For a proof one needs a way of changing the return without destroying its β-equation.
