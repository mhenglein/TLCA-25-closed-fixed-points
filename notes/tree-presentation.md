# Why three list presentations collapse

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853698154) · [Selector](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853919563) · [Merger](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853947566) · [Implicit laws](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7854003077) · [Checks](../reviews/tree-presentation.md)

Use finite untyped λ-terms modulo pure β. Terms are closed unless a free name is indicated. They may diverge. Write I = λx.x and K x = λz.x with fresh z. A class means a β-class.

* There is an exact selector test for a proposed finite **exhaustive** list. It gives a short upper bound on all closed solutions for a new candidate. But the very links implementing the test force all its targets to coincide.
* The [raw word construction](raw-products.md#1-a-ground-presentation-with-a-closed-return) **always has singleton image**. Its [stopped version](stopped-products.md#1-terms-and-the-test) always reaches the stop. Thus a shortcut actually occurs in its finite support.
* Replacing letters by a binary tree and making the return hold by open reduction still forces a singleton monoid. This obstruction applies even to **implicit** associativity laws. It needs no commutativity or pricing of joins.

These are ordinary arguments with a [focused Lean check of the two readings](../reviews/tree-presentation.md#checks). They rule out particular implementations of [the monoid route](finite-joins.md#2-from-finitely-many-idempotents-to-every-count). The existence of another implementation and [TLCA 25](../research/problem.md) remain **open**.

## 1. Two readings at one argument

Say a closed H has the following property. For each closed s there is a closed binary D, allowed to depend on s, with

    D(x,s) = H x,          D(s,y) = H y                                  (1)

for every closed x,y. Call s the pin. No algorithm choosing D is required.

**Consequence.** Any closed L ∘ H ∘ M has exactly one periodic class, counting all positive periods together. Indeed preprocess both arguments using M at the pin M s, then postprocess by L. This proves (1) for the composite and hence also its positive powers. For any two periodic points take a common period. At that power we have two fixed points a,b and for each s a program satisfying just D(a,s) = a and D(s,b) = b. The [two adjacent tests](diagonal-chains.md#1-the-two-adjacent-tests) give a = b. Existence follows by self-application.

Recall that last diagonal. Have t,u wait for programs E,G and proofs of

    E(a,t) = a,    E(t,b) = b,    G(b,u) = b,    G(u,a) = a.

Both exist, using reversed arguments for G. Let U = E t and V = G u. For point(F) = (λw.F(w w))(λw.F(w w)), with w fresh, form

    p = point(λz.E(a,V z)),             q = point(λz.U(G(b,z))).

The successful waits return V p and q respectively. This uses the [finite syntax of the waits](binder-return.md#a-waiting-program-with-a-specified-failure-path), obtained by the numerical recursion theorem. Unfolding gives p = E(a,t) = a and q = U(G(b,u)) = U b = b. Hence t = V a = a and u = b. Substituting t for a and u for b inside the point bodies gives literally the same body λz.U(V z). Thus a = p = q = b.

The closure works for several calls at once. If each Hᵢ satisfies (1), so does x ↦ L(H₁(M₁ x),…,Hₙ(Mₙ x)) by using the n witnesses at Mᵢ s in parallel in the expression for L.

**A useful dichotomy.** Suppose H is given both by A₀ and by B₀ pointwise on closed inputs. Assume a c.e. β-invariant predicate P on pins, and for each pin s either P(s) or a D with

    D(x,s) = A₀ x,         D(s,y) = B₀ y                                 (2)

as equations at **free** x,y. If P fails once, H satisfies (1). In fact existence of such a D is also c.e. and β-invariant, by searching for the program and two proofs. Two such predicates covering all closed terms cannot both miss a class. Otherwise wait for a proof of either predicate at the wait's own text and return a missed term for the first proved predicate. Dovetail the searches and break ties in a fixed order. The wait must succeed and the result contradicts invariance. Only the search for (2) needs open equations. The identification of the two functions is used on closed inputs only.

All the tests work with a fixed finite tuple of arguments. Apply them to one argument by taking Church projections, and specialize by the tuple constructor. Every tuple is reached and the projected components of even a malformed argument are closed.

## 2. The list gives two readings

Use the literal abstraction J[X] of [C021](../research/claims/C021.md). The same proof works for the [six and four argument version](moving-stop.md#1-the-observations) or the [Scott version](marker-pairs.md#1-lists-and-old-positions). In each case write Pᵢ,Qᵢ for the two raw sources. At level i inside the abstraction with fresh binder a, write Cᵢ(x) = Hᵢ(x,Gᵢ), with the wrapper a x understood. Thus J[x] = λa.C₀(x). The two expansions are

    Hᵢ(x,w) →* Hᵢ(Pᵢ, Cᵢ₊₁(x) w),           Gᵢ →* Cᵢ₊₁(Qᵢ) Gᵢ.           (3)

All expressions are literal after plugging in the displayed parameters. Going through i fronts gives a context taking Cᵢ(x) to the expanded body C₀(x), with exactly one occurrence of that item.

**At a printed pair u = Pᵢ, v = Qᵢ**, replace that item by

    Hᵢ(x, Cᵢ₊₁(y) Gᵢ).

Reclose a and abstract the two arguments x,y outside it. This D gives

    D(x,v) = J[x],           D(u,y) = J[y]                                (4)

by a back and a front, respectively. Both equations hold openly. One may replace u,v by any β-equal spellings and exchange the two sides by transposing D. Even a trivial link u = v gives (4).

**At any common reduct R of J[u],J[v]**, we have the following alternative.

1. u and v join at an endpoint strictly smaller in node count than R, or
2. some closed D gives (4) openly.

Use [A027 §1](../research/approaches/A027.md#1-the-ordered-certificate). A leaf gives the first alternative. Otherwise orient the top link at level i as Pᵢ to Qᵢ, transposing if necessary. The two subcertificates give

    Cᵢ₊₁(u) = Cᵢ₊₁(Pᵢ),            Cᵢ₊₁(v) = Cᵢ₊₁(Qᵢ).

Indeed each link at a deeper address is realized there by (3), and joins transport by congruence. In the context above use instead the item

    Hᵢ(Pᵢ, Cᵢ₊₁(x) (Cᵢ₊₁(y) Gᵢ)).

At y = v this is a front and a back from Cᵢ(x). At x = u it is two fronts from Cᵢ(y). No lifting through a quotient or substitution for an arbitrarily copied occurrence is involved.

For clarity, the extraction uses only the common endpoint, before any further completion. At a stage factor both paths by weak head steps, followed by internal reductions. Each full front prepends an item. With at least two operands left the two last operands give the wrapped front and the tail separately. With one, open the pending abstraction at a fresh tail variable. Its body has the former front in the last child before that variable. Any extra fronts prepend items. Item operators have no abstraction reduct, so this last child can be compared in the two bodies at a proper subterm. In the tail each nonempty item application is likewise permanent. A terminal G must complete its block to match one, since at earlier stops its immediate operator still admits a binder. Thus the lists align and read Pᵢ repeated, the old input, then Qᵢ repeated. Compare the old positions. If equal, descend there to a join or a smaller stage comparison. Otherwise the two positions give smaller comparisons from the two inputs to opposite ends of this link. A direct join needs no descent. This is the [ordered argument](../research/approaches/A027.md#2-a-record-of-the-positions) with the same last two operands and terminal test for all three block lengths. It also explains why the smaller join in case 1 concerns R itself.

**Implicit identity theorem.** Suppose for all closed t

    J[A t] = J[B t] = H t.                                                 (5)

Then either A t = B t for every closed t, or H satisfies (1). At a pin where A s ≠ B s, confluence and the second alternative give (2) by precomposing the slots in (4) with A and B respectively, using A₀ x = J[A x] and B₀ y = J[B y]. Apply the dichotomy with P(s) meaning A s = B s. In particular, if any L ∘ H ∘ M has two periodic classes, the payload identity holds everywhere. No assumption is made about which pairs were printed.

## 3. A selector for an exhaustive list

Let F be **any** closed operator. Let p₁,…,pₙ be a nonempty finite list of fixed points, with repetitions allowed. It is exhaustive if and only if every closed fixed X admits a closed n-ary Cₓ with

    F(h X) = Cₓ(h p₁,…,h pₙ)            for all closed h.                 (6)

The choice of Cₓ may depend on X. For a listed X use F after the corresponding projection.

For the converse suppose X differs from every listed class. Use the [single wait with several calls](separated-products.md#1-a-test-with-more-than-two-calls) for anchors X,p₁ and the observers

    U(h) = F(h X),               V(h) = Cₓ(h p₁,…,h pₙ).

Indeed U(K X) = X and V(K p₁) = p₁ by (6) with the constant program. At the permanent wait t we have U(t) = V(t) by (6). Track just the displayed operators t at a common reduct. They cannot supply a binder. Coincidence of opposite marks requires a join of their immediate operands, hence X = pᵢ for some i. Otherwise, after advancing the outer marks to clean stages, opposite marks are disjoint. Replacing the two groups independently gives the forbidden open arms D(y,t) = U(y), D(t,z) = V(z) of that test. This uses arbitrary reduction under binders and allows copying and erasure. It requires no terminating behavior from X, the pᵢ or h.

**An implementation for two targets.** Choose disjoint tags for E,Z,A(u),B(x,v,w), using tuples with four distinct first fields. Put

    P = J[E],           Q = J[Z],          F x = J[A(x)],
    Cₓ(v,w) = J[B(X,v,w)].

Print E — A(P) and Z — A(Q). Whenever a proof of F X = X is enumerated, include for every closed h the link

    B(X,h P,h Q) — A(h X).                                               (7)

This is a c.e. prescription using actual finite terms. To implement it use [literal self-reference](congruence-feedback.md#3-self-reference-and-exactness) without the optional guard adding extra links. From a numerical program form the syntax of the list using a bounded stage simulation and decoding. The program knows that finite syntax by numerical recursion and uses it in the two initial links and in the enumeration of certificates. Use repetitions or a harmless E — E at unused stages. Each raw end need only reduce to its indicated term. No step tests an arbitrary supplied λ-argument for fixedness.

Thus F fixes P,Q and (6) proves every closed fixed class is one of them. **But P = Q.** Just use X = P and h = K s in (7). For every pin s we get a printed pair equal up to β to A(s), B(P,s,s). Transpose (4) and use arguments A(x), B(P,y,y). The two open arms give F x and Cₚ(y,y), the latter equal to F y on closed inputs by (7). Now §1 applies. Hence F has **exactly one** fixed class.

Nor can we rescue separation by implementing (6) with indirect links between the same tagged packets. For X = P the constant h instances already give (5) with unequal payloads. This proves the same collapse. More generally when F and Cₓ are both J of programs A and Bₓ respectively, the whole identity (6) must hold **before** applying J if F has two fixed classes. Use (5) on h and specialize h to K s to recover F. This last conclusion is independent of how (6) was obtained.

## 4. The raw product and the stop

In [Raw products §1](raw-products.md#1-a-ground-presentation-with-a-closed-return) write r s = d([s]) = J[pack([s])]. The rule [d(w)] — w at w = [s] gives a direct pair of inputs to J representing r(r s) and r s. Substituting the two variable versions into (4) gives arms for r ∘ r and r. They agree on closed arguments by the rule itself. Thus (1) holds for r. Every d(w) is fixed by r, so **all words represent the same class**, including the zero and the unit. Additional links cannot affect the argument. Even if only r(r s) = r s were known, the two payloads disagree at s = Ω, where Ω = (λx.x x)(λx.x x). The packet preserves its letter by projection and r Ω is an abstraction. This gives the same conclusion about r by (5).

For [Stopped products](stopped-products.md#1-terms-and-the-test) the raw spellings use S,K,I. Every pin has such a representative by bracket abstraction without η and the two arms transport along β. Use the *actual* printer, whose syntax includes the stop. If it never stopped, the fair enumeration would supply all these instances and all displayed labels would agree. A proof of equality of D(1),D(z) would therefore be found by the simultaneous fair search, a contradiction. Consequently the stop happens and the equality it found holds in that very finite table. By the [finite test](stopped-products.md#1-terms-and-the-test) some two distinct displayed spellings then have a cheaper path through the actual finite support, with all internal vertices outside the displayed set. This argument does not locate that path or imply collapse for every finite table. After the stop we no longer have all the return laws.

## 5. Making the return by unfolding

Try to remove the problematic links. Use literal substitutions into J, with all binders chosen fresh. Set

    D = λd x.d d (J[d d x]),             W x = D D x,
    r[x] = J[W x].

Here W x and r[x] denote the displayed syntax, and r as an operator means λx.r[x]. We have W x →² W(r[x]) so r[r[x]] = r[x] even at free x. At the [first test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853844916) J was a separate parameter. Inlining it avoids a pending application in the following descent.

**Claim.** Suppose r[A t] = r[B t] = H t for every closed t. Then H satisfies (1) unless for **every** closed t at least one of these equations holds:

    A t = B t,           A t = r[B t],            r[A t] = B t.          (8)

Fix a pin s failing all three and put U = A s, V = B s. Minimize the size of a common reduct of rⁱ[U], rʲ[V] over i,j ≥ 1, with powers expanded literally. The set is nonempty by confluence. Apply §2 to the two outer J's.

If we get (4), precompose its two arguments with

    x ↦ W(rⁱ⁻¹[A x]),              y ↦ W(rʲ⁻¹[B y]).

Open idempotence gives (2) with A₀ x = r[A x], B₀ y = r[B y].

Otherwise we have a smaller common reduct of W(rⁱ⁻¹[U]), W(rʲ⁻¹[V]). In **any** reduct of W T the last operand is a reduct of rᵏ[T] for some k ≥ 0. Indeed [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) gives a head prefix and a suffix of separate child reductions. At either of the two stops in a block the last operand is the current state, and a full block advances it by one r. Thus the common last operand gives a strictly smaller common reduct for some powers of U,V with exponents ≥ 0. If both are positive this contradicts minimality. If either is zero it gives one of (8) by idempotence. This exhausts the cases. Apply the dichotomy of §1 to the c.e. disjunction (8).

In particular when A t and B t always have head normal forms, only their actual equality can occur in (8). A literal r-value is an abstraction whose body has no abstraction reduct and never reaches a variable head, by the perpetual front steps in (3). For example the pair ⟨u,v⟩ = λs.s u v has a head normal form even when both fields diverge.

A price test fails already for this implementation. If U₀,…,Uₙ is a β zigzag of single steps from r[X] to r[Y], use the chain

    r[X], r[U₀], …, r[Uₙ], r[Y].

Every interior edge uses one step under a context. The end edges use the two steps of the open return. Thus the transitive closure of joins of cost at most two steps on each arm, restricted to literal r-values, is full β on those values. This fact by itself makes no assertion about which intermediates occur in a finite table. The [separate price control](../reviews/tree-presentation.md#delaying-the-unit-row) realizes a chain on actual operands while the direct comparison exceeds any prescribed parallel cap.

## 6. Unit laws suffice

Let a closed retraction ρ have image M and suppose a closed operation m gives a monoid on M with identity e. Write m(x,y) = J[A(x,y)] on M. There is no restriction on the program A. The two expressions

    A(m(x,y),z),            A(x,m(y,z))                                   (9)

give the same output after J for x,y,z in M. Apply §2 on a tuple of arbitrary inputs, precomposing each projection with ρ. The common output specializes at (x,e,e) to x for x in M. If M has at least two classes, §1 therefore forces (9) equal **as payloads everywhere on M**.

In fact the two **unit** laws already give A(x,e) = A(e,x) on M in the nontrivial case. Compare the two sides after coding on x = ρ t, recovering ρ t. This rules out a genuinely ordered payload even without associativity.

Independently, if A is injective on ordered pairs from M the equality in (9) is impossible. It implies m(x,y) = x and z = m(y,z) for all x,y,z in M. Using the unit now gives a singleton. This includes any genuine ordered pairing, with or without a fixed tag. The proof also applies when m(x,y) = r[A(x,y)] for §5 and A has head normal values on M, by (8).

In particular take E = I, Z = K, e = r[E], z = r[Z], M the image of r and

    m(x,y) = r[⟨x,y⟩].

Print pairs of W arguments giving associativity, unit e and absorption by z on all displayed operands r[T]. These are c.e. by the syntax construction of §3. Then **M is a singleton**, even though no return links were needed. The constants E,Z and the pair constructor have different head forms before coding, and the two pair fields can be recovered by projection. The merger takes place after coding.

Even without a specified identity, an associative product of either form with the stated injectivity (and head forms in the r case) on a closed retract cannot have a finite number of idempotents above one. Otherwise [Finite joins §2](finite-joins.md#2-from-finitely-many-idempotents-to-every-count) gives a nontrivial monoid corner with a closed retraction, using precisely the restricted multiplication. The argument just given excludes it.

**Limit and pivot.** The exact selector test supplies an upper bound if its equations can be implemented, but printing them separately destroys separation. No reason is known that arbitrary operators with a finite list would have to implement the test by such links. In particular the choices of Cₓ can simply be different projections followed by F. The question for a general obstruction is whether equality forced by a finite exhaustive list can produce the two independent readings in §1 without a list constructor.
