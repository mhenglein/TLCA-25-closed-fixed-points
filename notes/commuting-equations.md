# Two commuting equations with solutions outside every choice on a word

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731116215) · [Candidate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731309818) · [Guard](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731640202) · [Positive control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731683507) · [Checks](../reviews/commuting-equations.md)

There are closed F,G with F(G z) = G(F z) at a free variable z and a closed injection of all closed β-classes into their common fixed points. Nevertheless **every pointwise fixed-point choice applied to every nonempty word in F,G misses even the equation F m = G m**. This includes the two operators themselves. The exact calculation of all equalities of forward iterates at such a choice is in §3.

We also give a test at a *single* closed operator or set of operators. With a suitable action on queries, one fixed point that makes infinitely many different readings produces a closed injection into the fixed set. This treats all closed terms including nonnormal ones. In the commuting example even changing the initial query to block the proposed construction of a common solution still leaves zero or infinitely many common solutions. Whether zero is possible for that change is open.

These are ordinary proofs. The common count for two equations need not be the count at any word. In [A104](two-images.md) two common points are enforced by incompatible orders of the maps. [Honsell and Plotkin, Proposition 1](https://homepages.inf.ed.ac.uk/gdp/publications/Completeness_lambda.pdf#page=15) prove a separation using two new commuting constants in an extended theory. Here all operations are pure λ-terms, equality is β alone, and the positive example has common points. [TLCA 25](../research/problem.md) remains open.

## 1. A condition on the readings of a parameter

Use Church pairs ⟨a,b⟩ = λk.k a b with projections L,R. Write I = λx.x, n̄ = λf y.fⁿ y, s u = λf y.f(u f y). Take a closed observation A and put

    H j = (A j) I I,            Vₜ x = λj.(H j)(λw.x j)t

with w fresh. A reading of M at n means there is a closed observer D with D(M x) = x j at fresh x, where A j = n̄. The term j may contain x. The observer may vary with n. Displaying a finite prefix of pairs and taking projections suffices. Merely finding x j in an erasable subterm would not suffice.

**Guard lemma.** If a closed M has readings at infinitely many n then

    t ↦ λx.M(Vₜ x)

is injective on closed β-classes.

**Open test.** Suppose uσ = n̄ for a substitution of terms for free variables and u I I has an abstraction reduct before substitution. Then u = n̄ openly. Mark the fillings in a reduction of uσ to the normal numeral. Restore those variables for outside steps. If a mark supplies an abstraction at a contraction, absorb the application into the mark, recording the restored call with its argument. Exterior substitutions act inside the recorded argument. A mark therefore always restores to a variable-headed term, even after absorbing a list of applications. This is the [application replay](contractive-tails.md#tracking-an-application) without any assumption of unsolvability. Rename the surrounding binders away from the parameters.

Every position of n̄ is demanded when applying to I twice through reaching the first binder of the result. A restored mark at either leading binder blocks its consumption. In the body each f passes to the unique next argument. A mark on the spine, its operator or the terminal y, including n = 0, blocks the display by reaching a free head. This would contradict the binder reduct by confluence. So no mark survives and the restored reduction reaches n̄.

**Guard proof.** For two different tags a,b, suppose there is a common reduct R of M(Vₐ x) and M(V_b x), x free. Use the literal abstraction for V at each tag, fully exposing its template before taking the join. Every free occurrence of x still has a first argument j. An original x j cannot fire or be separated from its argument, even if copied.

At each such site either H j has an abstraction reduct or the following three ancestors of x j are still present.

1. The abstraction λw.x j with w unused.
2. An application with that abstraction as operand and an operator convertible to H j.
3. The application of this result to a reduct of the original tag.

Indeed the two copies of j can reduce independently. Their equality is preserved by all enclosing substitutions. The first contraction consuming the displayed abstraction as an argument requires H j to reach a binder. The same is required to discharge the final tag. Once this condition holds it is preserved by further reduction and substitution. This argument follows each copied x separately, including a copy arriving inside another query. If a mark on one occurrence loses its ancestors, the open binder assertion already holds for that occurrence.

If the binder assertion fails at a site of R, the same three ancestors on the other path would identify the different tags. Hence H j has an abstraction reduct at every site. Take any reading D(M x) = x u with A u = n̄. Substitute Vₐ x for x. With v the corresponding instance of u we have A v = n̄ and H v = I. Hence

    D R = D(M(Vₐ x)) = (Vₐ x) v = x v.

In a join to x v, the free head x must come from one of the finitely many sites in R, since D is closed. Its first argument is convertible to a substitution instance of that site's j. To verify this, track the first application x j at each contraction. It cannot be contracted. An exterior step either discards it, copies it with any surrounding binders renamed, or substitutes into its argument. Interior reductions preserve the equation after substitution. Thus A j has an instance convertible to n̄. Since (A j) I I had an abstraction reduct openly, the open test gives A j = n̄ before substitution. Each site supplies at most one n, contrary to infinitely many readings. This proves the guard lemma.

**Use at a fixed set.** Suppose M is a common fixed point of any collection of closed operators, including a single one. It is enough for the above transformations of M to be fixed there for all closed t. One can check this directly or use commutation with these transformations on all closed inputs. Then the guard lemma yields an injection into the actual common fixed set. All [computable classifiers total on that promise](marked-answers.md#2-what-a-classifier-can-see) agree on the injection. Precomposition gives a total β-invariant classifier on all closed terms. In particular a finite exhaustive list cannot exist, since it would give different labels by search. Under finite count a common fixed point with this preservation property admits only finitely many readings at A, even with observers of unbounded size.

## 2. Moving along a sequence of readings

Take closed maps Pᵢ, possibly just one, and a starting point e. Suppose

    H(Pᵢ j) = H j      openly for each i,             H e = I.

Define Sᵢ x = λj.x(Pᵢ j) and Fᵢ m x = ⟨x e, m(Sᵢ x)⟩. A common fixed point M gives another common fixed point λx.M(Vₜ x) for each t. Indeed Sᵢ(Vₜ x) = Vₜ(Sᵢ x) by the open identity and (Vₜ x)e = x e.

For any word with indices i₁,…,iₖ one can read x applied to Pᵢ₁(…(Pᵢₖ e)…). Unfold along those indices, then take another first field, using any one of the operators. The closed observer is k successive right projections followed by the left. Thus, for a nonempty set of indices, if A takes infinitely many different numeral values on the orbit of e the common fixed count is zero or countably infinite. In the singleton case it is infinite by the fixed point theorem. This argument requires no commutation.

### A commuting pair

Now use A = L, the first projection. Write

    B(a,v) = ⟨⟨v,a⟩,I⟩,            h u = u I I,
    P j = ⟨s(L j),R j⟩,         Q j = ⟨s(L j),B(h(L j),R j)⟩.

Take any closed c satisfying c = B(I,c), and eₙ = ⟨n̄,c⟩ with start e₀. Both P and Q advance eₙ to eₙ₊₁. They commute on a free j by h(s u) = h u. Write S,T for the shifts by P,Q respectively and F,G for their operators. These commute openly, since the second reading is x e₁ in both orders and S(T x) = T(S x).

For an actual common solution let Y be any closed fixed point combinator, for example Turing's. Put

    q(i) = Y(λr.B(h i,r)),        c = q(0̄).

Then q(i) = B(h i,q(i)) at a free i and q(s i) = q(i) openly. Therefore both P and Q take d(i) = ⟨i,q(i)⟩ to d(s i). Choose a closed N by ordinary recursion satisfying

    N y = ⟨y 0̄, N(λi.y(s i))⟩

with y free, and set M = λx.N(λi.x(d(i))). Substituting gives both required equations with x free. The abstractions agree by β alone. By §1 the common fixed points include the entire injection.

## 3. Exact returns at a word

For i,j ≥ 0 let W(i,j) apply i copies of F and j copies of G. Use the identity at (0,0). For positive length use the literal abstraction over m given by composition. For free m we have

    W(i,j) m = λx.⟨x e₀, ⟨x e₁, … ⟨x e_{i+j−1}, m(Sⁱ Tʲ x)⟩ … ⟩⟩.         (1)

This follows by induction on the word, using the movement of the initial query and commutation. The displayed right side is one literal block.

**Exactness of the states.** For x free,

    Sⁱ Tʲ x = Sᵖ Tᵘ x       iff       i = p and j = u.                    (2)

Apply to a fresh z and cancel x. The two arguments are the corresponding iterates of P,Q at z. First projection gives s^(i+j)(L z), second projection j repeated applications of v ↦ B(h(L z),v) to R z, including when the sum is zero. Detect the successor count by applying the first projection to two more fresh variables f,y. The result has exactly i+j heads f before z K f y, K = λa b.a. The second projection has exactly 2j first-child descents before the rigid head of R z. This proves (2).

### Changing the spelling of a word

Fix a,b ≥ 0 with d = a+b > 0. Let W′ be **any** closed operator agreeing on closed inputs with W(a,b). Then W′ is β-equal to an abstraction λm x followed by d literal pairs with final tail m(Sᵃ Tᵇ x). We allow the first fields of the pairs to depend on m.

Indeed apply at the zero Z = Ω I with Ω = (λx.x x)(λx.x x). Join to (1) specialized at Z, continuing to normalize the state. The state has a normal form. After the initial abstraction the head is x and the query at a fresh variable is a finite composition of P,Q, which normalizes by the expressions in (2) with that variable rigid. Mark Z in the left reduction. Its residuals cannot supply binders, so exterior reductions replay with a free m. No mark can cover a prefix binder or any part of its rigid pair spine. At the final application Z applied to the state, no mark can cover the whole application, by arity at Ω, or occur inside the normal state. It can only cover the operator Z itself, since its proper subterms contain no Z. If even that mark is absent, specializing m to Ω K gives the same final application, contradicting (1) by confluence at Ω. So the lifted tail has exactly the claimed form. W′ applied to free m reaches a binder, so W′ itself reaches a binder. Abstracting that application recovers W′ by β. No ω-rule or η-rule is required.

### The stabilizer

An ordinary pointwise choice Y means Y D = D(Y D) on **all closed** D. Put m = Y W′. Then for i,j,p,u ≥ 0,

    W(i,j) m = W(p,u) m   iff   (i−p,j−u) ∈ ℤ(a,b).                     (3)

In fact it suffices that m = W(a,b) m and m = r(W′) for a productive expression r(f), meaning it can expose arbitrarily many nested unary heads f. For ordinary choices productivity of Y f follows from just the tests at Ω and Ω Ω in [A108](closed-choices.md#2-why-the-tests-can-be-repeated).

**Proof.** The indicated multiples suffice by fixedness and commutation. For necessity use the literal block obtained for W′ inside r. Evaluate both sides at free x. First use (1) for the two outside words, leaving literal prefixes of pairs, possibly empty. At a call r(W′) v with state v the open productive computation reaches f r′(f) for productive r′ by A108. Upon specialization this gives a weak head prefix to the block applied to r′(W′) and v. Through every step up to but excluding consumption of v the last argument remains v. Its consumption displays a literal prefix of d pairs with next call

    r′(W′) (Sᵃ Tᵇ v).

There is no partial call between these d pairs.

Take a finite common reduct. At any call just described, [weak head factorization](../research/claims/C019.md) leaves either a pending application with last argument a reduct of v or a displayed pair. In the latter case the entire remaining literal prefix persists, since every pair has a rigid bound head. The former has an application root, the latter an abstraction. Peel equal displayed pairs in the common reduct, descending into their second components. Each descent goes to a strict subterm, so two pending applications must eventually be found at the same depth. This argument allows reductions under binders and independent reductions within arguments, even when one initial prefix ends inside another block.

After crossing k whole blocks on one side and l on the other the two pending states agree. By (2),

    (i,j) + k(a,b) = (p,u) + l(a,b).

This proves (3). In particular F m ≠ G m since (1,−1) cannot be an integer multiple of a nonzero nonnegative vector. Even F and G applied to **any translate** W(i,j) m differ. No word can have its fixed classes contained in the common fixed set. A nonempty word misses by the choice test, and the empty word fixes every term. In addition every nonempty word itself has infinitely many fixed points by translating its choice along an axis outside ℤ(a,b).

## 4. A start with the same digits

Change only c. This time put

    D = λd k.k(d d) I,            C = D D,            c = C.

We have C = ⟨C,I⟩ = B(I,C). Again §§1–3 give the count alternative and the exact word obstruction. Both starting streams have I in every digit, as seen by taking first projections repeatedly followed by a second. Here the construction with d(i) cannot work, even allowing different open query templates at the different sites of a fixed finite term.

**Open coincidence test.** Suppose P t = Q t openly and some substitution specializes t to ⟨n̄,C⟩. Then L t = n̄ and R t = C openly. We do not need t itself to be an open pair. Write u = L t and v = R t. Projection yields

    v = B(h u,v).

A reduction at the indicated substitution reaches some finite prefix of pairs with second field I followed on the left by D D. This follows by confluence, since D is normal and all reducts of C have that form, with the only next redex at the final D D.

Restore the parameters as in §1. All restored marks must be inside the I fields, including the two in the final drivers. Indeed the open equation for v demands arbitrarily many left descents with the pair binder and its rigid head. A restored free head would interrupt such a demand. In each driver the outer binder is needed for self-application and the inner one for display. Both occurrences in d d are needed. Replacing the operator by a free call blocks the next descent. Replacing its operand by a free call leaves the second driver applied to that call, causing a blockage one descent later at the latest. This checks every position outside the fields.

After the first driver has fired the restored second driver is applied to itself forever. Thus all sufficiently late digits are identical modulo β by inspection of this one finite term. The equation for v forces the alternating digits I,h u to agree. Hence h u = I, and §1 gives u = n̄ openly. Every digit must now be I. A surviving mark in an original I would give either a free head or an abstraction with free head in its body. Driver substitution cannot change such a head. Hence no mark remains and v = C openly.

In particular the two choices of c differ. Otherwise d(i) of §2 would pass this test and its first projection would be a fixed numeral at free i. The proof applies to any finite menu of open coincidences. Each can specialize to at most one of the designated queries.

**Limit of this exclusion.** A joint solution would give M(S x) = M(T x) for a fresh x. In a join a surviving use of x may compare P u with Q v at **different** arguments. Taking u = Q w and v = P w succeeds openly and reaches all eₙ with n ≥ 2 by specializing w. Thus mere agreement of the first arguments of x does not suffice here. In §1 the comparison worked because the same ancestors of x recorded both tags. We have no proof that every joint solution needs a finite menu of open coincidences.

## 5. Boundary for the original problem

We first considered listing commutations by the [exact list construction](finite-without-return.md#2-normal-generators). For proposed maps f x = J(A x), g x = J(B x) with tagged A,B, include (A(g t),B(f t)) for every t. A simultaneous fixed point X would itself supply the intervening link at t = X. Hence showing that a link is necessary would not exclude a new solution. We have not proved exact common counts by that route.

The example with q(0̄) shows that commutation and actual common solutions do not make a word choice find one. The guard test treats arbitrary solutions when the readings and the preservation law hold. No proof forces such a law or those readings from two fixed classes alone. At finite count above one can a change of representation preserving that count supply a closed observation with infinitely many readings and the preservation property of §1? This would decide [Q001](../research/questions/Q001.md) negatively.
