# Congruences cannot select fixed points

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847493918) · [Separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7847708218) · [Review and checks](../reviews/binder-return.md)

Use pure β on finite untyped terms. All inputs, maps and solutions are closed unless indicated. They may diverge. A zero is a closed term without an abstraction reduct.

Suppose P identifies **one pair under every closed context**. More precisely for some u ≠ v,

    P(h u) = P(h v)    for all h.                                         (1)

Then **C ∘ P ∘ W has exactly one periodic class**, for all C,W. In particular there is no nontrivial closed selector of representatives of an applicative congruence. In the [infinite binder construction](portfolio-transfer.md#strict-cancellation-at-a-specified-join), adding the return equations to the theory that the program itself implements identifies everything. The obstruction does not depend on the number of binders, on the printer or on an order of construction.

The key fact is a converse separation property of *any two different classes*. We also use it to strengthen the [complete histories](../research/approaches/A034.md) even when F is not injective. For **every** F fixing a finite list of at least two distinct classes there is a family of complete histories indexed by all closed β-classes. Different parameters give disjoint components. No point on any history can be taken into the list by **any** closed map fixing at least two listed classes. This last restriction does not require that map to commute with F.

These are ordinary proofs. The [fixed count](../research/problem.md) remains **open**. The histories all miss the fixed set when the finite list exhausts the fixed classes.

## 1. Separating two classes

**Theorem.** Given any nonempty finite set A of distinct classes, there is a single closed zero T such that

    L(T u) = R(T v),       L a = a,       R b = b,       a ≠ b in A
                   imply  u = v.                                        (2)

If A has at least two members take L = R = I to see injectivity. More generally all nonnegative iterates of any F fixing A separate different parameters even at different times. The two observers L,R may fix different classes and need have no common fixed point. For a singleton the statement is vacuous.

### A choice for each pair

Let K x = λw.x with w fresh, I = λw.w and

    point(M) = (λx.M(x x))(λx.M(x x)),     μ(P,R,Q) = point(λz.P(R(Q z))).

Here x,z are fresh. Use both unfolding of point and its compatibility with β on the **term** M. The following trick is related to the [Plotkin–Simpson proof, Selinger §3, Theorem 3.7](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf#page=8).

Order each unordered pair a,b so that, on a certified R fixing b, we can effectively produce P,Q with

    P a = Q a = a,                   a ≠ μ(P,R,Q).                       (3)

The ordering and any constants in the procedure are nonuniform. To see this, start with either order. If every R fixing b admits S fixing a with μ(I,R,S) = b, search for S and the two β proofs and use P = I, Q = S. Otherwise fix a counterexample R₀ fixing b and **reverse the order**. On input S fixing the original a use P = R₀, Q = I. Then μ(R₀,S,I) = μ(I,R₀,S) differs from the original b. This gives (3) in the reversed order. Only finitely many such choices are required. Neither branch tests β-inequality on a supplied term.

For an ordered pair suppose we have a certificate at t consisting of L,R,u,v,D with L a = a, R b = b and the two **open** equations at fresh y,z

    D y t = L(y u),                  D t z = R(z v).                    (4)

There is no test u ≠ v. With P,Q as in (3) the following reply is impossible.

    t = K(Q w),          w = point(λz.P(D (K a) (K(Q z)))).             (5)

Indeed unfolding w and using the reply gives

    w = P(D (K a) t) = P(L a) = a.

Hence t = K a. Now under the binder in w replace K a in the **first** position by t. The second equation of (4) gives w = μ(P,R,Q), contradicting (3). The open equation justifies changing the body before applying point. Equality on closed arguments alone would leave a gap here.

### A waiting program with a specified failure path

We recall the [implementation](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) to specify what happens even if a program waits forever. A computable family of instructions indexed by j may inspect the actual finite syntax of any of the waiting terms tₖ. On return of closed syntax V at j we require tⱼ = V. On a permanent wait we require cofinal stages

    tⱼ = W(j,0),      W(j,s) = B B C ⌜j,s⌝,            B = λd c n.c I c n d.

Here ⌜j,s⌝ is a Church numeral coding the pair. C is closed normal. At a failed bounded stage the path goes to W(j,s+1) by actual reduction.

For precision start with a proposed numerical index e for the instructions. A universal simulator at e tests for return within s steps. On success decode the answer by a closed evaluator for [numbered syntax](../research/approaches/A029.md#2-enumerating-all-the-open-proofs). On failure output d d c applied to the next numeral. Form C by prefixing each application of this program by a guard variable and abstracting it. Thus C I c n d runs the program. This production of C from e does not run e. Kleene's recursion theorem supplies e executing the instructions with exactly these texts for the tₖ. The bounded simulator always terminates. In the failure case, with c,d still fresh, the required result is normal. Confluence gives a reduction to it. Substituting C,B then gives the claimed step between stages. At the first success, conversion to the decoded answer suffices.

At a permanently waiting j the only redex of a stage is B B. Each transition therefore begins with a complete development. The [diamond argument](guarded-arguments.md#2-a-general-erasure-lemma) shows every reduct of tⱼ reduces further to a stage. For a competing path of r parallel steps, completing its first step to the development and pushing the remaining rectangle past the rest of the transition leaves at most r−1 steps on the stage side. Iterate. Consequently tⱼ is a zero and **no proper subterm of any stage is a closed zero**. Indeed B B and B B C reach binders and the other proper subterms are normal. These properties are needed only in the permanent wait case.

### Lifting a collision

Suppose t is permanently waiting and L(t u) = R(t v) with u ≠ v. Mark the indicated occurrence of t on each side and track those two histories to a common reduct. A step inside a mark leaves a reduct of the closed zero. A step outside may move, duplicate or erase marks, including under binders, but cannot use a mark to supply an abstraction. Each survivor is still the immediate operator in an application to a reduct of the original u or v. This parent application cannot contract. The operand began closed so substitution into surrounding terms does not change it.

Marks within each history are disjoint. At the join, advance the outermost marks of either history to a common late stage, transporting the other marks. There are only finitely many initial positions. Strict nesting can no longer occur since an inner mark would be a proper closed zero in the stage. Coincidence is impossible since the immediate right child would give a common reduct of u and v. There can still be marks *inside the operands* and the two sets of **calls** can nest. We replace only the disjoint **operators**.

Replace the first group by y and the second by z, abstracting both to give D. For the first path, replay with y for the original marked t and skip contractions internal to its copies. Marks from the other history in the endpoint can be restored by substituting t for z and advancing to the same stage. This gives D y t = L(y u) openly. The other path gives D t z = R(z v). Empty groups cause no problem. Occurrences of t already in L,R,u,v need no special treatment.

### End of proof of (2)

Use a single wait. Search for any certificate (4) in any chosen orientation, including proofs that L,R fix their assigned classes. Upon discovery compute (3) and return the text on the right of (5). Any such search success gives a return and hence a contradiction. Therefore the term T waits permanently. A violation of (2), with sides exchanged if necessary, would give exactly the certificate by the lifting argument. This proves the theorem.

An alternative avoiding the choice in (3) for **one** pair computes two waiting terms in opposite orientations. Both search for the same first pair of certificates, one at each term. On a joint hit use (5) with P₀ = I, Q₀ = R₁ and P₁ = R₀, Q₁ = I. The calculation up to w = μ(P,R,Q) now identifies the two distinct classes since μ(I,R₀,R₁) = μ(R₀,R₁,I). Thus there is no joint hit. At least one of the two zeros has (2), without an effective choice of which.

## 2. Closing the representative question

Suppose (1) holds. It says exactly that the kernel of P contains a nontrivial applicative congruence. In one direction use the congruence to compare h u and h v. In the other use the relation on inputs x,y given by P(h x) = P(h y) for all h. It is compatible with application on both sides by composing h with one application on the left or right. Taking h = I puts it in the kernel.

H = C ∘ P ∘ W also satisfies (1) for the same u,v by composing W with h. So does every positive power Hⁿ by postcomposition. Two distinct fixed classes of Hⁿ would contradict (2) with L = R = Hⁿ and h = T in (1). The usual point(H) supplies a fixed class, and comparing at the period of any periodic point proves the assertion about all periods.

The [finite elimination argument](separate-inputs.md#1-finite-elimination) applies to finitely many separate Pᵢ satisfying (1), even for different pairs. In an equation x = C (P₁(W₁ x)) … (Pₙ(Wₙ x)), freeze the first input at a. By induction the resulting equation has a unique solution U a, with U closed by applying point with a as parameter. Every original solution therefore satisfies x = U(P₁(W₁ x)), which has only one solution. At n = 0 the equation is constant. Postcompose as above for powers. This also covers simultaneous systems packed on output as Church tuples. It does not automatically allow recursive inputs capturing local variables.

In particular let P be a [representative selector](quotient-representatives.md#1-ordinary-syntax). Thus P(P x) = P x for all closed x, and its kernel is compatible with application. If P is injective it acts as identity by cancellation. Otherwise (1) holds and every P x is the unique fixed class. Hence **P is either identity or constant on closed inputs**.

For a direct application take [equation (2a)](portfolio-transfer.md#strict-cancellation-at-a-specified-join) there. In that graph X ranges over **all** closed inputs. Let Θ be the least applicative congruence containing β and

    P X = X     for every closed X,                                     (6)

where P is the encoder built with Θ. This is a legitimate enumeration. From a proposed enumerator index e write the exact encoder text Pₑ, using a universal simulator at e in the numerical part of the literal dispatch. Enumerate all finite congruence proofs using (6) with that text. Take an index computing this enumeration at its own text by the recursion theorem. The construction of the program uses the index, without any need to finish its enumeration. Equivalently decide finite proof certificates at numbered addresses. The graph maps each closed input to its class for this very Θ. Its required properties follow from the congruence laws, including if Θ is total. Neither consistency nor a negative equality test is a premise of (2a).

Consequently P X = P Y in β exactly when X Θ Y. By (6) this gives idempotence in β. P cannot act as identity since every output admits a binder, whereas Ω = (λx.x x)(λx.x x) does not. Thus **Θ is total**. Adding more enumerable equations to (6) does not save any distinction. This includes postulating distinguished fixed points in that same theory.

Even without (6), if Θ strictly contains β, no choice of closed preprocessing and postprocessing of P can give a second periodic class. This conclusion requires (1). Classifiers defined by equivalences that fail compatibility and contain no nontrivial congruence still require separate analysis.

## 3. A single family of complete histories

Now let |A| ≥ 2 and suppose F fixes all its members. We can find a computable sequence of closed terms H₀,H₁,… with

    Hⱼ = λp.F(Hⱼ₊₁ p),                                                    (7)
    L(Hₘ u) = R(Hₙ v),     L a = a,    R b = b,    a ≠ b in A
                     imply  u = v.                                      (8)

This extends [A034 §§1–4](../research/approaches/A034.md#1-statement) from separable parameters to arbitrary different classes at a noninjective F. The construction uses the same nonuniform finite choices as §1. In particular Hⱼ can be an abstraction. The zero property will apply only in a hypothetical failure.

For the instructions for tⱼ = Hⱼ use a computable schedule of finite certificates for the hypotheses of (8) in the chosen orientations. Require j ≥ max(m,n). Give every possible certificate a slot, using padding or repeats to ensure the bound. Check the **literal** terms Hₘ,Hₙ, also when m or n equals j. The ordinary return is the right side of (7). Return ordinarily on an invalid certificate. For a valid one put

    L′ = L ∘ F^(j−m),           R′ = R ∘ F^(j−n).

They still fix a,b respectively. Start two simultaneous searches.

* A proof of u = v gives the ordinary return.
* An open certificate (4) at tⱼ with L′,R′,u,v gives the reply (5) with these data, including the computation in (3).

Choose a deterministic tie rule. No program can give the second reply by §1. If some position does not return ordinarily, take the least such j. It must be a permanent wait at a valid certificate, with u ≠ v. By all preceding ordinary returns,

    L′(tⱼ u) = L(Hₘ u) = R(Hₙ v) = R′(tⱼ v).

This also covers either exponent zero. Now §1 lifts this collision to (4) at the waiting term, impossible. All positions therefore return ordinarily. At each valid certificate that requires a proof of u = v. This proves (7) and (8).

Set Z(u,−m) = Hₘ u and Z(u,k) = Fᵏ(H₀ u) for k ≥ 0. Then F takes each integer time to its successor. Equation (8) holds at **all** integer times by absorbing positive powers into L,R. Two consequences follow.

* Distinct parameters have disjoint components under F. Equality after arbitrary nonnegative numbers of further steps, even different ones, would contradict (8).
* For L fixing a in A and any different b in A, no L(Z(u,k)) equals b. Otherwise use R = K b with a label v different from u in (8). Consequently any map fixing two members of A sends **every** history value outside A. With an exhaustive finite A this excludes even a single hit on the fixed set. No knowledge of that exhaustion is used by the instructions.

If any closed d never repeats under F one may in addition require

    Z(u,i) = Z(v,k)   iff   i = k and u = v.                             (9)

Interleave extra slots testing finite proofs Fʳ(H₀ u) = Fˢ(H₀ v) for r ≠ s nonnegative. On success at slot j return K d. At a first nonordinary slot of this type the equality would be between the (r+j)th and (s+j)th iterates of d. The preceding argument excluding a first nonordinary slot of the other type is unchanged. To test arbitrary unequal integer times advance both sides by the same amount to nonnegative times. This proves (9) with its stated hypothesis.

## 4. Limit and next question

With finite count above one, every collision-free family from §3 for the full list is forced away from every listed class. Its existence does not supply a single new return. The extra hypothesis of (9) would in fact forbid returns on that family. We cannot replace F by a classifier with congruence kernel while retaining two given solutions unless that kernel is trivial.

The next question is whether the **weaker** necessary condition on a candidate F can be contradicted from exhaustion. If F fixes two classes, for every u ≠ v the observations F(h u), F(h v) must differ for some h, and even a common zero h works for all such pairs. Can exhaustiveness supply a nontrivial congruence killed by a different closed observation with two recoverable answers? Applying the test directly to F cannot suffice without using exhaustion, since [injective operators](../research/claims/C010.md) already suffice for the counting problem.
