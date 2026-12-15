# Distinct answers agreeing at every closed argument

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735922055) · [Range test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7735971173) · [Payloads](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736070613) · [Two equations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7736224891) · [Checks](../reviews/closed-arguments.md)

There are closed injections A and B on the closed β-classes with **exactly two common fixed classes** for which

    A x t = B y u = Q₀

for one constant Q₀ and all closed x,y,t,u. Each of the two common answers gives Q₀ on every closed argument. **Any single closed operator having both answers as periodic points has infinitely many fixed classes**, including different classes that no computable β-invariant labelling total on its fixed inputs can distinguish.

More generally any nonempty computably enumerable (c.e.) set W of closed β-classes can be encoded as the exact common fixed set and exact intersection of the two images. Admission of just one encoded point as periodic at a single operator implies either a unique periodic class or infinitely many fixed classes there. This even holds for the codes outside W. All arguments include nonnormal terms. Equality means β-conversion alone. The two-equation result leaves [TLCA 25](../research/problem.md) open.

The earlier [construction using zeros](contractive-tails.md#5-arbitrary-tags-under-a-zero-that-consumes-every-argument) distinguished the encoded values after ordinary application, by cancellation. Here even knowing the values of all the functions on every closed input reveals nothing about their indices. We instead recover information from **one hit at a free argument**. Section 3 tests whether this can transport an arbitrary single operator to these codes. Sections 4–6 use it to separate one equation from two.

## 1. The coding

Write I = λx.x, Ω = (λx.x x)(λx.x x), ηv = λz.v z and ⟨p,q⟩ = λh.h p q, choosing fresh binders. We use ηv as syntax, without identifying it with v except when v has an abstraction reduct. A zero has no abstraction reduct. The width of a term is the largest number of disjoint redexes in it.

Use the [normal generators](finite-without-return.md#2-normal-generators) with a list repeating all closed pairs on every tail. Write J for the resulting classifier. J(M) means its literal output abstraction with M inserted. Thus J(M) = J(N) whenever both inputs are closed. Put

    E(x) = λz.Ω (J(⟨z,x⟩)).

All E(x) applied to all closed terms give Q₀ = Ω (J(I)). In §§1–3 we also allow the variant

    E(x) = λz.Z z (J(⟨z,x⟩)),

where Z is a closed zero with a reduct of width one below every reduct. In this version the answer on each closed argument is independent of x but can depend on that argument. Every code is unsolvable, with just one leading abstraction.

Recall the finite forest description of J. Under its binder a the root is B₀(M). A finished forest at level k has form Hₖ(M,T) with payload a M and tail T, which is either Gₖ or V U for a forest V at level k+1 and another tail U at k. Put Bₖ(M) = Hₖ(M,Gₖ). Let Pₖ,Qₖ′ denote the literal closed program expressions at index k, representing the listed classes by β. The expansions are

    Hₖ(M,T) →* Hₖ(Pₖ, Bₖ₊₁(M) T),       Gₖ →* Bₖ₊₁(Qₖ′) Gₖ.

Every reduct can be continued to a finished forest. This holds with open M too, since the proof by full development only reduces M inside its protected position. Each expansion starting from the literal forest carries the original payload once. Thus at any endpoint reached from J(⟨z,x⟩), with z fresh, some z occurs. Otherwise continuing to a cofinal finished forest could not recover z. Every occurrence comes from the displayed pair, which stays intact at the variable head a, even during unfinished reductions. The first application a M cannot fire or separate, and the pair inside never supplies a binder. So a common reduct with J(⟨u,b⟩), for b closed, also identifies u = z and b = x. The alignment needs care because u can itself contain pairs.

Here is a direct alignment check avoiding any assumption on the shape of u. The cofinal forest obtained from J(⟨z,x⟩) has its lone z as the first field of ⟨z,x′⟩, and the occurrence of this pair is the argument of the external head letter a. On the other side each surviving z from u is **inside** the first field of a pair which itself sits in a payload with that head letter. Neither u nor its reducts can contain a free reference to this surrounding a. On the path to that z the application of a immediately surrounding the pair on the first side must therefore be the application of a guarding the pair on the second side. Its first field reduces to z itself. This proves the assertion even for a partial reduction on the u side. In particular E is injective by opening its binder and cancelling at the zero.

One further consequence of the expansions is important. In **any** finished Hₖ(M,T) a closed M can be changed to any other closed term by conversion. Expand once and use equality of the closed abstractions λa.Bₖ₊₁ on those two inputs, applying them at a. The tail T is left intact. We will use this even when the rest of the forest has free variables.

## 2. One code returned on a tuple of codes

Let H be an expression in v₁,…,vₙ with n ≥ 1. Suppose

    H(E b₁,…,E bₙ) = E a

at **one** closed tuple. Then either H(v) = vᵢ or H(v) = ηvᵢ openly for some i, or for a single closed N of n arguments

    H(w) = E(N w)       for every closed tuple w.                         (1)

Here N w abbreviates application to all n entries. The last equation is asserted only for closed tuples. It controls even inputs without abstraction reducts.

**Restoring a variable.** Join to the displayed target and continue to a finished forest. In the variant choose the outside Z reduct of width one. Mark the supplied codes on the H side. A surviving bare mark is an abstraction reduct of E bᵢ, restored to vᵢ. When it supplies a binder at a redex, absorb the whole application and save vᵢ U, with the current argument restored in U. An applied mark is now inert. It has the form

    Ω C        or        Z′ D C,

where C is a reduct of J(⟨U(E b),bᵢ⟩), Z′ a reduct of Z and D a reduct of U(E b). This follows by moving the application before internal steps by substitution. Exterior steps substitute into saved arguments too. Thus omitting absorbed and internal steps and restoring the surviving marks gives a reduct of H(v), as in [the application replay](contractive-tails.md#tracking-an-application). Every mark has width at least two, since the zero and the body of J each retain a redex.

If an endpoint omits a local variable d, its restoration can lose d too. Induct on the size of the actual d-free endpoint, for arbitrary expressions specialized at the codes. A bare restored variable has no d. In an applied mark the specialized U has a d-free reduct as a proper subterm of the endpoint. Indeed the original pair survives inside C at a variable head. To see persistence even for closed arguments, track a fresh placeholder for the **whole payload** behind the head letter. External reduction cannot use it as a binder. Erasing it entirely would also work with a fresh variable as payload, contrary to cofinality. Thus induction applies to U. Perform the resulting erasures in each saved argument. Several absent names can be removed together by confluence. The saved argument can initially refer to local variables that have already disappeared from the actual argument.

**Positions.** Outside payloads the only possible marks are the whole output abstraction or its entire body.

* Neither kind can be inside the outside zero by width. In the variant an applied mark cannot equal Z′ z, since its last argument is an abstraction. Normal syntax and rigid variable spines cannot host marks.
* In a finished forest the generators and numerals are normal. Proper application prefixes of Hₖ and Gₖ reach binders, and their full applications have five and three arguments at the generator head respectively. In the Ω version an applied mark has just two arguments at the head λx.x x. In the variant the operator **before its last two arguments** has no abstraction reduct. This excludes Hₖ and Gₖ, since the corresponding prefix reaches a binder. At a tail V T that prefix is V without its last operand and still reaches a binder. In the Ω version the tail has six arguments. A bare mark cannot equal the binder of J with its whole body either, by these tests on its body. A bare mark is an abstraction, so all application positions are excluded for it.

If the entire abstraction is marked, H(v) = vᵢ. If the entire body is marked, open at z. Cancellation and §1 give U(E b) = z. Since the fillings are unsolvable and the answer is normal, genericity gives U(v) = z with the variables free. Hence H(v) = ηvᵢ. For genericity normalize the head and then its children, leaving unsolvable fillings untouched since entering one prevents a normal form. This applies also with other free names.

Otherwise lift the erasures of the local variables at each printed payload. Thus after restoration and reduction each such payload is closed except for v. The original payload has form ⟨z,a′⟩ with a′ a reduct of a. Neither a mark at its pair binder nor one on its rigid spine is possible. Restoring its second field and removing all local variables there gives one expression N(v). Upon any closed substitution reset all other payloads by §1. This forest with its original printed entries is a development of the template with the one payload changed. Further reductions on the original second field need not be replayed on the new N(w). This gives (1).

The same reasoning at a **Church pair** output gives a pair openly. In a join to the pair neither mark can cover the binder or the rigid spine. Remove the selector variable from both restored fields by the erasure argument. In particular when a returned code is E⟨a,b⟩, the last alternative in (1) has the stronger form E⟨N₁(w),N₂(w)⟩. Apply the pair observation to N at that tuple using injectivity.

## 3. Which actions can be transported?

An implementation H satisfying H(E x) = E(F x) for all closed x, for a given closed F other than the identity on closed inputs, exists exactly when

    F x = N(E x)            on all closed x                              (2)

for some closed N. Indeed §2 rules out both projections and gives (2) by injection. Conversely use H w = E(N w). This choice gives a bijection on the **entire** fixed sets via E. Every fixed w must be in the image. Every periodic w belongs to the image too, and return times correspond. For the identity action the projection works but can have other solutions.

One can defeat (2) even just on two fixed inputs distinguished by a given partial computable β-invariant labelling total on F-fixed inputs. Use the variant of §1, choosing Z before testing any N. Search on the program's own syntax for closed N,x,Y such that Y has an abstraction reduct and

    N(E x),   N Y

are both certified F-fixed and their labels halt with different results. On first success return λz j.Y z. This would make E x = ηY = Y, a contradiction. Use the [width-one search](forcing-power.md#3-preventing-recovery), replacing its success branch by a syntax interpreter returning this closed term. The initial program and the formula for E are fixed when the finite certificates are enumerated. Each failure advances from an application with just one redex to the next such application. As there is no success these stages are cofinal, so Z has no abstraction reduct and has the required widths.

Consequently any H returning E a at one coded input and E b at any abstraction input, where a,b are differently labelled fixed inputs of F, must be one of the two projections. Otherwise (1) gives the forbidden N. In particular for F of finite count above one take a classifier by search against an exhaustive list. No implementation is possible. This assertion concerns transport through **these particular codes**, chosen using the classifier. It assumes no universal effective exhaustive list.

The zero condition alone in the variant is insufficient. Fix closed a,b and choose Z by recursion with Z = Ω (E b), using the definition depending on Z itself. This is a zero by confluence. Put H w = λz.Ω w z (J(⟨z,a⟩)). Then H(E b) = E a, but H I is outside the image by cancellation, since I ≠ E b. At I neither projection gives H I. This explains the width requirement.

## 4. Reading an arbitrarily long sequence of first fields

Return to E(x) = λz.Ω (J(⟨z,x⟩)). Put C(u,v) = E(⟨u,v⟩). Call a point deep if one can write it as C(u,v), then write u in that form, and continue for every finite length. This is a property of β-classes. The fields are unique and there is no requirement that a λ-term recover them. In fact no closed map even recovers I and λx y.x from codes carrying those entries, by genericity.

**Dichotomy.** Suppose some deep W is periodic for F. Either every closed output of F is deep, or there is a closed injection of all closed β-classes into its fixed points.

First, whenever H(W) is deep, apply §2 to H, then to the expression giving its first field, and so on. Either every H-output is deep, or for every closed x, H x has one fixed expression

    C(C(… C(j(x),b₁(x)) … ,bₘ₋₁(x)), bₘ(x)),                           (3)

with m ≥ 0, closed operations bᵢ, and j(x) either x or ηx. At any fixed point of this expression with positive m the reading repeats indefinitely since the argument has an abstraction reduct. Now take T = Fʳ with T W = W. If T has the form (3) with m = 0, the very first use of §2 gives the power equation openly. The [power argument](contractive-tails.md#4-taking-a-power) gives F z = z or F z = ηz openly. Both fix all abstractions and hence a closed injection, for example x ↦ λz.x. Otherwise **every T-fixed point is deep**, including F W. Apply the same reasoning to H = F. If any F-output fails the test we have (3) for F itself.

For positive m write B(x) for (3) with terminal x in both cases, using the literal C template at each layer, and set

    M = λv t.B(v v t),          Y(t) = M M t.

One unfolding gives B(Y(t)), an abstraction. Thus ηY(t) = Y(t) by β and every Y(t) is F-fixed. They are pairwise distinct modulo the classes of t. Indeed in any reduct of C(u,v) open its outer binder at z. An occurrence of this z must survive, by §1. Every such occurrence is in the protected pair, so at its corresponding position the inner first field is a reduct of u. Thus a common reduct of two C terms contains a strictly smaller common reduct of their first fields. This argument compares with the very same endpoint on both sides, without first enlarging it.

In a common reduct of Y(t),Y(s) use [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). A stop before the final argument is consumed still ends in that argument up to reduction. A later stop is a reduct of the displayed abstraction. One of each cannot match. Two early stops give t = s. Two later stops give a smaller common reduct of Y(t),Y(s) by passing through the m first fields, impossible at a smallest join unless the labels already agree. This proves the injection, including for divergent labels.

## 5. Points testing the case of deep outputs only

Take two [jointly contractive lists](contractive-tails.md#1-contracting-all-the-lists-together) L,K using the normal generators. Prescribe no identifications on L, making it injective. The prescription for K will follow. Neither of these is the all-identifying J.

Here is the property we use. Given closed x,y, let D(x,y) be the applicative congruence on closed terms generated over β by

    Lₖ(h x) = Lₖ(h y),      Kₖ(h x) = Kₖ(h y)

for every closed h and every starting index k. If x = y in D(x,y) then x = y in β. The construction repeats all instructions on all tails. Whenever finite certificates give x = y in that congruence, it adds every pair h x,h y to both lists. Thus the generators in the certificate are all true by β and so is the conclusion. The extra links were redundant. This works with a prescribed enumeration depending on the literal lists, by the [syntax construction](congruence-feedback.md#3-self-reference-and-exactness). Only the closed applicative congruence is used.

Consider the literal expression C(v v q r,K(v v q r)) including the bodies of all classifiers, with formal variables v,q,r. In it put a fresh i before each syntactic redex operator, recursively, turning (λa.M) N into i (λa.M′) N′. Let Q be the resulting expression abstracted over i,v,q,r in that order. It is normal. Write

    V = λv q.q I v q,       R(r) = V V Q r,       P(t) = R(L(t)).

The six successive head steps are

    V V Q r → (λq.q I V q) Q r → Q I V Q r →⁴ λz.…

Clearing inserted identities gives C(R(r),K(R(r))). In particular

    P(t) = C(P(t),K(P(t))).                                               (4)

The map P is a closed injection. To see that R is injective, factor reductions as in §4. A stop before consumption of r retains the final argument up to reduction. After consumption there is a binder whose body still has the distinguished pair protected by the head letter of J. The literal variable-headed v v q r had no shield and becomes R(r). No other occurrence of the outer z was introduced. At least one z survives since a path losing all of them could be joined to the unshielded C term, where that is impossible. At each surviving one the inner first field is still a reduct of R(r). It is essential here to factor at the initial head path before making this assertion. As in §4 a smallest common reduct forces agreement of the arguments. Injectivity of L now gives that of P.

**The single-operator result.** Suppose Fʳ fixes P(t) at some r > 0. If any F-output fails to be deep, §4 gives the injection. Otherwise we show that P(t) is the only periodic class. Take T to be any positive power fixing P(t). Write X = P(t) in its exposed form (4), and join T X to X.

On the target side we can continue this join to a finite chain of C layers in which the J forests are finished, the second fields are finished K forests, and the innermost first field is a pending V V Q u with u a finished L forest under its binder. In each J the sole z-bearing payload is the pair of z and the pair of fields. A finished classifier here includes its outer abstraction. Indeed a full development at the pending application contracts V V and develops its argument. Finish the remaining five head steps and clear the identities, obtaining the next layer. At all existing forests advance every old node by its expansion and develop every old payload, including the terms in the side forests. At a payload containing the next layer do the same operation there. These steps extend a complete development since all the old positions are protected and V,Q are normal. The ordinary [cofinality argument](finite-without-return.md#cofinal-finite-forests) now applies. The side payloads can change independently. No literal unaltered copy of P(t) is required in them.

Use the input marks of §2 along the whole path from T X, supplying X by its literal code, which is allowed by (4). At each C layer the only possible marks outside the payloads cover its whole abstraction or its whole body. The nested pair spines are rigid. Keep going in the first field. At the terminal V V Q u, neither an applied nor a bare mark can cover any whole application on the spine. Each has an abstraction reduct and is syntactically an application. The remaining V,Q are normal. At finished K and L forests, the position test of §2 again leaves marks only inside payloads.

If a whole layer or body on the first-field path is marked, the restoration at this layer gives the input variable or its expansion, by the same cancellation and genericity as in §2. At the preceding layers restore the closed printed payloads and remove the surrounding binder variables from the fields by §2. This gives (3) on arbitrary closed inputs, which is impossible at I since every T-output is deep. Here I and ηI are both I by β.

Otherwise all marks lie in printed J payloads or inside K,L payloads. The former can be reset on closed inputs by §1. Restoring the latter gives expressions in the input variable alone, after removing the local variables by §2. For two closed fillings x,y, a change in any such payload respects D(x,y). Indeed expand the relevant node once to put this payload into a fresh standard forest at the next index, then use the generator for that closed abstraction applied to the head letter. This is a **closed context** of the abstraction even if the head letter is bound in a surrounding forest. Abstract a hole around the entire term, leaving the application at that letter inside its scope. Thus changing one payload after another gives

    T x = T y    in D(x,y)       for all closed x,y.

Two points fixed by T must agree by the joint property. For any other periodic point of F take T at a common multiple. This proves uniqueness on all periodic points, including fixed points, in the remaining case.

## 6. Exactly the requested common solutions

Given nonempty W choose w in W. In K prescribe the pairs P(t),P(w) for t in W. These instructions can use the actual programs defining P. Their extra contraction links are β-trivial as proved above. The class of P(w) in the kernel of K is exactly P(W) by the list theorem. Use

    A x = C(x,K x),              B x = C(x,K(P(w))).

Both are injective by §1 and pair cancellation. A x = B y forces x = y and x in P(W). Conversely (4) makes each of these x fixed by both, proving the exact assertions on images and solutions. Take W consisting of I and λx y.x for the promised two-point example. They are distinct normal forms. The proof excludes extra common solutions without making any normalization assumption on them.

By §5, at any single operator with two of the encoded points periodic there is a closed injection into its actual fixed classes. The same holds at A and B separately for **every nonempty W**, even a singleton. Indeed both fix P(w) and their outputs at I have first field I, which is not deep. Apply §4. Every partial computable β-invariant classifier total on such fixed inputs is constant on the injection, since composition gives a total computable invariant of all closed classes, constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). This says nothing about separation of the two chosen points themselves. The argument requires no effective classification of the rest of the solutions.

**Remaining question.** Can one exclude a finite count above one when every output of F is deep, without requiring a periodic point of the special form P(t)? The finite comparison into a prescribed guarded list at the end of §5 is the extra information about P. Agreement at closed arguments alone does not give that comparison, and §3 prevents assuming an arbitrary action can be moved through the coding.
