# Finite payloads at a zero and the return problem

14 December 2026 · [A123](../research/approaches/A123.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7702409259) · [Review](../reviews/A123.md)

## 1. Results

Can an image of a closed λ-term pass all finite tests of [A101](one-context.md#1-a-local-test-equivalent-to-both-laws) and still have no retraction? The proposed auxiliary image in §6 passes all of them, even using maps into that image at every input. We have no exclusion of a retraction for that example. Studying the attempted exclusion gives three results.

1. A version of the [list classifier](../research/claims/C021.md) has a **finite payload formula**. Once a program gives a label at a zero, finitely many open terms, fixed before a change of input, account for the label at every other input where the result is a label. The count includes offsets and multiplicities.
2. For a family of actual exact C016 classifiers the test already fails at **two specified arguments**. This uses the offsets. A finite list of possible sources alone would give a weaker obstruction.
3. A computable operation on closed β-classes can agree on each finite set with some closed program, yet have no single closed program. It can even be the pointwise eventual β-value of a computable sequence of programs.

These are ordinary proofs. We work in finite closed λβ, allowing open terms in proofs. A zero is a term with no abstraction reduct. A fresh letter a in the construction is always free until the outermost abstraction. The classifier implements arbitrary lists with computable term enumerators. Its recursive generators differ from those in C021.

## 2. Normal generators

Choose any computable sequence of pairs of closed terms (Pₖ,Qₖ). Here Pₖ names a list end, independently of the map P of C016. Use Church numerals k̄ and write s(t) = λu v.u (t u v). Choose expressions E(t),D(t) normal on a free variable t with

    E(k̄) =β Pₖ,              D(k̄) =β Qₖ.

Indeed use ordinary representation of computable functions on numerals and a [term interpreter](../formal/FrontierResearch/Interpret.lean). In the two programs applied to t, replace every application M N recursively by t I I M′ N′ with I the identity. Bound variables avoid t. With t free all new applications have variable head, and k̄ I I = I. The programs' outputs need not have normal forms.

Use the following literal normal abstractions. Every occurrence of s(t), E(t) and D(t) in them is the expanded expression.

    f₀ = λf g t y z.f f g t (a E(t)) ((f f g s(t) y (g f g s(t))) z)
    g₀ = λf g t.(f f g s(t) (a D(t)) (g f g s(t))) (g f g t)
    F = f₀ f₀ g₀,          G = g₀ f₀ g₀,          Gₖ = G k̄
    Hₖ(M,U) = F k̄ (a M) U,        Bₖ(M) = Hₖ(M,Gₖ),        J(M) = λa.B₀(M).

All payloads M are closed. J is implemented by abstracting over M. A forest at level k has root Hₖ(M,U) with a tail U at k. A tail is Gₖ or an application V U′ of a forest V at k+1 to a tail U′ at k. With indices normalized the two complete head expansions are

    Hₖ(M,U) →* Hₖ(E(k̄), Bₖ₊₁(M) U),
    Gₖ      →* Bₖ₊₁(D(k̄)) Gₖ.                                           (1)

The first uses five head contractions, the second three. For these formulas the old tail and the old payload need no reductions. The new indices can be normalized to the indicated numerals.

**Realizing links.** At level k the term Bₖ(D(k̄)) can expand at its root, and Bₖ(E(k̄)) at its tail, to reach the same term Hₖ(E(k̄),Bₖ₊₁(D(k̄)) Gₖ). Equality at level k+1 transports to level k by expanding once at both roots. Thus J(Pₖ) = J(Qₖ) for every k, allowing any β-convertible output representatives.

### Cofinal finite forests

From any forest advance each old H and G by (1), also making a full parallel development in every old payload. Normalize the new indices. This whole step extends a full parallel development of the original forest. Indeed the only old redexes outside payloads are f₀ f₀ and g₀ f₀ at the nodes. All generators and indices are normal, and the head of a forest is an application. Develop these redexes with the payloads first. Finish the other four or two head steps at each old node, for instance finishing children first. Substitution inserts each child in its designated place. The result is another finite forest. We need no development of newly printed payloads. The same statements hold under the outer binder.

Every finite reduct of the starting forest can be continued to such a forest. For clarity, let star denote contracting all pre-existing redexes inside out. If A ⇒ B in one parallel round, then B ⇒ star(A). This follows by structural induction on the round, using parallel substitution when the outer redex was contracted and contracting it in the second round when it was retained. Applying the same fact again gives star(A) ⇒ star(B). Hence star preserves finite forward reduction. Any result after m rounds reduces to star iterated m times on the starting term, by induction using these facts. The result of m forest advances is reachable from that iterate by monotonicity and the extension property. This proves cofinality for arbitrary finite β-reduction, including reductions under binders.

### Reading a finished forest

For a weight function w on closed payloads with values in an abelian group, assume β-invariance and w(Pₖ) = w(Qₖ) for all k. Take the scores

    score(Hₖ(M,U)) = w(M) + score(U),       score(Gₖ) = 0,
    score(V U′) = score(V) + score(U′) − w(Pₖ)     in a tail at k.             (2)

Both expansions preserve them. We also need preservation along any reduction between finished forests at the same level.

Use [weak-head factorization](../research/claims/C019.md) as in [A027](../research/approaches/A027.md#2-a-record-of-the-positions). In a source description allow index terms convertible to the designated numerals, independently at each node. Expanding one complete block without normalizing the new indices still gives such a description. Its payloads have the prescribed weights by β-invariance.

* A forest has no abstraction reduct. The deterministic head steps repeat the five-step block forever, with a binder supplied with five, four, three, two or one arguments. The restricted suffix preserves that spine length. A **finished** target H has five arguments, so the initial head segment stops exactly at a block boundary. No pending body comparison is needed. The suffix reduces the payload and tail separately. The variable head a protects the payload.
* An application V U′ in a tail can only reduce separately in its two children since V never reaches an abstraction. It cannot reach a finished Gₖ, whose immediate operator g₀ f₀ g₀ can reach an abstraction.
* For a source G at that level, if the target is a tail application with forest operator, the first three head steps can be taken first. Earlier stops have immediate operator still able to reach an abstraction, a property preserved on the restricted suffix by confluence. After the three steps the children reduce independently. In a comparison of G with a finished G the scores are both zero.

Induction on the finished target now proves preservation, using the two smaller children for a tail application and the smaller tail for an H. If two forests under the same outer binder are convertible, take a join and use cofinality from one side to continue it to a finished forest. Strip the binder and apply preservation to both sides.

For w the indicator of any class of the least equivalence containing β and the listed links, (2) on B₀ gives exactly the indicator of its payload. Equality of two labels forces equality of those classes. Together with realization this proves the claimed kernel. This argument also applies when the listed closed programs contain occurrences of the classifier itself, once the literal enumerator has been constructed.

## 3. Reading changes of the input

Let B be a term in finitely many variables, and z a tuple of closed zeros. Suppose B(z) = J(M). There are fixed open payloads p₁,…,pᵣ and a fixed finite list of levels k₁,…,kₗ such that, for **all** closed fillings u with B(u) = J(Y),

    ∑ᵢ w(pᵢ(u)) = w(Y) + ∑ⱼ w(P at level kⱼ)                               (3)

for every weight as in §2. In particular some pᵢ(u) is in the label class of Y. This last conclusion uses the indicator of that class.

To prove the formula take a common reduct at z and continue it to a finished forest on the J side. Follow the given zero occurrences on the B side, marking whole reducts of them. A mark can be copied, erased or reduced internally, but cannot act as a binder. Thus all exterior contractions replay with free variables for the marks, leaving out internal steps. Each final mark is still a closed zero.

In the finished forest every closed zero subterm is inside a payload. Outside those payloads the generator applications and their enclosing nodes have a free occurrence of a. The generators and numeral arguments themselves are normal, so any closed subterm inside one of them is a closed normal form and thus an abstraction. The binder at the root is itself an abstraction. This accounts for every position. Replacing the surviving marks by variables therefore gives the same forest with finitely many open payloads. Its other nodes are unchanged. After any new filling the forest still has this shape. Compare it with B₀(Y) under the common binder by (2), counting each tail application once. This proves (3) even when marks disappear, or when a payload contains several different marks.

## 4. A failed pair at exact classifiers

Assume the raw kernel of J is precisely [the C016 relation on Church pairs](one-context.md#1-a-local-test-equivalent-to-both-laws) and equality elsewhere. This is realized by listing all diagonal identifications and the special transpositions, with repetitions and no other links. At n = 1 let p = ⟨I,δ⟩ with δ = λx.x x, Ω = δ δ. For arbitrary n ≥ 1 the argument uses the same first transposition. Take C x = J(x), c(u,v) = J(⟨u,v⟩). Use Z, T and P in the sense of C016 again.

**Claim.** No map passes the two A101 tests at Ω and p. In fact one only needs h Ω in the data and the two equalities fixing P Ω and P p.

If there were such h, its value at Ω gives the [open split](../formal/FrontierResearch/Slots.lean#L310) and closed U,V with h x = T(U x,V x) at all inputs. Thus U Ω is a J-label. By slot recovery, on the two slots P Ω and P p the first reader must return the respective labels of

    ⟨π₁ Ω,π₂ Ω⟩          and          ⟨I,δ⟩.

The latter is in the first transposition block. The former cannot be there, since its entries are zeros with no abstraction reduct.

Apply (3) to U at Ω, with w the indicator of that transposition block. Every summand on the left has the same value on **any two slots**. Indeed the only terms of value one are convertible to the two specified closed normal pairs. If a program of a slot reaches one such normal form then it reaches that same normal form on every slot. The right side of (3) changes by one between the two inputs, a contradiction.

For the normal-form assertion start with the slot marked. Work in waves as in §2. First take a full parallel development, treating each marked slot internally by its own full development. Complete its head unfolding on each surviving copy. Each slot has just the first head redex W W outside its entries before development. Completing the two further steps gives λz.z T(b′,a′) with developed entries. Mark the new inner slot. On the surrounding syntax the full development is identical for all fillings, since a marked slot starts with an application and the development selects only old redexes. The new mark can therefore be put in corresponding positions on both sides. Each wave extends a full parallel development. If one starting term has a normal form then some wave reaches it by cofinality, as a normal term cannot reduce further. No mark survives there, so the other filling gives the identical result.

The proof applies to any list kernel with a block consisting exactly of a specified finite set of normal classes and the required data inputs inside and outside that block. In fact invariance of its indicator under slot substitution suffices. It does not assert that the stages of every list implementation admit the cofinal forest argument, or that all exact C have this representation.

## 5. A computable local operation with no closed realizer

Number closed terms effectively by 1,2,…, and let μ(X) be the least number of a β-name of X. Write A(X,k) = ⟨X,k̄⟩ for k ≥ 1. Use a fresh classifier of §2 with just the following links, for each written X of number m and every k ≥ m.

    A(X,m) — A(X,k)

The kernel keeps the first entry and, at each fixed β-class of X, identifies all numbers from μ(X) onwards, with smaller numbers isolated. This follows from projection and the links at a least name. A term joined to a label of a high pair must itself be convertible to such a pair, by the exact kernel.

Let f(X) be the class J(A(X,μ(X))). A computable algorithm gives names for f on names of X by using the number actually supplied. The closed programs x ↦ J(A(x,k)) are a computable sequence whose values eventually equal f(X) at every closed X, hence on every finite set.

Suppose a closed B implemented f everywhere. Apply §3 to B at Ω. For every closed zero Z at least one pᵢ(Z) must be convertible to A(Z,k) with k ≥ μ(Z). But if π₂(pᵢ(Z)) reaches the normal numeral k̄ then so does π₂(pᵢ(Ω)). Lift the normalization with Z marked. As in §3 it can never supply a binder and no residual of a closed zero can be in a normal form. Thus each i supplies at most one possible number. The finitely many numbers cannot bound μ(Z) on all zeros. There are infinitely many different zeros, for example Ω k̄, by rigidity and confluence. This proves nonrealizability. In fact the argument works for any B agreeing on infinitely many different zero classes, by using one agreement as the starting zero.

In fact the **entire set of high labels hit by one B on zeros is finite**, even without requiring the first entry to be its argument. Start with any one such hit. Each payload permits at most one normal numeral k on zero fillings. Any high label reached this way has first entry Y with μ(Y) ≤ k. Only finitely many classes have such a name. If B supplies high values on all zeros, finite avoidance applied to equality with these finitely many labels forces B to be constant on all closed terms. If B is nonconstant it misses the high image on a tail of the common [A083 sequence](zero-return.md#3-one-sequence-chosen-before-the-maps), by applying its unary test to each of those equalities.

The labels are computable on codes. Compare [A006](../research/approaches/A006.md), where computability without a realizer does not by itself guarantee agreement with a closed program on every prescribed finite set.

## 6. The auxiliary image and an unresolved kernel

Return to the first question in §1. Use π₁,π₂ for the two projections. In a new instance of §2 let

    d[y] = ⟨π₁ y, Ω (J(y))⟩,        Uₙ(X) = ⟨π₁ X,⟨n̄,X⟩⟩.

Use exactly the links Uₙ(d[y]) — y for every syntax code of y at most n. This is a recursive list, but no decision on equations of the finished classifier is involved. The syntax of J as an abstraction can be computed from the indices of its two enumerating algorithms, using the numeral interpreter and the normal protection of §2. By the ordinary program recursion theorem the algorithms can print the indicated finite templates with this very abstraction inserted. They enumerate all eligible pairs (n,y) in a computable order, use an application of the computed abstraction for J(y), and print the literal y for its partner. Hence both algorithms are total. Equivalently use the [self-reference convention](general-return.md#choosing-the-two-hidden-arguments) with one program returning both ends. Realization and reflection apply to this completed list.

Every link preserves the first projection. Therefore

    J(y) = J(z)    iff    d[y] = d[z].

The forward direction uses that projection invariant. The reverse direction uses cancellation at the rigid Ω. The image of d is infinite by its first projection. The closed maps X ↦ d[Uₙ(X)] land in the image everywhere, and fix d[y] for every y of code at most n. This proves finite coverage of the two local conditions with d in place of P.

### Reduction to one template

A retraction exists exactly when there is one closed binary program V satisfying

    J(V (π₁ x) (Ω (J(x)))) = J(x)       for every closed x.                   (4)

In one direction apply d to V of the two projections of an input. In the other direction let R be a retraction. Take two different rigid zeros z₁,z₂ of form Ω τᵢ for distinct normal τᵢ. Apply π₂ ∘ R to ⟨z₁,z₂⟩. It reduces to Ω Y with Y a reduct of some J(y), by confluence and rigidity. The head Ω cannot be a mark or contain a mark, by its two normal halves. The whole result also cannot be a mark since Y cannot be normal. Indeed every reduct of the body of J(y) has a head redex by the five possible stops of §2 and weak-head factorization. This excludes the normal τᵢ. Thus lifting the reduction with the two zero inputs marked gives an open argument B such that

    π₂ (R ⟨u,v⟩) = Ω B(u,v)           for every closed u,v.

Use §3 on B at z₁,z₂. At u = π₁ x and v = Ω (J(x)) the second projection of R is Ω (J(x)). Cancel the head. Thus one of finitely many fixed open payloads gives (4) at x. For each payload this is a c.e. β-invariant condition on x. By [finite avoidance](one-context.md#1-a-local-test-equivalent-to-both-laws), if they were all proper their union would miss a zero. One must hold everywhere, giving V.

### Why the proposed exclusion fails

Try xᵢ = ⟨Ω τᵢ,ī⟩ with all τᵢ different. Both arguments of V in (4) are zeros. The second projection of its output can normalize to ī for at most one i by the lifting argument of §5. If the output itself is the **Uₙ end** of a link up to β, n is likewise obtained by a normal projection. It is the same number on all such successes. The first projection then restricts the possible Ω τᵢ to the finitely many first projections of the eligible y. These facts do not exclude the output being the **y end** of a link. That end has no such bound on n.

Even the statement of the kernel as a least equivalence with the displayed, self-dependent links cannot alone rule out (4). To see this replace J(y) by J′(y) = λa.Ω I (π₁ y), defining d′ accordingly. Its kernel is exactly agreement of first projections. All its links preserve that agreement. Conversely given any two inputs with the same first projection, their d′ values agree. Using one sufficiently large n connects both through the same Uₙ end. Thus J′ satisfies the kernel statement for the links formed with **itself**, and V u v = ⟨u,I⟩ succeeds. This is a control for the inference from the kernel statement. It does not use the literal generators of §2.

The finite tests therefore hold for the auxiliary d, but neither exclusion nor construction of a retraction for this literal d is established. Can one prove or refute (4) using the written list before any identifications? The [original problem](../research/problem.md) is open.
