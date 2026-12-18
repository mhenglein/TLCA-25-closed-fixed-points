# Products indexed by closed terms and open substitutions

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7853354321) · [Products](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7853442350) · [Substitution](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7853547241) · [Review and tests](../reviews/separated-products.md)

Use finite untyped λ-terms and pure β, including on divergent inputs. Unless explicitly free, terms are closed. A class is a β-class. Application associates to the left. Write K x = λv.x with v fresh.

* **On a monoid retract** with 0 ≠ 1, a single closed operation makes membership in an arbitrary stream of closed classes exactly a divisibility test. For another test, even different programs with the very same outputs at every numeral give incomparable products. In the two-idempotent case the entire submonoid constructed below has only the identity as an idempotent. Taking longer products or permuting an enumeration does not force a third one.
* **For any proposed finite fixed set above one**, inside the open solutions that all give the same answer at every closed filling, a single family reflects open substitution by arbitrary programs. This uses neither multiplication nor a return to the set of fixed classes. Every finite number of distinct indices even permits independent assignments of solutions, in the precise sense of §5. Section 6 tests why using all such assignments can still miss the closed count.

These are ordinary proofs. [TLCA 25](../research/problem.md) remains **open**.

## 1. A test with more than two calls

We use the [waiting operators and reply of Binder return §1](binder-return.md#1-separating-two-classes). Here is the exact extension needed. Fix two different anchors a,b. Choose an orientation as there. A wait t can watch for any pair of closed programs U,V and a closed D with

    U(K a) = a,    V(K b) = b,
    D(y,t) = U(y),    D(t,z) = V(z)                                    (1)

where y and z are fresh **free** variables. Reverse the two sides and transpose D if the orientation requires it. The tests include β proofs. There is a reply preventing a hit. Indeed put L(x) = U(K x), R(x) = V(K x), so the open arms give D(K x,t) = L(x) and D(t,K w) = R(w). In the chosen orientation obtain P,Q fixing a with

    a ≠ point(λx.P(R(Q x))),     point(M) = (λv.M(v v))(λv.M(v v)).

The finite choice and positive search giving P,Q are [as before](binder-return.md#a-choice-for-each-pair). Return K(Q d) with

    d = point(λx.P(D(K a,K(Q x)))).

Then d = P(U(K a)) = a, giving t = K a. In the body of point replace the first K a by t. This gives d = point(λx.P(R(Q x))), impossible. In §5 the values of the calls will themselves be unary programs.

In a permanent wait, t is a zero, meaning it has no abstraction reduct. It has cofinal stages with no proper closed zero. Suppose U(t) = V(t), where on either side the indicated parameter occurs only as an operator in calls to specified arguments. It suffices that after expanding U,V the displayed occurrences have this form. Other literal occurrences of t need no marks. If no marked operators from opposite sides can coincide at a join, we get the two open arms in (1).

Indeed track the indicated operators to a common reduct. No step can use one to supply a binder. Copies can be erased, and reductions under binders can specialize operands. Each surviving mark still has its immediate operand. Within either history the marked operators are disjoint. Advance the outermost marked operators of the overlay to clean stages, carrying the opposite marks along. A strictly inner survivor would be a proper closed zero in such a stage. Thus after excluding coincidence, replace the disjoint operators of the first history by y and of the second by z. Abstract both to get D. With z restored to t and advanced as needed, replaying the first path skips just the steps inside its marks. This proves the first open equality. The second is symmetric. This argument allows empty groups, copies under binders, and a marked operator inside the **operand** of an opposite call. For closed operands coincidence requires equality of their classes.

Use the [same implementation](binder-return.md#a-waiting-program-with-a-specified-failure-path) for all the waits. The numerical recursion theorem supplies the literal syntax of the programs to their instructions. A successful instruction may return a finite expression containing those same texts. A proof search is on written terms with the usual effective checking of reductions. There is no quotation of a supplied λ-argument.

## 2. One product for every stream

Let ρ be a closed retraction onto M. Suppose closed multiplication makes M a monoid with distinct zero and identity, written 0 and 1. Only laws on closed members of M are required. Say x divides y if y = l · x · r for some l,r in M. Use retracted multipliers when searching for proofs. Neither cancellation nor commutativity is assumed.

There are closed g and P with values in M on the indicated inputs, with n ranging over Church numerals and f over all closed terms,

    P(f,n) = g(f n) · P(f,n+1).                                        (2)

Call g(v) a letter and P(h,m) a tail. Use any finite word w in letters and tails, including the empty product 1. Then

1. g(u) divides w **iff** some displayed g(v) has u = v, or some displayed P(h,m) has u = h k at a numeral k ≥ m.
2. If P(f,n) divides w, then f = h as a **term** for some displayed P(h,m).

Use disjoint tags A(u), B(f) with projections, for example Church sums. Write tⱼ for the j-th waiting program. The ordinary instruction on tag A(u) returns tⱼ₊₁(A(u)), and on B(f) returns

    ρ(tⱼ₊₁(A(f j))) · ρ(tⱼ₊₁(B(f))).

That is, the instruction returns the whole case function. Its manufacture does not run any successor instruction. Put

    g(u) = ρ(t₀(A(u))),        P(f,n) = ρ(tₙ(B(f))).

The texts tₙ are uniform on numerals. Ordinary returns everywhere imply (2).

Schedule every proposed finite certificate of one of the two divisibilities at an index j at least all the starting offsets. Use padding to provide enough positions. Check the proposed equality at the actual texts. On an invalid certificate return ordinarily. At a valid certificate expand the words formally to j, replacing each tail P(h,m) by

    g(h m) · … · g(h (j−1)) · P(h,j)

and forwarding every letter to index j. On the left distinguish just the call with tag A(u) for test 1, or the last call with tag B(f) for test 2. Regard every other factor on the left as fixed text, including the multipliers. On the right distinguish **all** calls for the displayed letters and remaining tails. Write U(y), V(z) for the two expanded expressions with these operators replaced. U(K 0) = 0 and V(K 1) = 1, even for an empty word on the right.

Race a proof that the distinguished left tag equals one of the displayed right tags against a certificate (1) for these expressions at tⱼ. A match returns ordinarily. A certificate uses the impossible reply. Fix a tie rule.

If any index fails to return ordinarily, the least such index is a permanent wait at a valid proof. Earlier ordinary returns give U(tⱼ) = V(tⱼ), using only finitely many forwardings, (2) up to this index and the retraction. There is no matching tag. The lift in §1 supplies the certificate, a contradiction. Therefore all instructions return ordinarily. Each valid proof obtains an actual match, already in its own finite expansion. In test 2 a tail tag cannot match a letter tag. The converse in test 1 is immediate by finite unfolding and associativity. This proves both tests, including for f,h containing the constructed programs.

Every word is nonzero. Otherwise P(f,0) divides it for a stream f outside the finite list of tail programs, contrary to test 2. Every nonempty word is a nonunit since it has a displayed factor which cannot divide 1. In particular if the only idempotents of M are 0 and 1, the submonoid of these words has just one idempotent. Choosing f to decode all closed texts gives a single nonzero nonunit divisible by **every** g(u). Even there no new idempotent follows.

For distinct f,h, test 2 rules out P(f,n) dividing P(h,m) at **any** offsets. For example choose f = λx.I and h testing for zero on Church numerals with I in both branches, so h x = x (K I) I. These give I at every numeral, while their normal forms differ. Thus agreement even at all those arguments and satisfaction of (2) do not justify identifying the two products.

## 3. Repetitions

In a commutative M with just the two idempotents the programs can further ensure

    P(f,n) divides P(h,m)    iff    f = h and n ≥ m.                      (3)

Take a nonunit c with every power nonzero, for instance a letter of one **previous** construction in §2. Then c^(d+1) never divides c^d. Indeed if c^d = c^(d+1)b for d positive, iteration gives c^d = c^(2d)b^d. Thus c^d b^d is a nonzero idempotent and c a unit. For d = 0 this is immediate.

Add slots for arbitrary divisibilities between words. In proving that every return is ordinary take the least exception across all types of slot together. After expansion to j count just the letters on both sides. If the left count exceeds the right count at a valid proof, return the function giving c on every A tag and 1 on every B tag. A first such exception would contradict the power calculation. Add separate slots with these two replies exchanged to compare the tail counts. Thus the number of tails cannot decrease along divisibility. At equal tail counts the quantity

    number of letters − sum of starting offsets

cannot decrease either, since expansion adds the same multiple of j on both sides. In particular (3) follows from §2, these counts and (2). In the tail count one may even count just the accepted occurrences for any closed Boolean test with certified Boolean values on the displayed streams. Use the test to choose c or 1 on B tags, and 1 on A tags. This last argument does not require a Boolean test distinguishing arbitrary different streams.

### Exact word test with cancellation

Suppose M is commutative and multiplication by a nonzero element is injective. No restriction on idempotents is needed here. Then one word divides another **iff** at some common finite expansion index j, both multisets of letters and of remaining tails on the left are included with multiplicities on the right. Equality of labels means β. Tail labels at j are the stream terms, not their outputs. This is a mathematical test, with positive certificates.

For necessity first expand to the largest offset, or zero if none. Cancel all common tails. This is legal by nonvanishing. No tail can remain on the left by test 2 of §2. Every remaining required letter on the left divides the remaining right side. By test 1 it occurs explicitly or appears after a further finite expansion. Cancel that occurrence and repeat for the finite list of left letters. Any previously cancelled tails can be expanded identically to the new index. This gives the simultaneous inclusions. Sufficiency follows by multiplication, without cancellation. In particular the finite products of letters alone realize the free commutative monoid on **all closed β-classes**, with divisibility reflected even against arbitrary multipliers in M.

A small algebraic control explains the extra hypothesis. Use the empty word as identity, adjoin an absorbing zero, and identify nonempty finite words when they have the same length and the same set of letters. This is a commutative monoid with just two idempotents by addition of lengths. A letter divides a nonzero word exactly when present, using the original spelling for the forward construction and support for necessity. Yet aab = abb for distinct letters a,b while ab ≠ bb. This tests the inference from support and total count alone. No claim is made that this monoid is a λ-retract.

The [example on computable names](finite-joins.md#5-exactly-two-idempotents-on-computable-names) is cancellative away from zero. The multiplication [realized on its named image](finite-joins.md#6-the-product-on-an-actual-closed-image) has no retraction there. Section 2 does not assert that this particular image admits these closed programs. Conversely the argument here cannot cancel an element merely from the two-idempotent assumption.

## 4. Testing an open substitution by a closed program

Here we drop all monoid assumptions. Let W be any closed operator fixing distinct A,B. For a single closed zero T put

    G(u) = W(T u),           J(h) = λx.G(h x).

There is a choice of T such that for **every** h,k

    some closed L fixes K A and takes J(h) to J(k)
           iff     k y = h(d y) at free y for some closed d.             (4)

There is also a common-value test. The ranges of h and k on closed arguments intersect iff there are closed L,R with

    L(K A) = A,        R(K B) = B,         L(J(h)) = R(J(k)).            (5)

For the forward construction from a substitution in (4) use L(v) = λx.v(d x). From a common value h u = k v in (5) use evaluation at u and v. No η rule is used.

Choose T by the single wait excluding **all** certificates (1) for anchors A,B. On a hit the reply of §1 is impossible, so T waits permanently. If the left condition of (4) holds, compare

    L(λx.W(T(h x))) y   =   W(T(k y))

with y free. Track the indicated operators T. If they coincide at any extended join, their operands coincide. The right operand is a reduct of k y. The left operand is convertible to h e, where e is the result of the substitutions into x on the path, possibly using y and other local variables. To see this, retain the surrounding binder names fresh and follow the operand even through a copied application. Reduction within it respects conversion, and substitution outside it replaces its free local names simultaneously. The operand still has this form after either step. Specialize the surrounding local variables other than y to I in the resulting equation. Thus k y = h(e′) with only y free, giving d = λy.e′.

Otherwise the lift of §1 gives open arms, now also with y free. Specialize just y to I. In (1) the two observers are

    U(t) = L(λx.W(t(h x))) I,       V(t) = W(t(k I)).

They give A at K A and B at K B respectively. This is impossible by choice of T. Specializing y **before** the comparison could have proved only a closed-instance statement.

In (5) use the same lift for both sides under their binders. A shared operator gives h e = k e′. Close every local variable to obtain a common value. Without a shared operator the two sides with a parameter t replacing the marked T already give U,V for (1). This proves (4) and (5).

A useful special case of (4) with k constant is

    some closed L takes K A to A and J(h) to G(u)
           iff     u = h v for some closed v.                           (6)

Indeed postcompose such an L by K to get the constant right side in (4). Conversely evaluate at v. In particular G is injective by taking h constant. Taking W to be the identity already gives a test of program ranges. The next step places these tests **inside** a family of solutions.

## 5. Placement inside the solutions

Suppose F has a finite exhaustive list of distinct closed fixed classes a₁,…,aₙ with n ≥ 2. Write S for the [A140 generic solution](open-fixed-equations.md#2-one-free-tag-for-several-operators) using one fixed key for F. Then

* F(S z) = S z openly. Every equation at S z with z fresh holds at every solution of F, including open solutions. In particular S z needs z, meaning that it has no representative omitting z.
* At all **closed** t the values S t have one common class p by the range theorem. Thus p is fixed by F and S.
* If t needs z then S t needs z. More precisely every reduct of S t contains a **proper** subterm that is a reduct of t. Use the [packet reading](substitution-kernels.md#3-what-a-finite-exhaustive-list-would-imply). Each tag stays inside a packet or as the argument of a discard. The packet halves can expose another packet, but never call the tag. Thus a path lifts at the marked copies, skipping their internal work. If all disappeared this would give a reduct of S at a free tag omitting that tag. Every surviving one is proper and no surrounding substitution changes it, taking bound names fresh.

Use

    W(v) = λs.S(v(S s)),     A = K p,
    D = λd c x.c(d d c (c x)),     q(t) = D D S t,     B = λs.q(s).

Then q(t) = S(q(S t)), so W fixes A and B. To see these are distinct, suppose there is a z-free reduct of q(t) for some t needing z. Minimize the size of that reduct over all such t. Before supply of the last argument a reduct of t would remain there. Thus by head factorization the path can pass through S(q(S t)). Equivalently perform the three head supplies first, replaying the internal work after substitution, including on every copy. The endpoint contains a proper subterm that is a reduct of q(S t) by tag survival. But S t needs z. This contradicts minimality. Confluence now excludes q(z) = p.

Apply §4 with this W. We obtain

    G(u) = λs.S(T u (S s)),             J(h) = λx.G(h x).                 (7)

Every G(u) is fixed by f ↦ λs.F(f s) and every J(h) by f ↦ λx s.F(f x s). Yet every G(u) s and J(h) x s with closed arguments equals p. The reflection of open substitution (4) holds on these terms.

There is more than injectivity here. Given finitely many distinct closed indices uᵢ, every equation at

    G(u₁) s, …, G(uₘ) s

with s fresh holds when replacing them by **arbitrary independent solutions of F**, even open ones. Apply the [realization criterion (3) of Substitution kernels](substitution-kernels.md#2-arbitrary-labels) to labels T uᵢ (S s). They are distinct and need s by cancellation at the zero T. No label can be recovered as a closed program of this tuple. A purported recovery is an equation at the generic S s. Substitute first one and then another distinct closed F-solution for S s by A140. Every component on the tuple side gives p, while the recovered label changes by cancellation. This proves the assertion. It extends the independent tags of [§4 there](substitution-kernels.md#4-independent-choices-inside-one-open-term) by simultaneous reflection (4) for the entire family.

## 6. The graph test and its limit

Use Church pairs and put h(x) = ⟨x,F x⟩, k(x) = ⟨x,x⟩. By (6) the closed x with

    some L has L(K A) = A and L(J(h)) = G(k x)                             (8)

are **exactly** the closed fixed points of F. Indeed h v = k x iff v = x = F x by projection. Also J(k ∘ e) is reachable from J(h) by a closed program fixing K A exactly when F(e y) = e y at free y. In particular this works at e = S. However **even all the listed inputs together** cannot reach this target in the following sense. There is no closed n-ary C with

    C(K A,…,K A) = K A,
    C(K(G(k a₁)),…,K(G(k aₙ))) = J(k ∘ S).                               (9)

For otherwise apply the second equation to fresh y and use the marked comparison of §4. Each marked left operand k aᵢ is closed. A match with k(S y) would force S y = aᵢ openly, impossible. With no match the same two open arms result, since setting all left operators to K A gives A after application. This contradicts (1). Nonetheless at **each closed y** a projection suffices, using the index of p.

### Even extensions preserving the full count

The choice in §4 can ensure a stronger limitation simultaneously. Fix in advance **any** computably enumerable list of finitary Boolean conditions on equations of closed terms, all true in β. Include the theory laws, separation of the listed fixed classes, and, for every closed x, the condition

    F x = x   implies   x = a₁ or … or x = aₙ.                           (10)

For each closed V there is a theory satisfying the entire list in which T = V. It may depend on V. Indeed add to the single wait of §4 a search for any finite propositional contradiction from the list and T = V, enumerating all V. On a first such hit return V itself. This makes β a model of the finite premises, a contradiction. The impossible reply at a first hit of (1) works unchanged. Thus there is no hit and propositional compactness supplies the theory. One can include the ordinary λ-theory laws on open equations by closing over their free variables. Conditions (10) apply to the closed term algebra of each theory. The finite list is used here as an actual exhaustion hypothesis.

As a result, for any finite number of distinct **numeral** indices i and any prescribed closed vᵢ, we can make G(i) = W(vᵢ) simultaneously in such an extension. Take V to perform the finite table lookup. In particular the answers can be chosen independently from A and B. Include A ≠ B in the initial list to keep these answers distinct. With V = K A even the equations G(u) = A for **all** u and J(h) = K A for **all** h hold at once. This last extension is proper by injectivity in β. It has exactly the original n closed fixed classes by (10). These are different theories. Nothing stipulates the continued validity of (4) for the very T being constructed. For instance injectivity of T cannot be added retroactively. Compare the [extension test with cancellation and indecomposability](boolean-extensions.md#1-result).

Thus there are independent realizations of the individual open solutions, and there is considerable freedom even when preserving all closed fixed classes by case splits in extensions. Neither gives a new closed β-solution. In particular (9) rules out replacing open substitution by a finite tuple of the listed constant instances in (8).

## 7. Next question

Freeze the inference from reindexing or from independent assignments alone. Tests 1 and 2, (3), the cancellation control, (9) and the simultaneous extensions locate different failures. One remaining way to exploit (7) is to seek a **single closed** H taking G(u) to a solution of F for every u and separating two outputs. In the protected family even this fails. If H(G(u)) and H(G(v)) are different listed values, the extension with T = K A would identify the two. The same argument applies to any finite expression becoming constant under that assignment. Can one instead force a pair of observations at a family whose two proposed values survive **every** assignment of this kind, or realize the collapse as part of an operator whose closed fixed points are exhausted?
