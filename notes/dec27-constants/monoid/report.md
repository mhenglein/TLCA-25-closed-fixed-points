# Which changes of copies occur at the two original answers?

27 December 2026. Private C0 research, S26-2040. Claim https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8120274336. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Pure beta, finite lambda syntax, closed inputs including divergence, free names held fixed in open equations. An ordinary proof with local checks. The main question remains open.

## 1. Statements

Given an expression W(x), reduce it with x free and independently replace each remaining occurrence of x by a or b. Call the resulting closed class a mask value. This refers to actual written copies. The set includes every such choice in every finite reduct. One may start from any prescribed reduct. Indeed join to it at free x and transport the old choices through the join. Copies of an old occurrence receive its old choice. A reduction with the names kept separate still works after filling. Thus any finite set of values is available on ONE common reduct. These observations apply also to any prescribed finite continuation taken before the join.

Suppose p is a closed two-input program associative on all closed inputs, whose body p(x,y) at distinct free variables cannot reduce to an abstraction. Suppose e is a central idempotent. Put r(x)=p(e,x)=p(x,e) on closed classes. This r retracts onto the monoid M=eS where S is the whole semigroup of closed classes. Use juxtaposition in M for its product. No commutativity on M is assumed.

**Two successive rounds.** For ANY different a,b in M, put L₀(x)=p(x,e), R₀(x)=p(e,x) and choose r=R₀. Use
    W=L₀ ∘ R₀ ∘ r ∘ L₀ ∘ R₀.
 Then r applied to the mask values of W at a,b gives infinitely many classes in M. The assertion is even about a restricted subset of masks. At one round use either the actual L₀ or R₀ split of its varying argument into two names filled by the two current values, then apply r. A second round uses two such values or original endpoints. Use representatives of the unit multiplications as they occur. Section 5 explains how the retractions fit inside the displayed program. If a=e, one can instead use the square F(x)=p(x,x) and W=F³. For general a,b that alternative may use e as a third filling.

In particular this is a bound away from every finite set on **postprocessed results at the given endpoints**. Previous antichains in Closed associativity §6 use separately chosen clean probes. Here the two specified input values can themselves be idempotents. Existence of infinitely many powers in a monoid does not locate them at any finite depth of one fixed syntax.

**A protected collection of values.** Suppose M has an absorber z distinct from e and its only idempotents are e and z. Write T for any reflexive symmetric relation compatible with application having e T t T z and not e T z. Such T exist. Write D={v in M | e T v T z}. There is an infinite set in D of actual mask values of F⁷ with just e and z as fillings. F⁶ suffices if p(u,v)=p(r u,r v) throughout, as for the proposed product after retraction. Every nonempty product of these values is in D. No such product has a repeated positive power. Already one split of p(x,e), followed by r, gives a point in D. This uses exactly the two-colour comparison, without postulating an association law for any split.

This last result is conditional. In the proposed example with p multiplying after r, the only beta fixed classes of F are the idempotents. All the displayed values in D then miss the fixed set, even after any number of further squarings. Existence of this example is open. In the opposite direction any positive repeat for any product in D gives an idempotent other than e,z. The protected collection is a constraint on this proposed construction of all counts, not a count for arbitrary F.

### Sources and conventions

Use the following historical notes at dce106aa6728b43870783176c4d4f3ebb250bf59. The relevant arguments are included below, with the invoked waiting and two-colour interfaces identified here.

* notes/closed-associativity.md §§1–3,6 for joins using clean waits and the original antichain question.
* notes/product-paths.md §1 for the two-colour lemma and §4 for an ordered control.
* notes/selector-comparisons.md §§1–4 for placing arrows in order. Change the directed paths there to undirected ones as detailed in §3 below.
* notes/symmetric-pins.md §1 for the one midpoint obstruction.
* notes/finite-joins.md §2 for the passage from general finite idempotents to the two-idempotent corner.

## 2. A single split

At any triple i,j,k of closed pins the two-colour lemma gives actual splits L,R of p with
    L(u,u,c)=p(u,c),    R(a,v,v)=p(a,v).
L splits the first input in a reduct of p(x,y) at free names and R the second, with colour 1 allowed to see the first exterior letter and colour 2 the last. Either part may be empty. More precisely write ℓ=(a,x,b,y,c), d=(A,B,Y,D,C), ℓ₀=(i,i,j,j,k), d₀=(i,j,j,k,k). Concatenate lists when applying E. The same program E satisfies
    E(a,b,y,c, ℓ,d₀) = L(p(a,b),p(x,y),c),
    E(A,B,Y,C, ℓ₀,d) = R(A,p(B,D),p(Y,C)).
The letters in the varying list may be arbitrary. The pins are constants. To recall why this really yields splits, join the two bracketings at three different clean waits. The inner products cannot supply binders. On opposite sides connect their whole copies at a shared middle letter. At a join the whole subtrees are nested along an edge and disjoint on each side. Any vertex of degree at least two strictly contains its neighbours, which have degree one. No component can join a left copy with a shared first letter to a right copy with a shared last letter, by the exterior positions of these letters. Colour components accordingly. Projecting each side on the open outer product gives the two reductions and the colourings. Shared middle letters carry equal colours. Replay the interior reductions separately after the copying. The finite-choice argument at the three waits includes the actual finite reduction and colouring witnesses, besides the E identities. This permits any prescribed triple of pins, even equal ones.

Suppose z is an absorber in M. For arbitrary x, p(x,z)=p(x,p(e,z))=p(r x,z)=z, and similarly on the left. At i=j=k=t define
    P(u,v,w)=E(e,e,e,e, v,w,v,v,v, u,u,u,u,u),
    Q(u,v,w)=E(u,u,z,u, u,u,u,v,u, t,t,w,w,t).
Directly
    P(e,t,t)=e,  P(t,e,x)=L(e,r x,e),
    Q(e,z,t)=L(e,z,e),   Q(t,t,z)=z.
In the last reading the products in R are p(t,z) and p(z,t). Thus m=r L(e,z,e) sits between e and z. The first step needs only e→t, t→e, t→z and the second only e→t, z→t, t→z. At a symmetric T as in §1, m lies in D.

Even without z, for every x in M with e T t T x the SAME split satisfies e T r L(e,x,e) T x. For the second step compare
    E(e,e,x,e, e,e,e,x,e, t,t,t,t,t),
    E(e,e,x,e, t,t,t,t,t, e,e,x,x,e).
The two right products in the latter are x and x. Both directions at both ends are allowed now. The symmetry and compatibility apply pointwise to every closed program by successive applications.

In the two-idempotent case D excludes the endpoints. It is closed under multiplication by compatibility and idempotence of both endpoints. A repetition vᵃ=vᵇ at positive exponents a<b gives an idempotent vⁿ for any multiple n of b−a at least a, impossible in D. These claims hold for every such T.

## 3. Nine independent tests

For any two different closed classes a,b there exist tolerances T₀,…,T₈ (reflexive, symmetric and compatible with application), all with a Tᵢ⁴ b, such that there is NO path from a to b making one step in each Tᵢ in order. More generally take countably many tolerances, ruling out every finite path of this kind using different indices in any order. Staying put counts as a step.

For directed edges D write [D] for the reflexive application-compatible relation they generate. One step applies a single closed program to lists of the sources and targets of finitely many edges. This includes constants, and follows by abstraction and pointwise application. A union step can be split into steps on the separate lists in either order. If D targets and E sources are mutually disjoint sets of distinct permanent clean waits, a [D] step followed by [E] can instead be made as a single [D∪E] step. Disjoint means no index is on both lists, with repetition within a list allowed. Join the two terms in the middle, tracking those zero fillings, and clean the outermost surviving marks. No mark can have another strictly inside since a clean stage has no proper closed zero, and no coincidence is possible between distinct waits. Abstract all the marked positions. At a first-history mark vary from the original D source to the target wait, and at a second-history mark vary from the original E source wait to its target. The two computations replay by restoring the opposite-only waits and dropping reductions internal to replaced marks. See Selector comparisons §2. In particular these moves can be interchanged. Nothing here permits joining at arbitrary closed endpoints in place of clean waits.

There is some c with a,b not adjacent in [a↔c↔b]. For recall, consider different waits p,q searching for a D witnessing a→b on [a↔p↔q↔b]. This means
    D(a,p,p,q,q,b)=a,    D(p,a,q,p,b,q)=b.
On a hit use one ordinary fixed point combinator to set H(r,s,t,u)=D(r,s,H(r,s,t,u),H(s,r,u,t),t,u) and reply p=H(a,p,q,b), q=H(p,a,b,q) using the actual texts. Unfolding gives p=a, q=b and then p=q. So no hit is possible. If there is a one-step witness C for [a↔p↔b], apply it to the tuple (a,p,q,q), with the two original tuples ordered (a,p,p,b),(p,a,b,p). This gives a two-step path in [a↔p↔q↔b] through its output c. A one-step witness using c would give the forbidden direct step. If no C exists use c=p.

Now use a row a↔uᵢ↔vᵢ↔wᵢ↔b with three new waits per index. Tᵢ is generated by this row. Break each move into three moves in this order.

* Sᵢ uses uᵢ→a and wᵢ→b.
* Mᵢ uses uᵢ↔vᵢ↔wᵢ.
* Pᵢ uses a→uᵢ and b→wᵢ.

At permanent waiting we can arrange a finite sequence of distinct rows with all S moves first and P moves last and just one move on the union of the middle generators in between. Indeed adjacent inversions P before S, P before M and M before S are from different rows, with exactly the disjointness just proved. The M moves then fuse by the same reasoning. Their union has clean sources and targets still disjoint from all later rows. Even with both orientations of each edge there is no interchange inside one row.

Search jointly for a finite nonempty list of distinct rows giving such a **reordered** path with finite beta proofs, or for equality of any two different wait indices. On the equality test give distinct numerals. On the path test return uᵢ=a, vᵢ=c, wᵢ=b, using the fixed c above. All S and P moves disappear, and the fused middle step contradicts the choice of c. The original clean wait construction with numerical self-reference (Closed associativity §2) thus always waits. Only the finite final step certificates are used on a hit. They do not rely on any behavior at a wait after a reply. This proves the assertion. This argument uses beta at actual joins and makes no claim in an arbitrary extension.

## 4. A finite list of simultaneous demands fails

Fix two elements x,y in M. At arbitrary i,j,k take a split as in §2. Its two recorded values here are
    l = r L(x,y,e),   q = r R(e,x,y).
They are in M. Write B(x,y;i,j,k) for the nonempty set of such ordered pairs. Use membership witnessed by actual splits and open equations of the two-colour lemma, with finite proofs. This predicate is computably enumerable and invariant under beta, including in the three pins. Constants may occur inside the witnesses. No decision of persistence is required.

Suppose T is any tolerance and x T t T y. Three choices of the pins force one link apiece.

1. At (t,e,e), x T l. Apply E with first four arguments (x,e,e,e), and remaining lists (a,b,e,e,e) and (d,e,e,e,e). At (a,b,d)=(t,t,x) the right reading gives x. At (x,y,t) the left gives L(x,y,e).
2. At (e,t,e), l T q. Start E with (e,x,y,e), then (e,e,u,v,e) and (e,w,h,e,e). From (u,v,w,h)=(x,y,t,t) to (t,t,x,y) the readings give L(x,y,e) and R(e,x,y).
3. At (e,e,t), q T y. Start E with (e,e,e,y), then (e,e,e,e,u) and (e,e,e,v,w). From (u,v,w)=(t,x,y) to (y,t,t) the readings give R(e,x,y) and y.

In each case apply r to both outputs. A pair belonging to all three sets therefore supplies a 3-step path x T l T q T y. It need not use the same split witnesses, just the same two resulting classes.

Use the nine relations of §3 between a,b in M. For each of them choose t giving a Tᵢ² t Tᵢ² b. Each Tᵢ² is itself a tolerance. If the intersection of the resulting 27 sets B at the pair a,b is empty, retain this pair. Otherwise take a common (l,q). Each successive pair in
    a, l, q, b
is related in every Tᵢ². For each pair x,y in this chain use a middle term t for x Tᵢ t Tᵢ y in each row, and form its own 27 demands. If each of the three intersections were nonempty, use a common result on the first pair for rows 0,1,2, on the second for 3,4,5 and on the third for 6,7,8. This would give exactly the nine-step path ruled out in §3. Hence either at the original pair or at one of these three pairs some finite list of demands has no common recorded pair.

At the failing pair x,y the union of B(x,y;i,j,k) over all triples must be infinite. A finite union of possible output labels covering all inputs would give a single universal label by finite choice. To see the quantifiers, prescribe one failing triple for each label. Three waits search for a witness to any label on their own texts and reply with the failing triple for the first hit. There must be a hit by coverage, contradicting invariance. Thus there are infinitely many distinct individual values across the two coordinates.

In fact there is a computable sequence of pairwise distinct **ordered pairs** of outputs with all the mask witnesses. This assertion is not made about effective selection of a fixed coordinate. Let K be the number of failed joint demands. Use a fresh triple of waits per natural number looking jointly for K different indices with the same output pair admitted at all their triples. On a hit give these triples the K incompatible inputs, impossible. Select any witness at each index by search. Equality of selected output pairs is c.e. and every class of indices has size less than K. Choose the largest size occurring infinitely often, hardcoding it and omitting the finitely many indices in larger classes. Enumerate disjoint groups of that size proved equal internally and take one representative from each. This yields the stated sequence without an algorithm to decide the requisite size. For the common-reduct and infinite-set assertions the elementary finite-choice argument suffices.

## 5. Realizing the values

In one round, with inputs x,y in M, we need r L(x,y,e) or r R(e,x,y). For W₁=L₀ ∘ R₀, split the outer L₀, freely filling each argument copy by R₀(x) or R₀(y), which equal the chosen x or y. Alternatively split R₀ inside and let L₀ return r of its answer. An additional r at the end works in either case. All of these masks are actual reductions. For example reduce p at free inputs first, substitute the unchanged unit and the actual unreduced inner expression, and perform those same outer contractions. This leaves separately fillable copies of the inner expression. To use only one round, another W₁ at an input simply returns its old M value.

For two rounds, each outer occurrence of W₁'s input has an entire inner copy of W₁. Produce one of the chosen first-round values in each such copy. The outermost R₀ or L₀ that receives this copy may be split, so it matters when the raw value is retracted. In the case where the **outer L₀** is split, its two inputs already arrive through an intact R₀. In the case where the **inner R₀ of the outer W₁** is split, there is no intervening unit map to guarantee that a raw first-round value has been retracted. The safe version inserts an extra r between rounds exactly for this case. No identity replacing a raw value within a split by its retraction is assumed. The implementation used here is
    r ∘ L₀ ∘ R₀ ∘ r ∘ L₀ ∘ R₀.
There are finitely many copies at any step. Advance every inner copy on its required path before filling the final x sites with a and b. This includes the case where the two first-round values come from the same split comparison, since the two paths can be used independently.

For a=e the same argument works with each W₁ replaced by F. Put e in the other input of p by filling its entire subtree with e. Entering a **split** above such a term still requires the intervening r. Realize r by an additional application of F, filling all copies in its second subtree by e. All inputs to a split are then in M. Thus r after masks of F³ works and F⁴ itself suffices. For arbitrary a,b allow e as a third filling.

For the protected collection, choose m as in §2. Put m₀=L(e,z,e). It is a mask value of F, before applying r. Both m and m² can be realized using the **same height** of 2. Use p(m₀,e) or p(m₀,m₀). For the second formula one needs p(u,v)=p(r u,r v) on all closed inputs, true for the projected product. In a general semigroup instead implement m at height 2 and use p(m,e) or p(m,m) at height 3.

Now use §4 at a=m,b=m², which differ. Implement the two successive rounds with the indicated intermediate and final r. This uses four more F levels, with the unused inputs filled only by e. The resulting infinite set stays in D. Indeed each single split, after applying r and with e held constant, has both diagonal laws at z and e. Plugging in two members of D therefore gives another member by compatibility. Use the same argument again at the second round. The construction uses only e and z for actual fillings. It gives the bound F⁶ for a projected product and F⁷ without projection. All the products are covered as in §2.

An important failed shortcut was to use the equality of closed inputs after projection to remove the projection INSIDE a split. The laws for ordinary p make no such assertion about off-diagonal split operations. The bounds above include the extra level.

## 6. Status and checks

Ordinary proof conditional on the cited established two-colour and waiting interfaces. Bridge.lean checks the opposite three-arrow readings, all three choices of active pin for any two elements of the monoid and the nine-step contradiction with sorting on lists of arbitrary length. Its interfaces assume the two-colour identities, compatibility for the actual comparison programs, the swaps and fusion, and failure of the sorted chain. It does not formalize lambda marker tracking, recursion on syntax, the realization in a reduct, or the whole theorem. Run with the private Lean slot, Lean 4.33.1 with warnings as errors using stdin. In the Nat-indexed interface all rows can be taken from the countable construction of §3. slots.py uses Python 3.12 and no libraries beyond the standard one. Its 5,180 checks use a truncated word monoid with products in order, two extra inputs and disjoint readouts for unequal arguments in the split. It also checks the swaps by length up to nine. This control is not a lambda model.

No inference from many disjoint masks to a new solution is valid without a return argument. For a minimal algebraic control take positive lengths under addition, with identity length 0 and an absorbing infinity. All nonempty sums of positive lengths have distinct powers, with no third idempotent. Product paths §4 also passes both comparison identities for every pin triple, without a realization by actual masks. The unresolved implication is to make a positive repeat in the interval, or realize all required operations in finite pure lambda terms. This stops the mask test. No repository path was taken.
