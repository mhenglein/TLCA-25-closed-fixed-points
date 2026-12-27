# Which changes of copies occur at the two original answers?

27 December 2026. Private C0 research, S26-2040. Claim https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8120274336. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Pure beta, finite lambda syntax, closed inputs including divergence, free names held fixed in open equations. An ordinary proof with local checks. The main question remains open.

## 1. Statements

Given an expression W(x), reduce it with x free and independently replace each remaining occurrence of x by a or b. Call the resulting closed class a mask value. This refers to actual written copies. The set includes every such choice in every finite reduct. One may start from any prescribed reduct. Indeed join to it at free x and transport the old choices through the join. Copies of an old occurrence receive its old choice. A reduction with the names kept separate still works after filling. Thus any finite set of values is available on ONE common reduct. These observations apply also to a finite prefix of a reduction which has not yet been chosen, by subsequently taking the join.

Suppose p is a closed two-input program associative on all closed inputs, whose body p(x,y) at distinct free variables cannot reduce to an abstraction. Suppose e is a central idempotent. Put r(x)=p(e,x)=p(x,e) on closed classes. This r retracts onto the monoid M=eS where S is the whole semigroup of closed classes. Use juxtaposition in M for its product. No commutativity on M is assumed.

**Two successive rounds.** For ANY different a,b in M, use
    W(x) = p(p(e,p(p(e,x),e)),e)
with the following unambiguous reading. Put L₀(x)=p(x,e), R₀(x)=p(e,x). Use W=L₀ ∘ R₀ ∘ L₀ ∘ R₀. Then r applied to the mask values of W at a,b gives infinitely many classes in M. The assertion is even about a restricted subset of masks. At one round use either the actual L₀ or R₀ split of its varying argument into two names filled by the two current values, then apply r. A second round uses two such values or original endpoints. Use representatives of the unit multiplications as they occur. Section 5 explains how the retractions fit inside the displayed program. If a=e, one can instead use the square F(x)=p(x,x) and W=F². For general a,b that alternative may use e as a third filling.

In particular this is a bound away from every finite set on **postprocessed results at the given endpoints**. Previous antichains in Closed associativity §6 use separately chosen clean probes. Here the two specified input values can themselves be idempotents. Existence of infinitely many powers in a monoid does not locate them at any finite depth of one fixed syntax.

**A protected collection of values.** Suppose M has an absorber z distinct from e and its only idempotents are e and z. Write T for any reflexive symmetric relation compatible with application having e T t T z and not e T z. Such T exist. Write D={v in M | e T v T z}. There is an infinite set in D of actual mask values of F⁵ with just e and z as fillings. Every nonempty product of these values is in D. No such product has a repeated positive power. Already one split of p(x,e), followed by r, gives a point in D. This uses exactly the two-colour comparison, without postulating an association law for any split.

This last result is conditional. In the proposed example with p multiplying after r, the only beta fixed classes of F are the idempotents. All the displayed values in D then miss the fixed set, even after any number of further squarings. No assertion that this example exists. In the opposite direction any positive repeat for any product in D gives an idempotent other than e,z. The protected collection is a constraint on this proposed construction of all counts, not a count for arbitrary F.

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
