# The single fixed class and a closed inverse

22 December 2026. Pure finite λβ without η. Ordinary proof for [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152) using the list and clean-wait lemmas below. This resolves the question about the inverse in [the one-class example](certified.md#what-does-not-transfer).

**Result for the given operator.** The one-class construction in [certified, lines 7–22](certified.md) has **no inverse by a closed program on the common-time quotient**, even allowing an input-dependent delay and testing only clean zeros. Even a finite menu fails. This needs no change of the certificate charges and no second fixed point. The proof below also explains why the full families of long predecessor delays and finite pasts of roots survive. Terminal separation is false in general. For every i the initial segment p≤i+1 is separated from U. See [the phase analysis](phases.md) for the residual question and [the verification record](inverse-checks.md) for scope and checks.

## 1. Data and dependencies

Use [the sparse list](onto.md#2-a-single-operator) with precisely the modifications in [certified](certified.md). On actual closed β-classes write

    F[x] = Ω (L[α x]),   α x = λs.s 0̄ x,   W_i = Ω ī,   h_i = 2i+2,
    R(i,p) = F^p[W_i]   (0 ≤ p ≤ h_i),   B_i = R(i,h_i),   A_i = F^(h_i−1)[x_i].

B_i here denotes the terminal B_i* of the question. Use literal iterates for cost comparisons, with the argument spliced into the shell. Let x_i be any of the specified total effective enumerations of all closed texts. The chain links A_i -- B_i are each printed at exactly one address with saving 20h_i+20 per arm. Keep all call links S(t) -- U, U=S(I), and all verified fixedness links z -- U, at saving 20. These are instructions on the α packets. I use the following specific facts.

* The kernel Fv=Fw is connectivity of v,w by these links on β-classes. The filler is separate by its different normal tag. This is equivalence closure only. See [A §2](../finite-without-return.md#2-normal-generators) and [the precise dispatch](onto.md#2-a-single-operator).
* For a join of F[v] and F[w] at k,l parallel rounds there is an alternating walk from v to w. Each dash uses one link, and consecutive dashes have distinct addresses. Between dashes and at both ends are actual joins J. Each single J after decoding and projecting the packets has total price at most k+l minus the booked savings for its raw ends. With no dash there is a direct join at most k+l. There is no summation over a walk. This uses [O §2](../ordered-links.md#2-actual-joins-including-unfinished-reductions) for unfinished reductions, [M §2](../marker-pairs.md#2-the-walk-in-a-comparison) for the front-count recursion, [D §3](../fixed-endpoint.md#3-charging-a-match-between-different-colours) for the spine dispatch and charges. The quoted projection uses no tag of the arbitrary x_i and does not assume that β-equality of payloads identifies their origins.
* These are total syntax prescriptions using [C §1](../contractive-tails.md#1-contracting-all-the-lists-together). At a given address test the finite proof against this literal F, compute the packet texts, compute their post-dispatch costs independently of the padding, and test the finite prefix for the first adequate address. No proof search on an unpromised equality is necessary. For each well-formed proof the unbounded padding sequence supplies an address. The proof itself may refer to this F. No truth test on an infinite computation is used.

The call unfolding gives FU=U. Every fixed z has a finite certificate, hence Fz=FU=U and z=U. All call and certificate dashes are therefore loops at the **actual** class U. Putting x_i=W_i gives F B_i=F^{h_i}W_i=B_i, so B_i=U. Such a choice can occur at many indices in an allowed enumeration. This invalidates unqualified separation. One must retain the individual chain edges out of U.

Every link vertex is in im F. Neither Ω nor W_i is, by stuttering of Ω and the divergent body of the forest binder versus a normal numeral. In particular Fv=FΩ implies v=Ω without restricting v to zeros. For a fresh variable z the packet α z cannot meet a closed raw arm. An open walk from α z must be empty, giving H(z)=z if F[H(z)]=F[z]. This gives (736) and (735). The cofinal finished forms have one old payload, so the width is at most one by persistence of separately necessary positions, and positive by nonconstancy. The head Ω forces divergence. Finally F^{h_i} x_i=F^{h_i+1} W_i gives onto for the shift on x~y iff F^k x=F^k y for a common k. All these assertions hold for this same F.

## 2. Separation off U

**Lemma.** If R(i,p)=R(j,q)≠U, then (i,p)=(j,q).

Otherwise minimize k+l+20(p+q) for a join of a contrary pair. At height zero the outer forms distinguish the W_i and exclude all positive heights. Peel the two literal shells. Every vertex of the projected walk maps under F to the common value, so none is U, and there is no call or certificate dash. The children R(i,p−1), R(j,q−1) are distinct as names and strictly subterminal. If the walk is empty their direct join contradicts minimality. In a nonempty walk the first J cannot meet a B_m, since this would be a cheaper comparison of different names off U. It must meet A_m, exiting at B_m. Each following dash must likewise be entered at its A side. A J between two terminal sides would compare distinct indices, since adjacent addresses differ and each chain index is used once. At the end a terminal meets the other subterminal child, again impossible. In these comparisons each new height h_m costs 20h_m and saves 20h_m+20. The old children cost less than the parents. This proves the lemma.

Consequently, in any fibre over y≠U the graph B_i → A_i has outdegree at most one. A component contains at most one vertex other than the sources B_i, since a simple path between two such sinks would have to contain two edges pointing out of the same vertex. This allows cancellation of F on nonsources whenever the common image is different from U. It also shows that if Fv=R(i,p+1)≠U then v is R(i,p) or some B_j. No W_i has a predecessor.

## 3. Missing first-hit times

For each i let b_i denote the first time W_i reaches U, if it does. Call i collapsed when B_i=U, equivalently b_i≤h_i. A positive integer C will be called a gap if there is **no** j with

    b_j = C   and   h_j < C.                                           (1)

There are arbitrarily large gaps. Among the first M positive times at most ⌊(M−1)/2⌋ are supplied by (1), since every j supplies at most one and h_j=2j+2. The b_j for collapsed indices do not fill gaps in this definition.

Use a starting term x outside im F and a literal path x,F[x],…,F^r[x]=t such that t≠U, Ft=U. Require that every term strictly before t on this path is a nonsource. This includes any path along a chain to a first hit's predecessor with r≤h_i. It also includes a path entirely outside the descriptors. Suppose

    r+1 < C,   C a gap.

**Barrier.** There is no closed y with F^q y=t for q≥C−1.

Proof. Call a path to t low at remaining distance d if its starting spelling there is one of

* F^p[x] with p+d=r, or
* R(j,p) with p≤h_j, F^{p+d}W_j=t and p+d+1<C.

In the second case the arrival at U at p+d+1 is the first one because t≠U is immediately before it. In both cases p+d<C−1. A high path there is F^q[y] with q+d≥C−1 and F^{q+d}y=t. Minimize k+l+p for a join of any low and high spelling at equal remaining distance d. A purported long history gives one at d=0. Necessarily q>p, and p=0 is impossible since the low base is outside im F.

Peel both shells. Every vertex v of the comparison walk satisfies F^{d+1}v=t, so v≠U. Only chain dashes can occur. At a dash j the terminal side forces

    b_j = h_j + d + 2.                                                 (2)

Indeed W_j arrives at t one step before that time. In particular b_j>h_j and the gap excludes equality to C. If b_j<C then the terminal B_j is low at remaining distance d+1. If b_j>C then the other end A_j is high there since (h_j−1)+(d+1)=b_j−2≥C−1.

The old low child is a nonsource by hypothesis or by §2. An empty walk lowers p. Otherwise the first dash is entered at its A side. If that side is high there is a cheaper low/high J, and otherwise its B side is low. From a low terminal one cannot meet the next terminal by §2 and the distinct adjacent addresses. Thus the same rule continues until a high A or the high final child is reached. The resulting single J is cheaper. An old low child lowers p by one, and any raw low terminal saves 20h_j+20 against the new p=h_j. This is a contradiction.

This is the finite-join argument of [onto §5](onto.md#5-no-arbitrarily-long-past-at-any-fixed-stage) with a different endpoint and strict cutoff. It does not require the terminal indices to be distinct at U. In particular it works for t=B_j≠U when h_j+1<C and FB_j=U. Requiring nonsources only **strictly before** t is important here.

## 4. Paying for the exits from U

Work in the component F^{-1}(U) of the kernel graph. Delete U and its incident edges, retaining all other vertices, including isolated ones. The remaining graph is functional in the orientation B_j → A_j by §2. For every collapsed i put

    t_i = R(i,b_i−1).

These are distinct non-U nonsources by §2. Each lies in a different component of the deleted graph. To reach U from t_i take a finite simple path to U. Beginning at a nonsource forces every edge on this path to be traversed backwards. At intermediate vertices there is at most one outgoing edge, the one just used. In particular a last edge B_k → U would make B_k the starting nonsource or give the preceding vertex a second outgoing edge. The last edge therefore has form B_k=U → A_k, a collapsed index k, with A_k in the component of t_i. This conclusion also holds for any other non-U nonsource in F^{-1}(U).

Fix a gap C. If b_i<C, **every** such exit k for t_i has h_k<C. Start at t_i and apply the barrier with x=W_i and r=b_i−1. When a backwards step from v=A_j reaches B_j, the literal height h_j−1 of A_j forces h_j<C. If this is not the final step, B_j≠U and FB_j=U. Thus b_j=h_j+1≤C, and equality is forbidden by the gap. The barrier applies again, now to t=B_j and x=W_j with r=h_j. Induction over the finite path proves the exit bound.

There are finitely many collapsed k with h_k<C. Each such k has b_k<C. The corresponding t_k require that many **distinct** collapsed exits of height <C, because each exit's A side lies in only one component. They exhaust the supply. Thus

1. no other collapsed i has b_i<C with h_i≥C,
2. each of these components has exactly one exit from a collapsed index with h<C,
3. every collapsed k with h_k<C has A_k in one of these components.

Since gaps are unbounded, these statements globalize. Every collapsed exit is used, each t_i has exactly one, and no other non-U nonsource can belong to F^{-1}(U). For uniqueness one can take a gap larger than the heights of both candidate exits. In particular

    Fv=U and v≠U  implies  v is a B_j≠U or a t_i.                      (3)

The exclusion applies even to a hypothetical nonsource with no finite path from a root. It would need an exit too. The argument does not assume each such v has finite past. The assignment i ↦ σ(i) taking a collapsed i to its unique exit is a permutation of the collapsed indices. Every gap cuts out an invariant finite initial part, so every permutation orbit is finite. If b_i<h_i then every integer m with b_i<m≤h_i must be a time b_j=m with h_j<m. This last necessary condition by itself does not exclude early hits.

## 5. The inverse obstruction

Let D be the complement of U and all R(i,p) in the full closed β-quotient. Equations (3) and §2 give F(D)⊆D. The restriction of F to D is injective by cancellation on nonsources. Every clean zero x is in D and outside im F. Indeed every reduct of a literal F shell or W_i retains a proper closed Ω, whereas every reduct of a clean zero can be continued to a stage without any proper closed zero. Join first, then take this continuation. U=FU is covered by the shell case.

More generally call any x in D outside im F a root. Two root paths meet only at equal times from the same root, by cancellation until the shorter path is exhausted. For any root x, r≥0 and n>0,

    F^r x = F^(r+n) w  implies  w=R(i,p)≠U for exactly one (i,p).        (4)

Indeed w in D would give x=F^n w, and w=U is impossible. Uniqueness is §2. There is no zero hypothesis on w. No one pair (i,p) can serve two different roots at excess one, even at different times. Advance the equalities to the larger common time.

Here is why (4) rules out even a β-invariant **effective choice of the predecessor β-class** on clean inputs. In particular it rules out every closed G, whose written answer Gx is computable and whose β-class is invariant under conversion of x. Suppose an algorithm on texts always returns some w as in (4) with n=1 at clean inputs. It need not supply r. Enumerate the finite β-proofs for its answer against the effective list of all R(i,p). For every clean input this halts with a unique numerical pair. Fix one clean class a. If there are only finitely many output pairs on its spellings, hardwire that finite set. For a β-invariant choice this set is a singleton, regardless of how many texts spell the input. Membership of the computed pair in this set decides the class a on the clean promise, since different clean classes cannot share a pair.

No such decision is possible. Use two different clean classes a and b. A clean wait computes the decision on its own actual text. On acceptance reply with a representative of b, on rejection with one of a. A permanent wait is clean, contradicting totality on the promise. Either reply gives a clean term of the opposite class, again impossible. This uses [the explicit clean wait](../binder-return.md#a-waiting-program-with-a-specified-failure-path), including its numerical self-reference. For concrete examples take Ω and T=(λx y.x x y)(λx y.x x y) I. They are distinct clean zeros as checked in [U §271.1](../universal-dec20.md#2711-two-lists-with-different-roles). Cleanness is β-invariant by joining any competing reduct with a clean representative and continuing on the common path. Hence any effective predecessor selection must have infinitely many different outputs modulo β on the spellings of **each single clean class**.

Even a finite menu of programs cannot cover the clean inputs. Its individual success predicates are β-saturated and c.e. If none works everywhere, fix one failure for each. A single clean wait searches all success predicates on its text, replying with the corresponding failure upon a first success. Success contradicts saturation, and a permanent wait contradicts coverage. The argument follows [menu](menu.md). It uses neither the two-anchor test nor a second fixed point.

## 6. Other consequences and checks on the scope

The chain rule still supplies witnesses with zero-valued W_i after a wait. The obstruction is to selecting a predecessor by a closed program on the whole quotient, even with no uniform bound on that wait. It does not exclude an effective search on syntax returning different representatives of the same common-time class.

For roots the no-missing-level proof and the counting in [onto §5](onto.md#5-no-arbitrarily-long-past-at-any-fixed-stage) now apply verbatim with D in place of D0. The comparison endpoint t=F^r x is in D. No projected vertex can be U, so no certificate or call occurs. Any W_i reaching t at time a_i has a_i>h_i and a unique time, since t is nonperiodic. In (4) every intervening arrival time r+1,…,r+n therefore needs a distinct i with h_i≤r+n−1. This gives 2n≤r+n−1. The entire past has at most r(r+1) classes for r≥1 and one for r=0, by counting the initial root path and the disjoint chains with a_i≤2r−1. Thus even a time bound for a witness cannot stay bounded on all spellings of any single clean class. A bounded time would put all actual witnesses in one finite past. These are root conclusions, not statements about arbitrary points of D.

The decisive new step relative to the draft is §4. Simply discarding all the terminal B_i that equal U would destroy edges of the fibre graph. Using only one such exit would lose control of its multiplicity. Counting exits below arbitrarily large gaps restores cancellation outside the exceptional set without making either assumption.

## Sources

The frozen base b93cc680c04d4a13bb734b0ee6239fb62a97c00c supplied the question and repository rules. The draft at 3ca315c4400643480fe0b0d32973021a22f13c7c supplies [certified](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3ca315c4400643480fe0b0d32973021a22f13c7c/notes/astra-dec21/certified.md) and [onto](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3ca315c4400643480fe0b0d32973021a22f13c7c/notes/astra-dec21/onto.md). The underlying ordinary list and clean-wait sources linked above were compared with the files at 9080c1098a6fda54fb3b8ee77c96bab4b57fadb0. The proof of (4) and the no-closed-inverse conclusion concern the exact certified installation, for any allowed enumeration. No answer to the finite non-singleton question follows.
