# A closed test for open equations and a limit on products

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859324302) · [One test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859380123) · [Binary case](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859395763) · [Arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859474136) · [Controls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7859491592) · [Checks](../reviews/linear-images.md)

Work in finite untyped λ-calculus up to pure β, including divergence and reduction under binders. A zero is a term with no abstraction reduct. Programs and tested arguments are closed unless we specify free variables.

**One closed test.** Given two different values a,b, there is a closed zero T which tests equations between programs with the following table. The all-a input returns a, and changing any one argument to b returns b. If each variable has just one individually persistent site in every reduct, then equality at inputs T uᵢ and T vⱼ forces an **open** equation after matching the variables in a bijection preserving the labels. This works simultaneously over all arities, repetitions and programs. With unbounded copying the set of labels is still recovered.

**Consequence.** Consider the [reversible image arising from a mixed return](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#3-what-a-mixed-return-forces) when the retraction uses its input with bounded multiplicity. Take two fixed points a,b. Start with the retracted T u and use any finite products with unit a and powers of the action. At a given arity bound, either these constructions miss the entire fixed set or one program injects **all** closed classes into it. There is an exact criterion in terms of order and cyclic identities. At order two, binary products suffice exactly when some product commutes with the action **after exchanging its two inputs**.

For every d ≥ 2 we give two actual operators of order d on their images. In one, arity d is necessary and sufficient for this construction. In the other, even arbitrary programs returning a on the all-a tuple cannot yield a different fixed class on the tested arguments. It has an equivariant binary product. **Both** operators have infinitely many closed solutions. Thus the test can fail already at order two with a genuine binary product preserving all solutions.

These are ordinary proofs. The [replay](../experiments/linear-images/replay.py) includes Lean checks of the binary recursion and one algebraic identity. The [unrestricted count](../research/problem.md) remains **open**.

## 1. One operator for every list

Write K x y = x. By [Selector blocks §1](selector-blocks.md#1-four-waiting-programs), there is a closed t at which no C satisfies

    C(b,t,a) = b,                  C(t,a,t) = a.                         (1)

Use a [clean wait](binder-return.md#a-waiting-program-with-a-specified-failure-path) T searching for a closed G and two finite proofs

    G(K b,T,K a) = b,              G(T,K a,T) = a.                       (2)

On success return K t. Numerical self-reference lets the search mention its own literal text. A hit would give (1) by setting C(x,y,z) = G(K x,K y,K z). Thus T is a zero with cofinal reducts having no proper closed zero subterm. The search does not need to recognize a negative instance of (1).

Let P,Q have positive arities n,m respectively and the table above. Take any equality

    P(T u₁,…,T uₙ) = Q(T v₁,…,T vₘ).                                    (3)

At a common reduct mark the supplied **operators T** from both histories. The operators are closed zeros. Reducing inside them produces only reducts of T. Exterior contractions can move, copy or erase them, retaining their immediate operand up to reduction. Each entire displayed call is also a closed zero and can be marked as a whole. Marks are disjoint within a history. Extra literal occurrences in the programs need no marks.

Advance the outermost operator marks of the union to clean stages, still tracking both histories. Strict nesting of surviving operator marks would put a proper closed zero in a clean stage. At a shared operator the parent application and hence the operand coincide, giving uᵢ = vⱼ. An operator of one side may still be inside the **operand** of a mark of the other side. Each shared call, by contrast, is disjoint from every other marked call.

**Every slot shares.** Suppose some slot i of P has no shared operator. In the joint endpoint replace marks as follows, abstracting the three arguments of G.

| Operator | Replacement |
| --- | --- |
| P only, slot i | first argument |
| P only, any other slot | third argument |
| Q only | second argument |
| shared | K a |

At (K b,T,K a), restore the Q-only operators by reducing T to their displayed stages. Replaying the P history now gives the single b test. At (T,K a,T), restore the P-only operators and replay the Q history at all a. In these replays skip steps inside replaced operators and use substitution on exterior steps. A newly supplied K need not fire until the end. This gives (2), impossible. Exchange P,Q for the other direction. Thus the sets of label classes in (3) are equal even without any bound. In particular

    u ↦ P(T u,…,T u)

is a closed injection, regardless of the table on tuples with more than one b. It suffices even for each individual b test to return a value taken to b by its own postprocessor fixing a. Apply that postprocessor after G.

## 2. Recovering multiplicities and the open equation

An occurrence of a free variable is persistent if, on changing just it to a fresh name, no reduction erases the name. Width in a given input means the supremum of the number of such sites over reducts at distinct free variables. Renaming or identifying free names leaves every step available. With separate names one can erase all dispensable sites simultaneously by confluence. Each persistent site therefore has an individually persistent descendant after any reduction. Different sites have disjoint descendants. In particular width is β-invariant by joining to another spelling.

In the clean join of §1 give each operator mark of the **union** its own fresh variable, one per position. Erase the dispensable variables simultaneously. Specialize back to the marked zeros at their stages. This continuation keeps both histories. No new matches are made, since positions marked by one side only remain so in every copy. The no-missing-slot argument of §1 applies again.

A persistent operator position before this continuation represents a persistent **whole call** in each history marking it. Here is the detail for P. Project the P history by replacing each whole call by its input variable and skipping steps internal to calls. The resulting endpoint is a reduct of open P. Give its input sites separate names. Suppose one of these, corresponding to a persistent operator, could be erased. In this erasure path replace also every exterior Q-only marked operator by a separate name, skipping internal steps. Those operators are closed zeros, and none contains a P mark. The path still erases the chosen site. Restore the P sites by substituting their whole calls from the joint operator-variable term, including any Q-only names buried in their operands. This erases the chosen operator name, a contradiction.

Suppose now each input of each program has width at most one. Each slot has a surviving shared operator, hence a persistent original position. There cannot be a second one for that slot by projection. Thus the persistent positions form a bijection π between the slots, and every remaining copy after the continuation still carries its original pairing. In the common endpoint after that continuation replace every surviving whole call by the free variable of its P slot. Projecting each history gives an open common reduct. In full, (3) is equivalent to

    n = m and there is a permutation π with uᵢ = v_{π(i)} for all i,
    P(x₁,…,xₙ) = Q(y₁,…,yₙ) openly, where y_{π(i)} = xᵢ.                (4)

The reverse implication is substitution. The hypotheses do not impose injectivity on P or Q, nor do they rule out unused copies made along a reduction.

**Powers.** For zero unary templates U,V on a variable, positive widths multiply under U(V z). Every reduction projects to the outer term with residual copies of the inner term reduced separately. In a given spelling an inner site is persistent exactly when both the outer occurrence and the inner site are persistent. For necessity replay either erasure. For sufficiency replace the chosen inner site by a fresh variable. Its copy is still a zero by specialization, so some copy of the chosen argument always remains and retains the variable. One obtains the product lower bound by reaching any two finite sets of persistent sites in succession, and the upper bound by projection. Similarly substituting a closed zero for another variable leaves the width of a free input unchanged. See [the separate proofs of projection and width](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#1-inputs-that-cannot-supply-a-binder).

Suppose F fixes a,b and F z is a zero of width one. Then, simultaneously for i,j ≥ 0 and all closed u,v,

    Fⁱ(T u) = Fʲ(T v)    iff    u = v and Fⁱ z = Fʲ z openly.            (5)

This includes power zero. An identity on all closed inputs between these powers gives an open identity here. [In general the distinction matters](periodic-open.md#2-two-presentations-with-exactly-the-same-closed-action).

## 3. Exact criterion on a reversible image

Let E be a closed retraction, E(E z) = E z **openly**, with E z a zero of finite width. Write D for its image, allowing free variables. A law on D means an open law on inputs E zᵢ with separate fresh names. Let closed H and J act as mutual inverses on D, with both preserving D. Use negative powers of H there via J. Assume a,b are different closed members of D fixed by H. The order d is the least positive exponent with Hᵈ = identity on D, or infinity if there is none.

The width of E z is positive since it distinguishes a,b. Hence it is one by §2 and idempotence. If E z has weak head form, its head must be z. Its number of operands doubles on composition so must be zero, giving E z = z. Then H and J are open identities too. Indeed H(J z) reaching z forces a neutral head on H x and J z by weak head reduction, and their operand counts add to zero. This case has d = 1. Otherwise E applied to **any** term is a zero, since the infinite weak head computation never consults its argument. All members of D are zeros by confluence. For every integer i the width of Hⁱ(E z) is one by §2, composing with the opposite power after E. By §2 at E(T u) the order is exact on closed classes too.

Call a c-ary program a product if it maps Dᶜ into D and returns its one input when all other inputs equal a. Thus a is its unit. Fix r ≥ 2. Use finite expressions with

* one or more leaves E(T u) for arbitrary closed u, labels allowed to repeat,
* H and J acting on subexpressions,
* any products of arities 2 through r, with separate choices at different nodes.

There are no other leaves. A product may contain arbitrary constants in its program. For a finite d use a graph on its positive divisors. For h dividing d and 2 ≤ c ≤ r, include the following move when some product m of arity c satisfies the given identity on D.

    h → gcd(hc,d)       Hʰ m(x₁,…,x_c) = m(Hʰ x_c,Hʰ x₁,…,Hʰ x_{c−1}).   (6)

**Theorem.** There exists a fixed value of H in these expressions iff d is finite and there is a path from 1 to d. The minimum number of leaves in that case is the least product of the move labels c along such a path, using 1 for the empty product. One expression with a common label u at every leaf **injects all closed classes into the fixed set**. This is a finite graph criterion given its data. We do not assume a decision procedure for the data.

For r = 2 this says d = 2ˢ, with (6) at each h = 2ʲ for 0 ≤ j < s. In particular a binary operation commuting with H in the original order suffices at d = 2 if it is commutative. No associativity is assumed.

**From a path to solutions.** Work backwards. Start with z = E(T u) returning at d. At a move h → gcd(hc,d), a return at the target implies H^(hc) z = z. The term

    m(z,Hʰ z,…,H^((c−1)h) z)

returns at h by (6), and uses c copies. At the end we have a solution. Give all the raw inputs at the leaves different names before identifying them as T u. The table of §1 holds since E, H and the unit laws preserve a and a single b. Thus the diagonal choice is injective. For the implication to infinitely many solutions it even suffices to have Hᵈ E = E on closed inputs, closed maps into D, the displayed exchange identities on closed D, and just the table of §1 for each product. The stronger open hypotheses define membership in our specified family.

### From a solution to a path

The identity case being immediate, use the case in which all D inputs are zeros. Move powers to the leaves by replacing m with its conjugate

    (xᵢ) ↦ Hʲ m((H^(−j) xᵢ)ᵢ)

when moving Hʲ through m. This remains a product. Write the expression as P on raw inputs zᵢ, with leaf i valued H^eᵢ(E zᵢ). Setting all other leaves to a returns that value. Since a is a zero, §2 shows every slot has width one, also after applying H. A fixed value gives by (4)

    H P(z) = P(π z),                  (π z)_{π(i)} = zᵢ.                 (7)

This holds openly and π preserves the closed labels. On the single-coordinate axes we obtain H^(1+eᵢ) = H^e_{π(i)} on D. Thus d divides every cycle length of π and is finite.

Remove the exponents by using independent D inputs at the leaves. Call this product expression Q. Equation (7), with inverse powers substituted and using the single-coordinate equations, becomes

    H Q(x) = Q(π(H x))                              on D.                (8)

Here H acts on each coordinate. This iterates to all positive powers. In particular Q has a representation on the permuted leaf sets of each πⁱ by conjugating all products.

A cluster is the set of leaves below a node, including the root and individual leaves. Clusters in **all** these representations together are nested or disjoint. To see it, use distinct free variables under E at the leaves. Each subexpression is a zero and needs every variable in its cluster by the single-coordinate tests. At a join of two spellings mark the two subexpressions being compared, one on each side. Each copy retains precisely its own free names and cannot supply a binder. Every occurrence of a common name in the joint endpoint is covered on both sides. Choose one. The two enclosing subtrees are nested, forcing their variable sets to be nested. This works also if the input syntax of a product is copied. In the unreduced application spelling each child is supplied as one whole argument.

Take the union of the cluster families, ordered by inclusion. This gives a tree on which π acts, with degree at most r. Indeed at a node in the union take a spelling in which it is an original cluster. Each of its original children lies inside one of its new maximal proper subclusters and together they cover the node. Adding subclusters can only group those children there. The union step is useful for nonbinary products. For instance two maximal proper subsets of a four-leaf root in different trees could be disjoint pairs, with the opposite pair split into singletons in each tree.

**Moving one representative.** In any cluster in this union, one active input with the rest set to a can be moved to any other leaf of that cluster without changing Q. Use its spelling as a subtree of products, leaving the entire outside tuple arbitrary. This holds on D even with the variables free.

Follow one leaf from the root. If the parent has orbit length k, πᵏ cycles its chosen child among c children for some c ≥ 1. The child has orbit length kc. For c > 1 select one leaf in each of those children, in cycle order. Put a at all other leaves of Q. This gives a c-ary product satisfying the law (6) at exponent k. Indeed apply (8) k times and move each representative back to the chosen position in its new child.

Write h = gcd(k,d). Choose a positive u with ku ≡ h modulo d and u coprime to c. Take the inverse of k/h modulo d/h, using no constraint when d/h = 1. For each prime factor of c not dividing d/h impose u ≡ 1 modulo that prime as well. The Chinese remainder theorem applies. Iterating u times now gives the law at h with a c-cycle of positions. Relabel them in this order to obtain (6). The next divisor is gcd(kc,d) = gcd(hc,d). Ignore steps with c = 1. At the leaf the divisor is d, and the product of the c's is that leaf's orbit length, at most the number of leaves. This proves both necessity and minimality.

### When a product is available

If the entire fixed set of H is finite above one and contained in D, there is at least one choice of a and a binary product as above. Use the collision giving [open axes](paired-inputs.md#1-keeping-the-input-free) at that a. If the axes return Hᵖ x, restrict to D, apply E to the output and follow by p inverse steps. This supplies the unit without an exchange law. In the [mixed calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#3-what-a-mixed-return-forces) the extra return hypothesis supplies a product commuting with a positive power. The open unit and ordinary commutation laws alone do not give (6).

## 4. Two families of closed terms

Here are controls for every integer d ≥ 2. We give the algebra first, then prove exactness on arbitrary reduction paths. The first modifies [Mixed arguments §8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#8-the-one-copy-alternative-can-have-infinite-order) by putting additional iterates on one child. The second rotates the children. Use n children at a node. In either family use the following literal macros, with Iₙ separate from the identity combinator.

    Iₙ = λa c.c a … a                    (n arguments to c)
    B  = λu b.b (u u Iₙ) (u u Jₙ)
    A  = B B Iₙ
    C(x₀,…,x_{n−1}) = B B Jₙ x₀ … x_{n−1}.

The redex B B releases λb.b A (B B Jₙ). In four weak head steps A becomes C(A,…,A). Each Jₙ below is normal, as are Iₙ and B. In each operator H abstract one input of its displayed expression. All its binders are used. Thus the [nonerasing theorem](../formal/FrontierResearch/Relevant.lean#L271) gives infinitely many closed fixed classes in each family. Independently the rotations below give an injection directly from the exchange rule.

### Preserving the order of leaves

Here n = 2. In J₂ write U(z) for the literal expression c (c a z) a, iterating by insertion. Put

    J₂ = λa c x y.U(c (U(x)) (U^(d+1)(y)))
    V x = C(x,A),      L x = C(A,x),      H = V L

where juxtaposition of unary maps denotes composition. One turn gives

    C(x,y) →* H C(H x,H^(d+1) y).                                      (9)

A is fixed by V,L,H. Consequently V = H V H, L = H L H^(d+1), H = H V H L. Multiplying the last equation on the right by H^(d+1) gives H^(d+2) = H V L = H². Also H = H² V H² L by substituting for V. Its outputs therefore lie in the image of H², and H^(d+1) = H. This gives the open retraction E = Hᵈ onto D, the image of H. On D the inverse of H is H^(d−1).

The maps V,L,C have outputs in D and V,L reverse H there, for example V H = H⁻¹ V. Write W = L H⁻¹, so V W acts as identity on D and W² commutes with H. The program

    m(x,y) = V C(W² x,H⁻¹ y)

is a product on D with unit A. The axes give V² W² x and V L H⁻¹ y. Equation (9) gives H⁻¹ C(x,y) = C(H x,H y) on D. Move H past V using H V = V H⁻¹ to get

    H m(x,y) = m(H x,H y).

In particular it takes every pair of H-fixed inputs to an H-fixed value. Nevertheless **no finite arity bound works in §3** for this example, as shown in §5.

### Rotating the children

Here n = d. Use indices 0 through d−1, taken modulo d. Put

    J_d = λa c x₀…x_{d−1}.c (c x_{d−1} x₀ … x_{d−2}) a … a
    Vᵢ x = C(A,…,x,…,A) at position i,        H = V₀.

The outer c takes d arguments, including d−1 final copies of a. Let ρ move each input i to i+1. A turn gives

    C(x) →* H C(ρ x).                                                  (10)

Thus A is fixed and Vᵢ = H V_{i+1}, so H = H^(d+1). Take E = Hᵈ as before. On D we have Vᵢ = H^(1−i), and (10) gives H C(x) = C(ρ⁻¹ x). Hence

    m(x₀,…,x_{d−1}) = C((H^(i−1) xᵢ)_{i<d})

is a product with unit A and satisfies (6) at h = 1, c = d after reversing the indexing direction. Use exponents modulo d on D. In particular using xᵢ = H^(1−i) z gives the fixed value C(z,…,z). Section 5 shows that arity d is minimal, including for composite d.

## 5. Reading arbitrary programs at A

A display is a finite tree of A and full C nodes, optionally with leaves of the form T u where T is **any** closed zero, or leaves that are free variables. The T's need not be the same. Allow arbitrary reducts of these opaque leaves, which retain a zero operator in the application case.

**Cofinality.** Every reduct of a display can be advanced to a display. From each display take a full development of the opaque leaves and complete one turn at each original A or C node, inside first. This extends a full parallel development, since the only original redex outside the child fields and opaque leaves at such a node is B B. The new display can therefore be iterated cofinally by the [parallel triangle property](replication-rate.md#4-comparison-costs). Indeed a parallel reduct reduces to the complete development and we may continue to the new display. For multiple rounds use monotonicity of complete development under reduction.

Every turn uses each variable field just once, and all binders of the node code remain used under reduction. Thus E z and H z have width one. In detail, the display sequence from either expression contains just one z and the terms are nonerasing. If an intermediate reduct had two occurrences, name them separately and continue to a display. Both names must survive by [preservation of nonerasure](../formal/FrontierResearch/Relevant.lean). No such display exists. For these claims about H z and E z the only opaque leaf needed is the variable z.

**Comparing displays.** The infinite weak head computations of A,C consist of complete turns, beginning at A with its four steps. Each stop is an application whose immediate operator can reduce to an abstraction, since the last argument is consumed within that turn. By [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) these properties of the immediate operator persist in arbitrary reducts, by confluence. More precisely after taking a weak head prefix one may reduce only inside the head binder and the spine arguments. Accordingly A,C are zeros, distinct from every opaque leaf, even after arbitrary reductions of the leaf.

For a path from C to a display with root C, the weak head prefix ends at a whole turn. Before completion the arities, counting all spine arguments, are

    n+2, n+1, n+2, n+1, n, n−1, …, 1.

At the second n+2 the normal head Jₙ differs from B. The other n+2 stop is a whole-node boundary. At a target with root A the arity must be two. The two-argument stop of a C turn cannot have its operator reduce to B. After its two binders the body has an infinite weak head computation by the next full C, whereas the body of B has head b. At the first four stops of an A turn the arities are 2,1,2,1 and the second head at arity two is the normal Iₙ, different from B. Thus A can reach a display A or continue through its full turn, and C comparisons proceed through whole turns and reductions of corresponding children. No opaque leaf can reach a displayed A or C either.

Consequently any display reached from a display preserves every quantity defined on displays which is unchanged by whole turns and by reduction inside opaque leaves. To check this, factor at the root as above, then descend to the child paths by induction on the **target** display. For a β-equality first extend a join to a display using cofinality on one side. Both paths now have display endpoints. In particular the number of opaque leaves is invariant.

**Exact order.** In (9) read each opaque leaf along the path to the root, starting at 0 and applying 1−t at a left child and −t at a right child modulo d. Record the resulting list in left-to-right order. H adds one to each entry. The turn (9) preserves the list, since the new values are

    1 + 1 − (t+1) = 1−t,           1 − (t+d+1) ≡ −t modulo d.

In (10) give edge i weight 1−i modulo d and add along a path. A turn adds edge 0 before a rotated edge, preserving the weight. In both families use a single opaque leaf in E(T u) or E z. H adds one, so the order on D is exactly d even on closed inputs alone.

**All programs at the anchor.** If R(A,…,A) = A then R at fresh variables reduces to a display of C, A and these variables. Indeed extend a join to an A display. Follow the supplied copies of A, which are closed zeros. Each surviving copy is a closed zero subterm of this display. The only such positions are **whole subtrees**. A closed subterm of a normal code is a normal abstraction, B B reaches a binder, and every proper partial application of the node constructor reaches a binder. Replacing the disjoint surviving subtrees by the variables and projecting the path proves the assertion. This uses the literal grammar, and does not assert that every retraction has such a presentation.

In (9), on arbitrary opaque inputs T u, the display for R cannot give a fixed term with even one such leaf. A nonempty ordered list of weights is changed by adding one to every entry. With no leaves the display equals A by induction. This proves the stronger exclusion for arbitrary R. For a tree in §3 each leaf occurs in the display since it can be changed alone from a to b. This excludes fixed trees at every finite arity.

In (10), consider a display with a positive number of opaque leaves. A single leaf is excluded by its weight. Otherwise descend through nodes with only one child carrying leaves until the first branching. Let S be the set of occupied child indices there, and w the path weight down to this node, excluding its outgoing edges. Record

    { i−w modulo d | i in S }.

Every whole turn preserves this set. Above the branching it preserves the weight to it, at the branching it adds one to both the weight and the child indices, and below it does not change occupancy. Prepending H subtracts one from the whole set. A fixed term must therefore have **all d children occupied** there.

For any operation in §3 precompose each slot with E before using the display argument. Its all-A value is A. Changing just one slot to an opaque T u gives E(T u) by the unit law, with exactly one opaque leaf. Thus its display has one occurrence of each letter, even for a law required only at closed inputs of D. Powers of H on D admit displays using one letter too. In composing displays, any node of a product of arity less than d has fewer than d occupied children, since its entire local display contained fewer than d letters. Each input substituted for one letter stays inside its one child at that node. The same holds inside the substituted displays. There is at least one opaque leaf overall. This rules out fixedness for the whole expression, even with only closed unit laws, and proves the least arity claimed in §4.

**Remaining question.** At a finite exhaustive fixed set above one, can the closed collisions at the unit force any of the exchange laws in (6), or another way of producing a fixed output with the table of §1? The first family shows why a power identity, a product commuting with the action, and an exact description of its generated trees still leave the other fixed terms to be studied.
