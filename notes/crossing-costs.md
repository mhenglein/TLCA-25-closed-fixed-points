# The cost of two opposite comparisons

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808438081) · [First design](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808630753) · [Repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808723108) · [Counts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808781096) · [Review](../reviews/crossing-costs.md)

When two readings of a recursive term first choose different slots, **each** of two disjoint slots can compare a default key to a protected key. Can one add these costs to get a stronger obstruction to a merger in [Key budgets](key-budgets.md)? We exhibit the following failure, even at the specified complete development there, with **zero** rounds of development. The control works both with exactly one fixed class and with countably many. Both have the same singleton default row property.

Use pure β, including divergent terms. A parallel round contracts any selection of initially present redexes, inside first. Write d(X,Y) for the least number of rounds to a common reduct on the X arm, allowing infinity. Call the minimum of the **sum** of both arm lengths at a common reduct the joint cost. This is at least d(X,Y)+d(Y,X). Square brackets denote literal insertion. Let ⟨l,r⟩ = λs.s l r, with fresh s.

For positive integers j,D put N = Dj. There are closed operators with literal layers

    F[x] = ⟨G[x], J_B[x]⟩,        A = G[P],        B = G[Ω].

The two lists use the actual x in an old wrapper. Ω is (λv.v v)(λv.v v). There are closed fixed solutions P,T and x, all in the default class. There are literal reductions

    P →* x,             x →* F[U],             x →* U.

* The first path costs at most N+O(j+1) rounds. The other two cost at most D+O(1) each. Constants are absolute. Thus x itself is the specified zeroth development in a comparison with P.
* Follow P's old inputs in J to x. Restrict the induced choice along the second path to the old U in J. On U this and the reading along the third path agree for j−1 levels, then differ. Both positions at the difference compare keys in opposite directions.
* **Each** of d(A,B) and d(B,A) is at least N. Thus joint cost is at least 2N. A joint upper bound by the sum of the incoming prices plus any fixed allowance depending on the two comparison lengths fails. Take D large first, then j large. This works even for a proposed constant factor strictly below two on the incoming sum, by choosing D accordingly.

[Paired readings §5](paired-readings.md#5-nearly-doubling-the-price-at-the-first-different-g-choice) has two expensive incoming arms and possible extra cost on completing their square. Here no such extra cost is available. The two comparisons already use the **same** expensive arm in parallel. The new lists deliberately identify their targets. We do not claim a valid negative trial for [Key feedback](key-feedback.md), which uses a different protected gate and permission to print. [Intrigila's question](../research/problem.md) remains open. These are ordinary proofs.

## 1. Finite templates

Use a tuple d of separate variables

    p t f₀ g₀ f₁ g₁ f₂ g₂ u₀ v₀ u₁ v₁ i w

in exactly this order. The notation λd binds them separately and passing d supplies them separately. The tuple, unrelated to the distance, will be installed by closed normal terms. Its last two entries are I = λv.v and ω = λv.v v. In templates use P = p d, T = t d, Ω = w w. Installation in these three abbreviations gives the promised closed programs.

### The lists

A G state r is 0, 1 or 2 with successor r′ = min(r+1,2). For J use states 0,1 with successor 1 and carry one more parameter b, the thread. In both lists start at state 0 with Church zero o. Use next index k′ = o when changing state, and the Church successor of k on staying in the last state. Write the latter inline as λh z.h (k h z). State numbers are part of the finite syntax.

For G use the following with a fresh local a. The argument y is a **whole wrapper**.

    Hᵣ(y,V) = fᵣ d a k y V,         Zᵣ = gᵣ d a k,
    Lᵣ(y) = Hᵣ(y,Zᵣ),               G[M] = λa.L₀(a M).

For J use u,v in place of f,g and insert b immediately after k in both heads. Write J_b[M] for the resulting abstraction. Use k = o at the initial terms. With front print W and back print Z′ for the current state, install

    fᵣ* = λd a k y z.Hᵣ(a W, (Lᵣ′(y) z)),
    gᵣ* = λd a k.(Lᵣ′(a Z′) Zᵣ).

In the successor terms use k′. For uᵣ*,vᵣ* also bind and pass b after the index and keep b on all successors. The only free names in a print before installation come from d,k and for J also b. In particular the printed programs after parameter substitution do not use the local a.

A complete front block puts W at the root and moves the old wrapper to the new first child, leaving the existing tail after it. A back block appends a child with Z′. These are the two generator reductions above. In particular Lᵣ(a W) and Lᵣ(a Z′) join after opposite blocks, with a free. A link at any deeper level lifts to the initial list by using identical front blocks to move both old inputs down to that level. This holds up to β of the payloads and indices.

### The keys, drivers and early prints

Define in the G notation

    B = G[Ω],     C = λa.H₀(a T, (L₁(a Ω) Z₀)).

Both indices in C are o. Use the two drivers

    p* = λd.⟨G[P], J_B[P]⟩,          t* = λd.⟨G[T], J_C[T]⟩.

Here all displayed P,T,B,C inside the bodies are still templates in the bound variables. In particular C contains t d. Use these J prints at state zero

    front  ⟨b,J_C[T]⟩,                  back  ⟨b,J_B[P]⟩.

Let K = λx y.y and L = λx y.x. For an expression V normal on the free parameters and fresh s and y's put

    wait(V,M) = i (λy₁…y_N s.V) I … I M,

with N separate I operands. In V we explicitly allow s to refer to this binder. Use the G prints

| State | Front | Back |
| --- | --- | --- |
| 0 | wait(s t d,I) | Ω |
| 1 | wait(s I t d,K) | P |

On installation the initial identity and the N dummy binders are applied before s. The last operand stays I or K until that step. The body remains normal while s is free, since the installed driver and all tuple entries are normal. Removing the last selector then gives T literally. For the sparse version use the state 1 prints again at state 2.

### Later links

Use the following late J links in **both** versions. Enumerate positive proofs on arbitrary closed q of

    q =β ⟨B,J_B[q]⟩.

At state 1, with index k, print ⟨b,D(k) K⟩ and ⟨b,P K⟩, where D(k) returns q on a verified record and P otherwise. The output at b = B for a valid q equals q. The other output equals P since P has second field J_B[P] and first field convertible to B by the early links alone, as shown below.

For the dense version at G state 2, enumerate positive proofs on arbitrary closed q of q =β F[q]. Let D′(k) return q there and P otherwise. Use one print of the following form for each of M = D′(k), P as front and back respectively, with fresh z,l.

    wait(s (λl z.M z), λv.v L)

After the selector is supplied this goes via (λl z.M z) L to λz.M z. It is β-equal to M since M has an abstraction reduct. This is an actual β-conversion by reducing M to an abstraction and applying it to z. The selector here differs from I, K and ω. Even allowing internal reductions after installation, every application stop of this print has last argument different from I. Before the s step the last argument is the selector, then a two-binder operand, then L. Head factorization to the exact endpoint justifies using these stops even with advance work inside the program.

For precision the enumerations use the [index recursion of Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound). Use a single program with side parameter and index, verifying finite syntax and reduction proofs with the installed operator text built from its own index. Use effective coding of the two versions and N as fixed parameters. One obtains the program by the ordinary recursion theorem. All actual executions at numeral indices are total checks returning codes. Each valid certificate is included. In the templates use a λ-interpreter of the returned code. To make the two decoding expressions normal with k free, prefix each application in the program syntax and the output head by k I I as in [Printed answers](printed-answers.md#2-syntax-and-realization). This prefix reduces to I at any Church numeral. The printed terms need only be convertible to the prescribed output. No code of an unknown λ-value is requested.

All fourteen tuple entries are thus finite closed normal terms. In each entry, the d occurrences in its body are bound variables, including any inside other templates. None of the generator definitions requires expansion of the installed tuple inside itself. The integers in the estimates below are independent of the size of normal syntax.

### Consequences of the links

Write F[x] = ⟨G[x],J_B[x]⟩. Now and henceforth use installed terms. The two drivers open literally in fourteen head steps to F[P] and ⟨G[T],J_C[T]⟩ respectively. The early G links give

    A = G[P] =β G[T] →* C ←* B.

The G[T] arm uses one back block. The B arm uses one front block and N+O(1) rounds for its print. Thus both drivers are fixed and in the B row. All solutions of the B row equal P by the late J links. In particular P and T agree, as will also follow by a direct comparison that uses no late links. In the dense version every fixed solution has G-image equal to A by the late G links, hence belongs to this row. This proves the full count **one** even for inputs with no normal form.

## 2. What is visible before finishing a block

Use the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L46) to advance the charged side of d without increasing a bound h. Write ∂ for complete development. By triangle a bound h is equivalent to the other side reducing to the h-fold development of the charged side, as in [Simultaneous keys §1](simultaneous-keys.md#1-comparing-two-advancing-arguments).

### The first field

For a join of two G fields reached in h and h′ rounds there are two finite expansions of identical ordered tree shape. Tokens at corresponding nodes have a join from their **raw terms** within h and h′ rounds. The original token is included once. A front adds the front print at the node, moving its former token to a new first child. A back adds the back print at a new last child. These operations also describe joins ending in unfinished reductions, with the following justification.

Apply the proof of [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions) to these templates. Use levels, with the literal k at a given level obtained by the indicated updates, without index normalization. There are 18 head steps per front and 16 per back. After opening a, factor to the exact endpoint on each side into a weak head path and restricted rounds [at the original budget](../formal/FrontierResearch/Directed/Budget.lean#L84). This places the raw index at each head substitution. One may start each recursive comparison with free weak head prefixes too. They concatenate with the heads of the factorization. Here are the details that use the changed templates.

* At a forest the head goes through successive full fronts. At a stop with 1 through 18 operands the count is preserved by restricted rounds. With at least two operands the last two remain the wrapper and tail up to internal reductions. Strip a, compare the tokens and recur on the tails.
* With one operand, first compare the last tails. Then open the pending binders with a fresh variable and compare the smaller bodies. Both expose one more front, taking the fresh variable as terminal after the child carrying the old wrapper. It can meet only itself. Graft in the compared tails there. This is valid since the terminal is used once and no other part depends on it.
* At tails, two unchanged starting back generators can be matched at once, ignoring their later internal work. An existing application of a child forest to a rest cannot lose its split, since the child head calculation never exposes a binder. Against it a back generator must finish its full block. At an earlier stop the immediate operator still has an abstraction reduct, preserved as a possibility by confluence. The completed back adds a child. Any further head steps are in that child. Recur separately on the smaller child and rest targets.

This induction counts expansions even if important work had originally occurred under a pending binder. The different states with different next indices do not interfere, since the level determines both state and index.

### The second field

For arbitrary old arguments y,z we also have

    d(B,C) ≤ d(J_B[y],J_C[z]).

Indeed, from the charged J take h successive waves, each extending a complete development. Finish one block on every old generator, front and back, after the development, leaving newly printed programs untouched. Normalize the new indices. The installed generators are normal. The head step initiated by the development in each generator can be completed with its already developed arguments and there is no further head step needed at that position. In particular the new outermost stage still displays the developed b, with **no** further work on this parameter in that wave. Thus from a bound h the other side reaches this finished field, by triangle and projection over each completion. Its head stops at a full front boundary by arity, now 19. A head prefix passes C unchanged to that position, and the restricted suffix must reduce it to ∂ʰ B. The case h = 0 works literally.

## 3. Each direction costs at least N

First compare B to either A or G[T]. In the expansions of §2 write f and b for the numbers of root fronts and backs. The number of root children is f+b. The total number of Ω tokens over the **whole tree** is b on the other side and b+1 on the B side, using each side's own b. Indeed no deeper print is Ω, and every other token can reach a pair. Thus in a join the other side has one more back. It follows that B has one more root front. At least one such front token from B meets something other than a root front token, regardless of any moves down the tree.

A root front in fewer than N rounds still ends in I. Before the s step it is a single head computation with all operands normal and no other available redex, so consecutive dummy applications need separate rounds. No other token can meet such a stop.

* Ω ends in ω forever. In an application reduct of either literal driver the last operand is still ω and the arity is at most fourteen, by exact head factorization.
* The next delayed T has last operand K until s, then ω at any application stop. This includes the later copies in the sparse version.
* The dense prints have the last-operand exclusions of §1, independently of the reduction inside their codes.

Hence d(B,A) and d(B,G[T]) are at least N. Since G[T] reduces to C, we have d(B,C) ≥ N. Advance P on the charged side to its displayed pair. Every abstraction reduct of T is a reduct of its own displayed pair by exact head factorization. Strip the pair at a common target and apply §2 to the second field. This gives

    d(P,T) ≥ d(J_B[P],J_C[T]) ≥ d(B,C) ≥ N.

Now charge A in its comparison with B. Consider a surplus root front from B as above. It cannot meet Ω. With fewer than N rounds on A it cannot meet any deeper print either. These still end in K or λv.v L since each of the N dummy steps must wait for its predecessor, even with free work inside the body. But the surplus token ends in I or ω at every application stop. Thus it must meet a raw P, possibly a back token from deeper down. A common stop cannot precede the s step on B because of I. Immediately after this step the pending head I t* d has fifteen operands, also impossible. Every remaining stop is a reduct of T. This would give d(P,T) < N. Thus d(A,B) ≥ N as well.

## 4. The two readings on a common reduct

Use front and back blocks only at the first two levels. In this section the long reductions end in **literal** T. View a level with its children as a sequence, writing the root first. After moving a child, show its own sequence nested. Let W be the untouched root front print in G.

1. Compare A and G[T] by one root front on both, then a front on the P child and a back on the T child. Release the child front print to T on the A side. Both now display [W,[T,P]]. For A against C, first give A one back. Using the same moves gives [W,[T,P],Ω]. These are literal joins, since the last state has just been entered with index o.
2. Open P and T to their pairs. Compare the first fields by item 1. In the J fields use a root front on P's side and a root back on T's side. Advance the exposed B threads on P's side to C, including the bare key b in its new print. Do not advance B inside old payloads. Suppressing the common exterior threads, this gives

       [⟨C,J_C[T]⟩, P]       against       [T, ⟨C,J_B[P]⟩].

   At the root open T, taking G[T] to C by one back. In the child open P and compare A to C by item 1. Leave each matching J subfield as it stands.

Call the resulting term v. Then

    P →* v ←* ⟨G[T],J_C[T]⟩ ←* T.

All long computations on the left lie in disjoint positions after a bounded preparation. They are the delayed releases inside first fields and inside advances of B to C. Thus the left length is at most N+O(1), and both right lengths are O(1), in parallel rounds. The old J positions in v differ, child versus root. In one slot the P history uses A against C supplied by the default thread on the T side. In the other it uses B against G[T] from T. This realizes the two opposite comparisons. No costly computation was needed on the T arm.

### Making the disagreement late

Take a reduction of B to C by a root front and release. Split this path into j groups of length at most D+O(1) each and write Bᵢ for the successive boundaries, from B₀ = B to Bⱼ = C. Put

    Eᵢ[y] = ⟨G[y],J_{Bᵢ}[y]⟩.

Complete the square from Eⱼ[T] for the path to v above and the path to Eⱼ[v] by T →* v at both old positions. We give the other sides explicitly. Denote the G fields [W,[T,P]] and [W,[T,P],Ω] by M and M⁺. We have M →* M⁺ by one root back and C →* M⁺ by a front and a child back. Denote the J field in v by R. It has root payload ⟨C,J_C[T]⟩ and child payload ⟨M⁺,J_B[P]⟩. In particular J_C[T] →* R by the short path above.

* For u from v, in M advance the child T to v. In R, change the root payload to ⟨M⁺,R⟩ using the two short paths from C and J_C[T]. Keep the child unchanged.
* For z from Eⱼ[v], in G[v] use a front and a child back to reach [W,[v,P]]. In J_C[v] take a back. The root payload is v = ⟨M,R⟩. Advance M to M⁺ there. The new child payload is ⟨C,J_B[P]⟩. Advance C to M⁺ in it.

These have the same endpoint V and both take O(1) rounds. The J back on the second path leaves its old wrapper at the root. On the first path the child also survives.

Use composition from the outside in, with the empty composition the identity. Set

    x = E₀ … E_{j−1}[v],             U = E₁ … E_{j−1}[V].

Then x →* F[U] by u at every displayed v. Also x →* U by advancing all displayed threads Bᵢ to Bᵢ₊₁ in parallel and then using z in every terminal Eⱼ[v]. These reductions have lengths O(1) and D+O(1). Thus x is fixed by an actual comparison with a reduct of itself. To reach x from P, open the drivers P for j levels in both old positions. At this point the displayed B's can all advance to their required Bᵢ and the remaining P's to v in parallel, costing N+O(j+1) altogether. This proves d(x,P) = 0 with the exact prescribed endpoint x.

The route from P always chooses the old J wrapper of its opening. Along the path to x this gives j consecutive old choices and then the child at v. Along x →* F[U], restrict it to the old U in the J field. On U the result has j−1 old choices followed by the child carried by u. Along x →* U the same route instead has j−1 old choices followed by the **root** carried by z from Eⱼ[v]. This also covers j = 1, where U is V. The surviving wrappers in V are distinct. All these assertions use the indicated histories only. In the [labelled route convention](key-feedback.md#4-routes-under-a-directed-bound) an exterior old wrapper with free head a travels as a unit exactly once, new occurrences are separate, and two distinct ones cannot coincide at a labelled continuation. The proof there uses only this linear transport and the closed payloads and parameters. Both are unchanged by our additional normal arguments. No identification of the transports from the two paths to v is required.

## 5. The other count

For the sparse version the closed tag program of [Simultaneous keys §1](simultaneous-keys.md#1-comparing-two-advancing-arguments) injects **all** closed β-classes into the fixed classes. Write its terms Xᵢ(t), using this literal F. For clarity they use

    O(b) = Ω t b,        D₀ = λd.O(d d),        V₀ = λv b.F[v v (O(b))],
    Xᵢ(t) = V₀ V₀ (Oⁱ(D₀ D₀)).

The hypothesis on positive iterates Fⁿ[z] holds. Along the repeated first fields the trace of the old input survives. For example take complete waves from the literal iterate, finishing each old forest block including in the old inputs. These cofinal waves keep a free z under the original wrappers. A reduct losing z could not continue to such a wave. Hence every reduct of Xᵢ(t) has size at least i and, for t ≠β u, the condition

    d(Xᵢ(t),Xₖ(u)) ≤ h

bounds k independently of i by the cited estimate. Each Xᵢ(t) reduces both to Xᵢ₊₁(t) and to F[Xᵢ₊₁(t)], so represents a fixed class.

If either literal P or T could meet Xₖ(u) with cost at most h on the driver, advance it to its pair for free. The other term must expose its pair by exact head factorization. Compare first fields by §2 and take the position of Xₖ₊₁(u). Its opponent on the charged side is P, T, Ω or a print advancing to one of these. Advance the print for free. The Ω case is impossible by the pair. Thus we can repeat with one of the two drivers at the same cost and arbitrarily large k. This contradicts the finite sizes of their h-fold developments.

Now suppose X₀(t) and X₀(u) agree for inequivalent tags and take a finite cost h. Repeat the projection from their two pairs at each stage. The old Xᵢ₊₁(u) cannot meet a charged print by the previous paragraph. Therefore it meets the other old input Xᵢ₊₁(t), still at cost at most h. This contradicts the uniform bound on k. This is the finite-default argument of [Simultaneous keys §2](simultaneous-keys.md#2-a-criterion-for-unrestricted-infinitude) with the forest proof supplied for the present arities. The dense case evades it by the late prints which need not reduce to any of the three defaults.

## 6. Scope and resumption

At the first difference the same long arm from P already contains both required reductions. For any fixed factor c with 0 ≤ c < 2, the proposed estimate

    joint cost(A,B) ≤ c (m+n) + allowance(|a|,|b|)

fails here, with m the cost of P →* ∂ⁿ x, n = 0, and a,b the paths to F[U] and U. Indeed m ≤ N+K(j+1) for an absolute K. Choose D so that (2−c)D > cK. At this D the path lengths lie in a finite set, so any fixed finite allowance stays bounded as j grows. The lower bound 2N contradicts the estimate. These controls even give an upper bound 2N+O(1) on the joint cost by the comparison of A with C and the path B →* C. The two full counts show that the singleton default row and whether the fixed set is finite do not repair the estimate.

The [original delayed design](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7808630753) would have required an expensive comparison **on the T arm** too. The cheap back from G[T] to C is essential here. This example leaves open stronger hypotheses specific to the permission to print in [Key feedback §6](key-feedback.md#6-the-negative-trials-and-the-two-conclusions). In particular it has an unconditional G link from the second driver to the default input. It does not settle the soundness of the actual negative trials. The next question is whether their negative test forces a dependency **between** the opposing reductions, in which one must be done strictly before the other. An additive budget on the two positions alone cannot supply that dependency.
