# An uncomputable wait inside a certified auxiliary

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814679191) · [Earlier case](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814762634) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814832308) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815006450) · [Review](../reviews/delayed-register.md)

**The auxiliary conversions in [Seed recognition §6](seed-recognition.md#6-what-a-negative-answer-can-release) do not give a computable depth bound, even with normal generators and no stream parameter at any stage or terminal.** In [Certified histories](certified-histories.md) the stage carried a stream. Here all stages use just the two generators, local name, numeral, old wrapper and tail. The entire computation is hidden in one old wrapper. On the other hand, these auxiliary conversions need ever later links, with a lower bound on actual proof prices inside the installed list.

Given any machine on one input and u ≥ 3, we construct a closed F with fixed terms S,P and T(z,v) at every closed v. All installed prints equal S by uniformly computable β-proofs. The fixedness comparison for T uses one front and comes with its auxiliary conversion. For each requested finite length one gets the corresponding repeated comparison and conversions, regardless of whether the machine stops. Count choices of a wrapper in successive finished fields until reaching the literal P by reduction. If the first positive test is k ≥ 1, then

* the shortest depth from T(z,v) is 2k+1, and the minimum at any installed print is uk,
* P = S and **all** closed fixed points equal S.

If the machine runs forever there is no such display at T(z,v) and v ↦ T(z,v) is an injection on the entire closed β quotient. Consequently even with those proofs there is no uniform computable upper bound on affirmative depths total on these inputs. Bounded simulation would decide halting. The margin uk − (2k+1) can be arbitrarily large. Both counts include divergent terms. This is an ordinary argument in pure β. It realizes only the two known counts. [TLCA 25](../research/problem.md) is open.

## 1. No extra stage argument

All definitions are finite templates with fresh local names. Write I for identity, K,E for first and second projection and ⟨x,y⟩ for λs.s x y. Use [spine numerals](key-projection.md#3-replaying-a-comparison-at-a-free-base)

    Nⱼ = λh.h I … I           (j+1 operands),
    s(t) = λh.t h I,          t₀ = N₀,        tⱼ₊₁ = s(tⱼ).

Write subscripts at j for tⱼ or its normalization as specified. At free generator parameters p,q use

    G(t) = q p q a t,         H(t,x,v) = p p q a t (a x) v,
    B[x] = λa.H(t₀,x,G(t₀)),                    F = λx.B[x],
    C(y,x) = λa.H(t₀,y,H(t₁,x,G(t₁)) G(t₀)).

The normal generators f,g are given by

    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v),
    g = λp q a t.H(s(t),U(t),G(s(t))) G(t).

Use the open templates below with p,q free in V,U. Then install p=f, q=g in B,C and the other terms. In particular V,U are not recursively defined through the syntax of the installed generators. At each stage six head steps insert a front V, moving the old wrapper into the first child. Four steps at the terminal append U. Each child is one index higher. Thus

    B[x] →* C(V(t₀),x),         B[x] →* C(x,U(t₀)),
    B[V(tⱼ)] = B[U(tⱼ)]                                 (1)

for every j. For the last equality perform the two expansions at j, then lift to zero by equal front expansions on both sides at every earlier index. Use [the normal list proof](finite-without-return.md#2-normal-generators) with the extra binder for the local name a.

### The calls

Take

    Q = λe.e I e,       D = λi r a.i p p q a t₀ (a (i Q r)) (i q p q a t₀),
    P = Q D,           L = λl v.B[l l v],             S = L L I,
    Z₀ = λb c x.⟨x,b b c (c x)⟩,     Z(x) = Z₀ Z₀ F x,     z = Z(P).

Then D is normal also after installation, P →* B[P], S →* B[S], and Z(x) →* ⟨x,Z(F x)⟩. Use the following calls with t an index, r a register.

    h = λh r b.b (h h (r E)) (r K),
    read(w,r) = w I N(w) K (w I h h r) E,
    A(t,r) = M M r t,
    M = λm r t.test(t) (λw.B[m m r (s(w))])
                         (λw.read(w,r))
                         (λw.read(w,w I Z₀ Z₀ F Y(w)))
                         (λw.w I L L I) t,
    R = λt i.i M M (i Z₀ Z₀ F (i Q D)) t,
    V(t) = t I R t I,                  U(t) = t I L L I.

Here N(w) in the reader denotes a program, distinct from the spine numerals Nⱼ. On index j it gives λc b.b c … c with uj arguments. Thus reading at that index skips uj cells then takes the first field. The programs test, N, Y are normal with their index free. Indeed the index applied to I yields I, which can guard any application. The index can be converted to a Church numeral by consuming its I arguments with a final K sentinel as in the cited construction. These are the four choices of test, in order.

1. The bounded machine test at j has not succeeded. At zero always take this case. It gives B[A(s(t),r)].
2. This is the first success, at j = k if the machine stops after k−1 transitions. Read the given register.
3. The first success is earlier and j codes a closed y with a finite proof F y = y. Read the stream starting at Y(t), which reduces to y.
4. Otherwise give S.

Repeat each proposed certificate at arbitrarily large addresses. Use the [effective installation](certified-histories.md#1-install-a-reader-at-each-address) with these new finite templates. From proposed code compute f,g,F syntactically. Use program-index self-reference for the finite proof check against this F. The [forward compiler](../formal/FrontierResearch/Generator.lean#L52) and a term decoder give Y on successful data. A test makes no unbounded search for a fixedness proof. All the templates inserted inside f,g are normal at their free parameters. In particular the failed branch has head p under its field binder, and the call m m r has a variable head.

## 2. Why every auxiliary proof is available

Write Aⱼ(r) for A(tⱼ,r). The installed raw print V(tⱼ) reduces to Aⱼ(z) and U(tⱼ) reduces to S. Consider first a failed test. Without inspecting even one step of the next decision, (1) gives

    Aⱼ(z) = B[Aⱼ₊₁(z)] = B[S] = S.                       (2)

This uses the link at **j+1**. There is no induction on the machine's future. On the first success the result is F to the power uj on P. At a successful proof test it is that power on y. Each is fixed, so the link at j itself identifies it with S. The last case already returns S. This is a total proof algorithm for every installed print. The same arguments allow normalization of indices or other certified reductions.

If k exists the second case proves P = S. Every closed fixed y has a proof considered in the third case, so is S. This is the full upper bound.

Put J(r) = ⟨P,r⟩ and b(v) = λx y l.x y l v. Use

    t = λt r b.C(A₀(r), t t (Jᵘ(r)) b),            T(r,v) = t t r b(v).

Three head steps expose C. Write Wᵢ for i cells with entries P,B[P],…,Bⁱ⁻¹[P] followed by Z(Bⁱ[P]). Thus W₀ = z. Then

    Wᵢ →* Wᵢ₊ₗ,                       Jˡ(Wᵢ) →* Wᵢ₊ₗ.

For the first path expose l cells and contract each new F application in the new stream argument to the literal B template. The new entries need zero through l−1 openings P →* B[P]. The old entries and the last argument need l. This proves both forward reductions.

Compare T(z,v) to B[T(z,v)]. Expand the latter once at the front and reduce the print to A₀(z). On both sides reach

    C(A₀(z), T(Wᵤ,v)).

The required auxiliary proof is (2) at zero. For any finite number of levels expose repeated children, at level i joining Jⁱᵘ(z) with z at Wᵢᵤ in the auxiliary. Do the same at the last recursive argument. This works with a divergent v, without deciding anything about that argument or the machine.

## 3. Shortest depth

A display reduces to a finished field, chooses one wrapper and continues in its payload, repeating for a finite number of choices and ending by reduction to P. At depth zero only the final reduction is required. Finished stages and tails are the [usual finite forests](finite-without-return.md#reading-a-finished-forest) with indices normalized. Surrounding names stay free.

**Actual alternatives.** From B[x] every chosen payload is a reduct of x or a raw installed print. From C(y,x) also allow y. For the proof factor the path to the finished target at the head, under the binder. The stage arities descend from six to one and repeat. A finished target needs six, so each stop is at a complete block. The last two arguments then reduce separately, with the wrapper intact. The operator of a nonempty tail has no abstraction reduct, whereas G can reach such a tail only after its four steps since earlier its immediate operator can reach a binder. Continue on the smaller targets. Indices may start as iterated unnormalized successors, since steps in them can be replayed in each copy.

Check that a head test cannot miss a premature P. At S and at the raw terminal print the last argument stays I until a field appears. At V the last I guards R, then the address stays last through the test of A. This follows also for arbitrary bounded test programs by taking fresh variables for the four branches. The head computation reaches exactly the selected variable with no arguments before reinstalling the branches. Neither I nor an address can reduce to D. At a pending T the tag b(v) cannot become D, since its first body head after three binders is a variable with three arguments, whereas D has more. At the start of a power F x the last x represents a fixed value with a field reduct and unsolvable body. It cannot reach the normal D.

In the read the final E stays pending while the program supplies uj copies of K. By factorization on two fresh variables the head is the second with that arity and the operands each reduce to the first. The K tests therefore select exact tail calls. At the sentinel the remaining stops are E applied to two arguments and I applied to the current stream projection, whose operator I cannot become Q. A projection still has K or E pending, or is selecting an entry with the discarded stream tail last. The latter has a pair reduct and cannot become D. These are the [reader checks](certified-histories.md#3-exact-depths) with the new index guard. At the end of a data read the first uj layers still precede any work required of Y(t). At the first success the guarded initial I Q D may itself reduce to P. The bounds always allow this. Exact weak head factorization permits internal reductions in any of these stops.

**Minimum over installed prints.** Include S and allow the guarded versions coming from R. If k exists, the minimum is uk. The read at k attains it by taking old inputs. A failure leading to another A adds a level, then the next address of the same installed sequence is available. More explicitly one can include every Aⱼ(z) and its versions with the two initial register guards still present. These versions are reached from V at no display cost. Neither a failed test nor S can be a minimizer, since the first choice would reach the same collection up to reduction. In either kind of successful read a departure from the old inputs within the first uj ≥ uk layers would likewise contradict minimality.

**Minimum at T.** After l continuations starting at T(Wᵢ,v), the register is J to the power ul on Wᵢ. Before any fresh print, going to the auxiliary requires one choice then k failed-address levels. At the success the old reader skips uk entries. If ul ≥ uk it sees P, and otherwise it sees an entry with uk−ul layers on P. The Wᵢ convention gives B in exposed entries and additional F applications at later ones, each at cost one. Reductions in the register can be prepended to these calculations. Consequently a route staying on old inputs costs at least

    l + 1 + k + max(uk−ul,0).

The minimum is 2k+1 at l = k and is attained. A fresh print at **any** point costs at least 1+uk, strictly larger. This proves the formula including switches during failed tests. With no k, a shortest display among S, the installed prints, all the calls and all their shifted auxiliary continuations would require a shorter one in that same set. No finite display exists.

The short path at z ends at the P in the original stream. After s of the transfers of §2, 0 ≤ s ≤ k, the corresponding route takes k−s continuations then the auxiliary and k failed levels. It reads entry us in the original stream after skipping the prepended entries. The final us layers give depth 2k+1+s(u−1). Indeed exposing Wᵤ passes the old stream argument into the layers, while joining Jᵘ(z) to Wᵤ opens that argument u times. The failed levels pass the register unchanged. The projections of the reader choose independently of the entries, so those openings replay inside the chosen entry. The extra k failed levels are what let this example use ordinary stages.

## 4. What every proof must pay

Suppose there is no k. There is an obstruction to using (2) in a schedule which asks for proofs **before** a release. We prove a price bound for the actual installed F, without changing it or arguing that a proof persists through a code change.

Let d(X,Y) be the least number of parallel β rounds from X to a common reduct with Y, leaving the Y arm unrestricted. For every j and X equal **as a spelling** to Aⱼ(z) or V(tⱼ),

    d(B[X],X) ≥ j+3,                        d(S,Aⱼ(z)) ≥ j+3.          (3)

The first inequality also holds with F X on the left by projecting through its outer contraction. There is no bound here on all other representatives of a class.

### Projection used in the proof

At a common reduct of two B fields, follow one old wrapper on the first side. Its payload has a join **strictly inside** the common term with the other old input or a raw print from the second side. The second budget does not increase. This also works starting with either or both layers already expanded to C with the two indicated old slots. This is the [unfinished comparison lemma](ordered-links.md#2-actual-joins-including-unfinished-reductions) with one more prefix argument on both generators. To recall the proof, [factor to the given endpoint](../formal/FrontierResearch/Directed/Budget.lean#L84), keeping the same budget in each remaining component. At stages record complete blocks on both sides. The remaining head arities agree. With at least two operands, strip the wrapper head and compare tails separately. With one operand open the head binders at a fresh tail variable. This gives the next stages with the previous front now in a first child and that variable in place of the last tail. Recurse on the smaller common body, grafting the separately compared tails at the variable. At tails the four steps from G are compulsory against a nonempty tail, by the operator test in §3. Two terminals need no old-slot comparison. This gives the claim with prints taken at literal unnormalized successors. None of these steps has to normalize an entire payload.

### A strictly later address

On the **first** side take Aᵢ(r), allowing any register and any index convertible to Nᵢ. On the **second** side take S, a raw back, Aₗ(r′) or a raw front at l, requiring l < i in the last two cases. Also allow B[Aᵢ(r′)] or B[V(tᵢ)] as second side. In the initial comparison only, we may replace first Aᵢ(r) by V(tᵢ) against either literal B case.

Every join must be at a binder. Before a field the first A retains its numeral, and the other pending calls retain I or a distinct numeral. The literal B already has its binder. By budget factorization the first fields can be used with the same upper bound on the second budget. The first old payload is A at i+1, with possibly guarded register. On the other side an old payload is S or an A of index at most i, or the literal B input of index i. If a raw back or a raw front below i+1 is matched the same descent applies. Each such comparison has a strictly smaller common endpoint by projection.

It remains to meet a raw front at l ≥ i+1. This costs **at least l+2 on the front side**. First normalize its index freely on this side by the parallel rectangle, leaving the opposite arm unbounded. In

    Nₗ I R Nₗ I

the last I still cannot meet the pending numeral of A at i+1. Reaching even I R Nₗ I takes l+2 serial rounds, one to install I followed by l+1 successive identity contractions. Independent steps inside R do not advance this spine. This covers also a join before the raw call reaches a field. Induction on the size of the original endpoint proves the bound i+3. In particular (3) holds. Tracking the same descent without prices shows exactly why a sufficiently late front has to be available.

### Total count on divergence

For completeness the tag v survives in T(z,v). Minimize the size of a common reduct, if one exists, between a T call and a T call with an inequivalent tag, or between a T call and an A call, S or a raw print. Allow arbitrary registers and indices as above. At a pending comparison between T calls the last arguments b(v) identify the tags by their rigid heads. Against a non-call the last operands I and the indices cannot become b(v). At a binder comparison project the continuation slot of C. Its next T has the same tag. The opposite slot holds another continuation with the other tag, an auxiliary, S or a print, up to forward reduction. The resulting smaller join contradicts minimality. This includes tags without normal forms. Countability of syntax gives the upper bound.

## 5. Limit and next test

The shortest-depth obstruction now applies with normal generators, normal finished indices, a proof for every auxiliary, and **no additional stage argument** storing the register. Formula (2) needs the next address because failure calls install the register in a fresh old payload. On nonhalting inputs even a different fixedness proof of these very calls must pay (3). A rule requiring a smaller directed proof cost at each address cannot simply install these literal relays.

This leaves a sharp difference from the proposed negative-test construction. Can a shortest display change to an old auxiliary **if each actual proof needed to identify that auxiliary can itself reach only earlier releases**? To use this induction one must show that continuing the marked display through the proof cannot reach a later print by work already done in the stored argument. Bound (3) proves that a later raw front is forced for this particular sequence. It gives no such alternative for arbitrary fixedness proofs, where distinct pending spellings can meet before the field. The question remains open.
