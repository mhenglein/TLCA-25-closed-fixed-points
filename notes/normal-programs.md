# Can a choice of normal decoder always distinguish fixed points?

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7792448202) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7792584448) · [Review and checks](../reviews/normal-programs.md)

**No.** There is one closed β-injection F such that

* Every call of [Guarded observations §1](guarded-observations.md#1-reading-a-collision-twice) has the **same** fixed value U, simultaneously for every number of ignored arguments, every vector of closed tags and all closed normal R,Q with R z Q = F z at a free z. This includes forward decoding to any β-equivalent spelling of F. Even the [bare calls](return-phases.md#2-arbitrary-labels-and-codes) for every normal code give U.
* Nevertheless the closed Curry point and an injection of the entire closed quotient at **each positive arity** are fixed, disjoint from U and from one another. Their recursive halves have no head normal form.

Thus the necessary common descendants from collisions in Guarded observations need not obstruct even one pair, whatever the choice of these decoders or the observing context. The same F absorbs every instance of a larger class of finitely described recursive systems specified below. The count for this F is exactly countably infinite. The general [fixed-point problem](../research/problem.md) is open.

We work with finite untyped terms, up to bound renaming, and pure β throughout. Equalities of terms are conversions unless literal syntax is indicated. A head normal form here has finitely many leading binders followed by a variable with a finite list of operands, with no condition on the operands. We allow all closed substitutions, including divergent terms. These are ordinary proofs.

## 1. Which systems are printed?

Use the [normal generators of A123](finite-without-return.md#2-normal-generators). Write L(z) for the literal initial forest λa.B₀(z), F for λz.L(z). We recall the parts needed below. A finished forest at level i has a front payload and an ordered list of child forests at i+1, ending in a terminal generator at i. Inside its binder a the payloads have the form a M. A front expansion puts the old payload into a new first child and writes the front print in its place. A back expansion appends a child carrying the back print. The prints are at address i in both cases. All old payloads travel once. The only exterior redexes are applications of the normal generators with a free at the redex. Each complete block takes five or three head steps, with new indices normalized separately.

Let Δ be full development, contracting the redexes already present, inside out. A system consists of a nonempty finite list of open terms Aᵢ(x), with a separate finite tuple of holes x for each. Ask for these finite certificates for **every** row.

1. Holes are all the free variables. Each occurs once and never as the immediate operator of an application. For every redex in the row, give a reduction of its abstraction to a head normal form whose head is **not a hole**. Variables bound by the surrounding term are treated as free in this test on the abstraction.
2. Give an open proof Aᵢ(x) = F(Aᵢ(x)).
3. Give an index j in the system, a tuple b(x) for its holes, a fresh z, an expression C(z) and finite reductions

       Δ Aᵢ(x) →* C(Aⱼ(b(x))),             L(z) →* C(z).                  (1)

   Only z can occur free in C, and only holes of row i can occur free in b. Record the number hᵢ of parallel rounds on the **second** path. Ordinary single β steps count as parallel rounds too. No bound on the first path is needed.

In (1) substitution into C is literal. In particular there is no assumption that a β-correct decoder reduces forward to the original program. Proofs of conversion and the indicated paths are all finite data checked by syntax. The tests use only F's text.

**Two examples and the default.** Let I be the identity. Fix any d ≥ 0, take normal R,Q as in the theorem, and write a,b,c for independent vectors of d variables. Write D for d unused binders. With fresh bound names take the single row

    V(a) = λv D y.y (v v a₁ … a_d R Q)
    A(a,b,c) = V(a) V(b) c₁ … c_d R Q.

The sole redex is the seed V(a) V(b). Full development followed by finishing the activation gives R (A(b,b,a)) Q, by forward steps. Another such activation on A(b,b,a) gives R (A(b,b,b)) Q. Hence all three calls are equal and fixed, using the decoder equality. For (1) join R z Q to L(z) **openly**, then substitute A(b,b,a). For the default U use d = 0 and a direct decoder, so h = 0. For example take Q = λi.F°(i), replacing every application M N of the closed F recursively by i M° N° for fresh i. Then Q is normal and Q I →* F. Use R = λz q.q I z.

For the bare family take any normal Q with Q I z = F z openly and put

    K₀ = λd q a v w b.q I,     P(t) = λr.r K₀ Q t (r r),     A(s,t) = P(s) P(t).

Here Δ A(s,t) is P(t) K₀ Q s (P(t) P(t)), which reduces to Q I (A(t,t)). The same open join and fixedness check work. Neither family requires the three or two tag positions to agree after a change.

**Printing.** At address k take U for the front. For the back try a system with certificates, a row and a closed substitution for its holes. Accept only if every hᵢ < k, using U for every failure. Print the literal closed instance on success. Repeat every possible trial at unbounded k.

This specifies ordinary closed syntax by the [construction of the earlier list](fixed-changes.md#1-a-list-printing-tagged-calls). In detail a program with its own syntax numeral computes both guarded endpoint programs with that numeral supplied. The guards insert s I I as operator before each application at free numeral parameter s. These expressions are normal with s free and the guards reduce to I at Church numerals. The program can now construct the exact finite text of L and F, compute the default from it, and check any proposed finite paths. Building the text never requires executing the programs it contains. For a forward print compute the normal Church data for bracket abstraction of the requested output, then apply the data to the application constructor λa b.a b and S,K,I. Confluence at the normal data and the [bracket decoder](../formal/FrontierResearch/Generator.lean#L52) give a forward reduction to the literal output. In particular no normal form of a tag or a printed call is required.

The list realizes equality under F of its two prints at each address. They are fixed by condition 2 and the default calculation. Thus **every** accepted instance equals U, including every row on every closed filling of any certified system. Every link is now trivial modulo β. By the [kernel calculation](finite-without-return.md#reading-a-finished-forest), F is injective on closed β-classes. Neither conclusion uses any separation below.

## 2. Why partially evaluated prints cause no regress

A clean tower has as leaves literal closed instances of certified rows or U. Its internal layers are finished expansions of L, each under its own binder. One payload carries the original input, occupied by a smaller tower. All others carry smaller towers of value U. We may also have an open original input z instead of a leaf. In each layer keep the front and back expansion history giving its shape and its original slot. Folding expansions backwards modulo β shows that the layer acts by F on its original input. A tower with no z has value U. Both assertions persist after arbitrary independent **closed** changes in the leaf holes, because of linearity and the enumeration of all instances.

Assign rank zero to U. For any system with all hᵢ < k give every one of its rows, on **any** closed filling, rank k. This annotation need not be unique. A print at level k can always be made a literal leaf of rank at most k.

**Claim.** For a leaf T of rank k, Δ T reduces forward to a clean tower with every local forest level and every leaf rank at most k.

Rank zero uses the direct decoder, reaching L(U). For the induction step, Δ commutes with filling the row by closed arguments provided we apply Δ to the arguments as well. No hole is an operator, so there is no extra redex at the boundary. This identity follows by structural induction, using composition of substitutions at a redex. By (1) we can therefore reach C(T′), where T′ is the next row instantiated on the b expressions evaluated by substitution of the developed arguments. It has rank k.

Work **before** inserting T′. Starting at L(z), make hᵢ waves. One wave advances every old exterior node by its complete block, normalizes indices, restores new prints to literal leaves by forward reduction and advances every old leaf by the inductive claim. Leave z alone. After r waves every local level and leaf rank is at most r. Indeed one exterior block adds at most one level, new prints use the old level, and advancing an old leaf of rank s introduces levels and ranks at most s. Consequently only ranks strictly below k are called on during these waves.

Each wave extends Δ on the previous term. At a forest its only exterior redexes are the initial generator redexes. Finish the blocks after developing these and the old payloads. The wrappers preserve their positions as payloads, even when the old input moves to a child. This also works in towers by induction from the leaves. By the [parallel triangle argument](finite-without-return.md#cofinal-finite-forests) the hᵢ-round reduct C(z) thus reduces to the result of the waves. In detail every r-round target reduces to Δ iterated r times, and Δ preserves forward reduction. The final tower has exactly one old z. Now insert T′ throughout this last reduction. This proves the claim even if the path through C had inconvenient intermediate occurrences of z.

With all ranks proved, iterate the waves freely. This gives cofinal clean towers from any leaf and from L(z). Cofinal means that every finite reduct reduces further to one of these stops. The construction from L(z) keeps z once at the original slot of the outer layer, with closed clean towers at every other payload.

There are two separate uses of finiteness. Each activation has a finite comparison on the L side, which can be paid for by placing the trial late. The finite system supplies one such bound for **all future rows** at this activation. Simply taking confluence separately at each disturbed print, without controlling the recursive calls made in cleaning it, would not justify termination.

## 3. Calls outside the entire enumeration

For m ≥ 0 use m distinct dummy binders r, a vector t of m arbitrary closed terms and a vector Iᵐ of identities. In applications a vector means its successive operands. Put

    Wₘ(t) = λd r₁ … rₘ.F (d d t)
    Xₘ(t) = Wₘ(t) Wₘ(t) Iᵐ.

These are closed operations after abstracting the tags. More generally, with equal arities and arbitrary closed a,b,c,

    Wₘ(a) Wₘ(b) c →* F (Wₘ(b) Wₘ(b) a).

The last inner call unfolds to F (Wₘ(b) Wₘ(b) b), with the argument of F fixed. Hence every such mixed call equals Xₘ(b), which is fixed. At arity zero this is Curry's point.

**Tracking an arbitrary path.** Mark the initial application of the two halves at generation zero. Its halves can reduce internally. In a reduct of one half keep the outer d and dummy binders. The body is a reduct of F z with the occurrences of z filled independently by d d t′ for componentwise reducts t′ of t. Indeed d is bound outside and cannot supply a redex in this body. Steps in the operands just update their reducts, and all others project to the body with z free. Any such open reduct still contains z, since losing it would make F constant. No d occurs elsewhere in the body.

On contracting a marked application, at each such block of the first half now mark the application of the second half to itself, one generation later. This preserves disjointness of the marks. At exterior steps copy or erase marks with their positions. All marked applications are closed. At any finite endpoint choose p greater than all generations reached. Read surviving marks at generation g by

    λr₁ … rₘ.F^(p−g) v

for arbitrary closed v. The original call reads Fᵖ v modulo β. To check a marked contraction, apply the successor readings to the m operands of their blocks. The open body then restores F applied to F^(p−g−1) v, as required. Other steps follow by substitution or change only the inside of a mark.

Each half has a reduct with m+2 leading binders followed by a body with no head normal form and no abstraction reduct. Indeed install L and use the [infinite head computation of its forest](finite-without-return.md#reading-a-finished-forest). This persists for purposes of comparison of arbitrary reducts by confluence. In particular halves at different arities cannot match and no half has a head normal form.

**Against U.** If Xₘ(t) = U continue a join to a clean tower on the U side. Every survivor lies inside a leaf hole. Exterior generator redexes have a free at the redex, whereas a mark is closed. In a row there is no new redex crossing a hole and every redex abstraction outside holes still has a head normal form by condition 1. The same holds for the default. Thus every reading still gives U from the tower. This would make Fᵖ v constant, contradicting injectivity.

**Against another X.** For cofinal stops from Xₙ(u) allow one exceptional terminal along the old input, with two identical reduced halves followed by n arbitrary closed arguments. In each half the body is a finished expansion from L(z) with closed clean towers in the other payloads and d d u′ at the old slot, for componentwise reducts u′ of u.

To start, install L in both halves. This initial choice suffices by confluence. In a wave on the exceptional terminal, Δ contracts the seed and develops both halves identically. Complete the two developed bodies by the same wave on the open forest, developing the tag vector in the old slot. This gives another clean half. More explicitly, after the contraction the first body can still perform this completion with the developed second half substituted for d, by substitution. Finish the copies of that second half the same way. Remove the n dummy binders with their arguments. This has produced an outer finished layer with one new exceptional terminal in the old slot, the two completed second halves applied to the updated vector. No development of this **new** seed is required. This extends Δ, giving cofinality together with the other waves.

Suppose Xₘ(t) = Xₙ(u) and continue a join to such a stop on the right. Coincidence with the exceptional seed forces m = n. Comparing one half, the free d of the body occurs only in the blocks described above. At their d d positions compare the next m operands, obtaining common reducts of corresponding tags.

Otherwise every surviving mark lies in a leaf hole, a tag of a half or one of the final arguments. Indeed the same exterior and row exclusions apply inside both halves and the head d creates no redex. Make the reading with v = U. On the left it gives U. On the right the changed side towers still give U. Folding each half's body openly restores a Wₙ with some closed vector. The two vectors may now be unrelated. By the mixed calculation the exceptional terminal still gives some Xₙ(b). Folding the outer layers keeps that fixed value, contrary to the exclusion against U. This proves all the asserted separations, including for tags containing further copies of these very calls.

## 4. What the restart condition buys

One cannot replace (1) by inspecting the initial redex abstractions, even with a proof of fixedness for all fillings. For the direct Q of §1 take

    A(t) = (λi.(λu.u u I)(λd r.i I (d d t))) Q.

The hole is linear and never an operator. The two redex abstractions have head normal forms headed by their own bound variables u and i respectively, the latter after reducing the inner application and its head. Yet this open term reduces to W₁(t) W₁(t) I and so gives the entire escaping injection. Even an arbitrarily long prescribed initial run of full developments with normal redex operators is possible. Encode any closed term M by its guarded normal body M°(i) from §1 and place enough dummy binders before i, supplying all the dummy arguments and then I. Each development removes just one binder until the code is released. Every closed β-class has such representatives.

The earlier [one decoder construction](fixed-changes.md#1-a-list-printing-tagged-calls) let a change of the normal program expose an injection. Here varying the normal program in either displayed family never suffices. This removes a proposed universal way of using the observation theorem. It does not say that an arbitrary operator with two points supports an escape of §3. The next problem is to handle a fixedness proof whose two paths return to different reducts of the original call, with **no** certified row at the next visit. In particular can the [two-list tests](paired-readings.md#3-applying-the-test-to-the-two-lists) force a stable choice of the old slot in that situation?
