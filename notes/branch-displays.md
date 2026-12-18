# Charging both sides when one child suffices

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7852767366) · [First tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7853083083) · [Checks](../reviews/branch-displays.md)

Put *two* copies of a fixed input in one list slot. At a split both have to agree with the opposing entry. Does keeping both requirements prevent a late split? One unfiltered stream still supplies the entire binary tree of late splits (§6). It does not justify releasing the stream itself.

There is a different obstruction to using this duplication for a finite count. At any desired pair of rates, **one raw entry has to withstand a test on every single branch**. At each layer we can keep either child and allow an arbitrary term as sibling. The comparison can use a new spelling and pay on both sides at every step. There is no constant total cap in the reverse direction. Even if one can keep making steps at the allowed combined rate, each price separately must track its prescribed rate to within an additive constant. The rule includes arbitrary divergent terms. Its failure gives a closed injection of the entire closed β quotient into the fixed set.

These are ordinary results in pure untyped λβ on finite terms, using the [timing of a split](marker-pairs.md#4-paying-for-actual-β-paths) and the [growth of the tail](forced-children.md#2-an-elementary-lower-bound-on-a-single-input). We have no proof that an exhaustive list would fail the test. [Intrigila's problem](../research/problem.md) remains **open**.

## 1. The test

Write ⟨u,v⟩ = λb.b u v, Δu = ⟨u,u⟩, I = λv.v and K = λv w.v. For the list J use the [Scott syntax](marker-pairs.md#1-lists-and-old-positions) with local a. Put

    o = λb c.b                σ(t) = λb c.c t              tᵢ = σⁱ(o)
    f = λf g t y z.f f g t (a E(t)) ((f f g σ(t) y (g f g σ(t))) z)
    g = λf g t.(f f g σ(t) (a D(t)) (g f g σ(t))) (g f g t)
    Gᵢ = g f g tᵢ                       Hᵢ(u,v) = f f g tᵢ (a u) v
    Cᵢ(u) = Hᵢ(u,Gᵢ)                    J[u] = λa.C₀(u)
    F = λx.J[Δx].

All binders are fresh at insertion. In particular f and g installed in H and G have just their local a free. E,D are normal templates in the single free parameter t. A **raw entry** at address i is either E(tᵢ) or D(tᵢ), with no work in the resulting term. The arms of a join at (p,q) take at most p,q parallel β rounds respectively to one common reduct. One round develops a selection of initial redexes, children first. Idling is allowed.

Take integers r ≥ 1 and c ≥ 0. When c is positive assume that every raw entry which is convertible to Δx for a closed fixed x admits a reduction to

    ⟨J[u],v⟩   or   ⟨v,J[u]⟩                                               (1)

for some u,v. There is no bound on this reduction. One literal layer on one side of a padded output suffices. At c = 0 no assumption at all on the outputs is needed.

Start a walk at a raw entry W by joining W with ⟨u,v⟩ at (p₀,q₀) and choosing **one** of u,v. From a current term y, a step joins

    y    with    J[⟨u,v⟩]                at (pⱼ,qⱼ),    j ≥ 1,              (2)

and goes to either u or v. Both children may change at every step. They are arbitrary closed terms. Count steps *after* the initial choice. Write Pₙ,Qₙ for the respective sums, **including** the initial comparison. In particular a literal pair W allows both initial choices for free.

Choose positive integer weights a₁,a₂. The **prefix condition** at address i for a walk with n steps is

    a₁(Qⱼ−cj) + a₂(Pⱼ−rj) < a₁(i+3)        for 1 ≤ j ≤ n.                 (3)

There is no condition at j=0. For one-sided versions we also allow either of the weights to be zero, keeping the other positive. When a₁=0 use Pⱼ < rj.

**Theorem.** At a finite fixed count there is a raw W at some i, convertible to Δx for a closed fixed x, and there are constants A,B ≥ 0 such that **every** nonempty finite walk from this W meeting (3) satisfies

    Pₙ ≥ rn − A,                    Qₙ ≥ c(n−1) − B.                       (4)

This is simultaneous for all the initial choices, paths and lengths. W,A,B may depend on the parameters. With both weights positive, (3) and (4) bound Pₙ−rn and Qₙ−cn both above and below, independently of the walk. With a₁=0 the test has **no upper restriction on Q at all**.

Equivalently for use as an obstruction, fix any one choice of parameters. If at each possible W either deficit is arbitrarily large over the permitted walks (the choice can depend on W), a closed term injects all closed classes into the fixed set. There need not be one infinite walk. A fixed input is required only in the eligibility of W, never in (2).

## 2. A delay with an advancing tail

A front at index i and a back at that index give

    Hᵢ(u,v) →* Hᵢ(E(tᵢ),Cᵢ₊₁(u) v),           Gᵢ →* Cᵢ₊₁(D(tᵢ)) Gᵢ.

The width of a finished field is the number of immediate children of its root, counted on the tail spine. In particular a literal J has width zero. A new root front adds one first child, a back at the root one last child. Work within an immediate child cannot remove it. The root's old wrapper a u survives, possibly moving deeper.

Use a last tag τ(z) = λp.p I z and e = t K. For a free t put

    Bₑ = (e f) f g t₁ (a ((e (λj.D(j))) o)) ((e g) f g t₁)
    Φₜ(k) = λa.Bₑ (Bₑ (… (Bₑ (k a)) …))               with 2c copies of Bₑ
    L = λa.G₀.

Each B uses the local a of this Φ. At t = τ(z) the guards e reduce to I, so Bₑ reduces to the *operator of a new child* C₁(D(o)). The open expression Φₜ(k) is normal at free k,t. For c=0 its body is just k a.

At offset j take k to be any reduct of a j-fold iteration of Φ on L. At each iteration use τ of an arbitrary closed term, independently. Then k =β L by 2c back expansions per iteration, since G₀ is always available at the end. At fresh a every reduction of k a to a finished tail has at least 2cj children. To see this prepend the reduction giving k and take the outer supplies first. At each of the indicated child applications its operator has no abstraction reduct. Indeed it reduces to a stage, whose head repeats five-step blocks and never exposes a binder. The application is permanent, cannot meet G₀ (whose immediate operator has an abstraction reduct) and forces one child before we descend into the rest. This proof applies even if work in k under its binder preceded the supply.

Write I^[m] in an argument list for m separate arguments. Use

    N = λu₁…uᵣ₋₁ d k t a.
          (t K f) f g o (a Δ(d I^[r−1] d (Φₜ(k)) t)) (k a)
    R(k,z) = N I^[r−1] N k τ(z).

N is closed normal, including at r=1. It is important to use a fresh a *inside* Φ. Supplying through t and clearing the root guard gives

    λa.H₀(ΔR(Φ_{τ(z)}(k),z), k a).                                       (5)

Since k and the updated argument both equal L, all R(k,z) at this tag represent R(L,z), a closed fixed point of F. No use of η is needed. The initial L appears applied to a. At fixed z the various choices in k are permitted even though the first argument of an arbitrary λ-term need not be ignored.

## 3. Reading the actual endpoint

Suppose J[Y] and R(k,z) at offset j join at (b,d). Then b ≥ cj and d ≥ r. There is a call R′ at j+1 with tag β-equal to z such that one of the following joins holds.

* Y with ΔR′ at (b,d−r).
* A raw entry at some address i with ΔR′ at (b−i−3,d−r).

For the width claim advance J[Y] to a finished field of width 2b using b waves. Each takes one complete front block at every existing stage and one back block at every existing terminal, also developing the old payloads. Each extends one parallel full development, as the indices and installed generators are normal. By [the parallel triangle](../formal/FrontierResearch/FastestPoint/Development.lean) and projection, the resulting field is a reduct of the common endpoint and hence also of R(k,z). Read the head to the field binder and on to the first unguarded stage. A finished stage has five operands, and earlier guard stops have more. The original k a must supply a suffix of the finished tail, since every root front prepends a child. Section 2 gives 2b ≥ 2cj. The same lower bound on b holds for any U →* J[Y] joining R(k,z) at (b,d). Project the b-round arm over this advance of U, allowing arbitrary additional cost on the R arm **for the width bound only**.

Now return to the original common endpoint. It is a binder. Before d in the definition of N is supplied, the only possible steps besides the r successive head steps are in k or z. Thus the supply of d uses up at least r groups. At the end of that group the two inputs can have advanced to k′,z′. The k and t supplies can be moved in front of the remaining work by parallel substitution without enlarging its budget. The recursive pair then starts with two identical copies of R(Φ_{τ(z′)}(k′),z′). Later reductions in the copies may differ. This is the R′ used above.

Under a, until the guard τ(z′) K gives I and that I is supplied with f, the head binder has more than five arguments. The stops of the opposing stage have at most five, including after work underneath the head binder. Thus the guard steps must be taken and can be moved first with no further saving needed. As in [Marker pairs §4](marker-pairs.md#necessity-including-unfinished-heads), move each head contraction first by retaining the numbered parallel groups, substituting in the preceding groups and dropping just that contraction from its own group. The two paths need not finish the blocks at the endpoint.

Follow **only the old right wrapper**. At matching stage stops with at least two supplies left read the two last operands independently. With the last binder waiting, compare its body at a fresh tail name and the supplied tails separately. Inside that body the old wrapper is already inside the new first child. In either case whole front blocks above it send it to a first child with its own literal G terminal. Every time a child on this route is against a terminal on the left, the latter must finish its back block, since before that its immediate operator still has an abstraction reduct. The two applications of children to tails compare in their disjoint parts. In particular the special tail k′ a on the right is **never needed** to find this old wrapper. At the root it is after all the children through which the wrapper can have moved. Below the root the ordinary comparison applies. These are the proper-subterm descents of [Ordered links §2](ordered-links.md#2-actual-joins-including-unfinished-reductions).

The left input thus supplies Y or a raw entry in a subjoin at the original endpoint. For a raw at i use the left token availability bound in [Marker pairs §4](marker-pairs.md#4-paying-for-actual-β-paths). Briefly a front or back requires its first three supplies to install the numerical argument. A descendant address increases the earliest first supply by at least one group. The ordered projection keeps these groups empty in the raw term, even if the last tail binder was still waiting. The estimate uses only the literal left generators, and no steps on the special right tail. This gives the stated prices.

## 4. Minimum and proof of the theorem

Consider every join at (b,d) of a raw W of address i with ΔR(k,z) at offset j. Vary all the data, including z. Take a minimum of

    a₁(b−cj+i+3) + a₂ d.                                                  (6)

If the set is nonempty this is a minimum of natural numbers. Indeed W represents a diagonal of a fixed point. When c>0 use (1), projecting the b rounds over the advance and reading the indicated component at its literal field. Section 3 gives b ≥ cj. For c=0 the statement is immediate.

Fix a minimizer. Write B=b−cj, A=d. A walk initially joins W with a pair, so by the parallel rectangle that pair joins ΔR(k,z) at (b+q₀,d+p₀). The price added to one side comes from the *opposite* arm of the new comparison. Both components separately have this bound against R(k,z). This accounts for decoding even if W is far from a literal pair. Requiring W itself to contain J literally could fail already because f contains the printer.

After m steps we maintain for the chosen child a comparison with a call at offset j+m at

    b+Qₘ,               d+Pₘ−rm.                                        (7)

At step m+1 apply the rectangle once more and use §3 at the literal J layer. The fresh alternative at any address h would give another candidate in (6), with price at most

    a₁(b + Qₘ₊₁ − c(j+m+1)) + a₂(d + Pₘ₊₁ − r(m+1)).

The charge h+3 canceled. By (3) this is strictly below the minimum. So the old choice gives (7) for **either** child. All these deductions are for actual joins. A negative remaining budget would already be impossible. Nonnegativity of the second budget gives the first inequality of (4). The width bound of §3 **before** stripping step n gives b+Qₙ ≥ c(j+n−1), the second inequality.

### If there is no candidate

In this case z ↦ R(L,z) is injective on closed β-classes. If two inequivalent tags give equal answers take a smallest common reduct over their spellings, offsets and permitted first arguments. Before the field binder the last operand τ stays in place up to reduction, so a common application equates the tags. At a binder factor through the head supplies on both sides, marking the old wrappers with their two recursive calls. Each such wrapper has a surviving copy even at an unfinished endpoint. Replace its payload by a fresh variable. Exterior reductions replay since a is free. Loss of the variable would give a variable-free reduct of a spelling of the literal field with that variable, impossible by confluence and the persistent old wrapper in every finished completion.

A coincidence of the two old wrappers gives a strictly smaller join at their first components, impossible. Otherwise the marked wrappers are disjoint as their operands are closed. They stay disjoint on a common finished continuation. On reading each arm, every additional slot is β-convertible to a raw entry, including the initially prepared children. To see this for a reduced tail parameter, prepend its reductions from the literal iterates and take the k supplies and guards first. Its guarded payload can still be waiting, but equals D(o) in β. The other slots come from ordinary blocks. This weaker comparison is enough here by confluence. The left raw entries charged in §3 come only from ordinary blocks. At a finished field the surviving marks are in slots by the same reading with a free payload. Thus a surviving right mark would give a raw entry agreeing with a diagonal of a call. This contradicts emptiness. The argument also proves the injection when the test fails on every eligible entry, since a nonempty minimization then contradicts (4).

## 5. Applications and limits of the rates

One can use a **different** comparison at every step. Suppose every eligible print is a literal pair, and from some component of each such pair there is an infinite walk with

    pⱼ + qⱼ ≤ M                       at every step,

for the same M. Use c=0, r=M+1 and both weights one. There is a closed injection. More generally the prefix allowance in (3) permits a large price later when paid for by earlier savings. There is no requirement to return to a previous term. If only the pⱼ are uniformly bounded, use a₁=0 and r larger than the bound. This works with completely arbitrary qⱼ. Dually with (1) available, use a₂=0 and c above a uniform bound for the qⱼ, with completely arbitrary pⱼ. In the latter case even the forward path to (1) is free in the initial comparison. For instance a reduction W →* ⟨Fⁿ[x],v⟩ (writing F layers literally) gives q₀=0 and n zero-price steps towards x.

The joint condition with r,c positive gives more information at a **single** entry. For an infinite walk within (3), both positive weights force

    Pₙ = rn + O(1),                   Qₙ = cn + O(1).

In particular one cannot keep exchanging a steady deficit in one direction for a surplus in the other, even at a constant combined price. Choosing different parameters to inspect another schedule need not return the same entry.

There is a direct illustration of why repeated finite reverse prices matter. Take the list with both entries constantly M = ⟨I,I⟩, and set

    L₀ = λa.G₀                         Φ(k) = λa.C₁(M) (k a)
    T = λd k a.H₀(Δ(d d (Φ(k))), k a)
    Y = T T L₀.

This is an example **input** to compare, without a claim that it is a minimizing component. It joins J[ΔY] at bounded prices. On the left take the two head steps and reduce Φ(L₀) in both new calls to L₁ = λa.C₁(M) G₀, also reducing L₀ a to G₀. On the right bring L₀ inside the old calls to L₁ by a single three-step back. This is a join at (3,3). It can be repeated, with total cost on the reverse arm growing by three each time.

In contrast, in a comparison of Y with n literal J layers along **any one path** (arbitrary siblings and final tail), the reverse budget is at least (n−1)/2. At depth j the old continuation on the Y side has at least j compulsory children by §2 with one prepended child. Its pair cannot hit M since the next call is a spelling of a field and cannot be I. Hence the old pair must match at each of the n layers. Read this in a finished endpoint obtained by advancing the literal path by the number of waves of the reverse budget, so each of these layers has gained at most twice that many immediate children. Supply the waves in the other payloads as full developments. The prescribed path survives, and the direction from Y has no price cap for this count. At j=n−1 we obtain the bound. Thus requiring one bounded reverse allowance, even with free choice of the last tail, can miss a walk with small prices at each step.

**An upper bound control.** Use front entries reducing to Δ(J[Δx]) for every certified closed fixed input x, defaulting to a chosen fixed S, and backs reducing to Δ(J[ΔS]). Such normal programs at the free Scott index are obtained by [effective installation](certified-histories.md#1-install-a-reader-at-each-address), checking finite proofs on the installed syntax. At address i one front against one back after i equal forwardings identifies the J outputs on the two entries, so F x = F S by the supplied fixedness proofs. All solutions equal S. Thus the theorem can force obstructions at *arbitrarily high rates in one actual class*. It would be invalid to transfer (4) freely across β-conversion. In particular, a proof of equality to a quickly returning term can use up the entire allowance before the first step.

## 6. Simultaneous late exits with one unfiltered seed

Return here to the [tagged syntax](meeting-prefix.md#1-a-tag-with-a-known-origin), separate from the Scott prices. Use that Bₑ, f, g, D with one change to the operator. Write

    F[x] = B_D[Δx],       A = λl v.F[l l v],       S = A A I,
    P = D D Q.

Q is the same normal Church tree of the tested SKI program, now compiling λe x.Bₑ[Δx]. Thus S →² F[S] and the prescribed opening of P gives F[P] with two identical copies. Powers below are literal. At a field choose one wrapper with a pair in it, **then require both components** at the next level. A full display ends at literal P on all branches. Its height is the greatest number of fields on a branch. One can pad leaves by the openings of P. A ray display requires just one branch, with free choice of the bit at each pair.

Fix integers c₀,c₁ ≥ 2 and e₀,e₁ ≥ 0. Write c = min cᵢ, C = max cᵢ, e = max eᵢ. Choose n ≥ 1 with (c−1)n>6 and put R=cn+e. The **computation** returning R can be deferred. Let Z(y) give the stream starting with y and continuing with Z(F[y]). For example use

    b = λl y.⟨y,l l (F[y])⟩,           Z(y) = b b y,
    z = Z(P),                           J₀(y) = ⟨P,y⟩.

Write Wₛ for the first s cells exposed at z with entries P through F^(s−1)[P] and tail Z(Fˢ[P]). Both Wₛ and J₀ᵈ(Wₛ) reach Wₛ₊d. Unroll the tail d times in the former. In the latter advance each inserted P to its required index and each old entry and the final argument by d. Where powers duplicate the input, advance **all** its copies. These are also the residual advances from making the change before unrolling on the old stream. None need the computation of R.

Use the [deferred reader](first-split.md#1-a-shift-of-two-stream-cells) with a final first projection pending. It takes exactly m second projections on y before selecting entry m, counting from zero. Define

    Yᵢ(y) = F^(20+eᵢ)[read_{R−eᵢ}(y)].

Let C₀(u,v) denote the tagged field with one front performed, with root pair u and first child's pair v. Use a literal self-application

    T(y) = H H y
    H = λh y.C₀(⟨Y₀(y),Y₁(y)⟩,
               ⟨h h (J₀^c₀(y)), h h (J₀^c₁(y))⟩).

Here exponents c₀,c₁ count copies of J₀. There are no implicit projections on y in the two continuations.

**Installation.** Give each front and back a raw pair. Each component starts with ten literal F fields at free generator variables followed by M(t) I, as in [Nested cuts §5](nested-cuts.md#5-a-computable-test-for-the-threshold). Require M(t) to normalize to λi.Ŷ with Y the selected padded term and every application in the hat guarded by i. Use one unfiltered front at zero with input Fᴿ[P] and padding 10. Its components must also reach Y₀(z), Y₁(z) before computing R.

In component j let the program emit under i the guarded 10+eⱼ further fields on the deferred read of the stream, as in [First split §2](first-split.md#2-reading-after-the-last-identity). Use guarded P and field templates in the stream, leaving its pairing, register and reading operations unguarded. Run the reader first to obtain exactly the guarded 10+R fields on guarded P. Instead fire i at I first and clear the guards, keeping the reader intact. With the ten outer fields this gives precisely Yⱼ(z). This is a syntactic construction, using program recursion to obtain the installed data without executing the reader. It works with duplicate occurrences under every field template.

These reductions give an actual fixedness comparison for T(z). From F[T(z)] take one front and these reductions. In child component i advance z to W_{cᵢ}. From T(z) take its two head steps and advance J₀^cᵢ(z) to W_{cᵢ} there. The endpoints agree. Repetitions can always use Wₛ with s the accumulated advance. The early old inputs T(J₀ˢ(z)) all fail the root test for P. At their only two-operand stop the last argument has a pair reduct, impossible for Q. This supplies arbitrarily many levels of specified continuations without evaluating R, including for both copies at once.

One can include T(z) itself on front 1 after this comparison, with padding at least R+11. Take all remaining components on both sides to be S with padding at least 10. The usual link against a default back gives equality to S for the printed fixed inputs. In particular P=S here, by the intentionally unfiltered front. The example needs no full-count claim.

### Why every minimum requires late exits

Let h be the minimum ray depth from any component of any raw pair, including the actual successor indices. Then

    R+15 ≤ h ≤ R+20.                                                     (8)

For the upper bound use the seed. Here are details of the [normalization estimate](nested-cuts.md#3-the-terminal-in-a-normalization) needed for the lower bound. A minimum must keep the first ten literal layers since choosing any new pair would cost at least h+1. Normalize M in M I. This costs at most three extra ray choices as in the [tagged terminal calculation](meeting-prefix.md#1-a-tag-with-a-known-origin). The only marked self-application D D is replaced after firing by a single new D D **before** decoding the body that duplicates it. The blocking test on the two normal halves is unchanged. If j ≤ 3 is the first blocked generation in the boxed normalization, cutting it at a fresh variable gives j field openings, now with the variable call at every old leaf. Restoring D D gives a ray of length j along any of them. With no blockage a cut beyond the entire finite normalization still leaves an old leaf with the variable, ruling out disappearance of all marks by confluence. Along the exterior of a ray only one component of a rigid pair is retained, so the same box projection works. The two rounds decoding the guarded normal form cost at most two further choices by the parallel rectangle and one canonical opening per round. Either copy can be followed in a canonical opening. Thus the padded output has ray depth at most h−5. In the literal powers every chosen slot must again be old. S has ray depth h+1, since its last argument I excludes a hit before the field and one may select any print there. The seed gives at least R+10 literal steps in the padded output, and the padding for T alone exceeds this. This proves (8).

At a word w of continuations, write k for its length and s for the sum of the cᵢ along it. If the next choice takes the specified front, the least height of that released subtree plus the preceding k fields, without fresh departures, is

    k + 21 + max(e, R−s).                                                  (9)

Other branches may have greater height. In component i the reader at J₀ˢ(z) supplies F^max(0,R−eᵢ−s)[P]. Its earlier stops have final operand the first projection or a term with a pair reduct, excluding Q. This is the [head calculation](first-split.md#5-depths-and-the-actual-first-split), here unrolling a single cell at a time. Factoring a display to its first binder therefore forces these literal fields unless it already reached the terminal at the selected entry. The maximum takes both components. For continuation steps use the two head steps of T first, retaining the actual front and continuation until their wrappers are selected. Additional fronts or backs can only add fresh slots.

Taking exactly n continuations on **every** branch gives height n+21+e. A fresh departure anywhere in a display of that height or less would cost at least 1+h, impossible by (8) and the choice of n. The branch always choosing a slowest advance c now forces height at least n+21+e by (9). In fact every first release of any minimum display satisfies

    ⌈(c−1)n/(C−1)⌉ ≤ k ≤ n.

For the upper bound use the e term in (9). For the lower use s≤Ck. In particular equal advances force k=n on all branches. Unequal advances do not justify that last conclusion.

Consider a proposed total computable bound given the installed syntax, T(z) and its fixedness comparison, excluding the decoded seed and its proof since that syntax itself reveals R. We can exceed the bound by choosing n after constructing these data. Use [the program order of First split §4](first-split.md#4-the-entire-local-certificate-before-the-depth-is-chosen). From the index for computing n write the reader and the installed terms. The seed's intermediate expression and the two paths for T(z) need no computation of n. Let that index compute the bound on these data and return n making the lower bound exceed it. All other programs needing n, including the optional second front, can now run. This argument concerns a bound total on finite data. It does not refute termination under an additional promise excluding the unfiltered seed.

## 7. Remaining implication

The single ray test, unequal offsets, full binary continuations, a fixed total reverse allowance and changing both comparison costs address different parts of the obstruction. The combined rates constrain *both* components at one entry. Even very many copies cannot justify filtering a seed by checking just a bounded number of its continuations. For the original problem the decisive question is whether **another class outside the prints** lets one derive a walk violating (4) at every eligible entry, including those with unbounded proof costs. The singleton control prevents using only the equality of all the approved classes. No general transfer from a nonprinted solution to those walks has been proved.
