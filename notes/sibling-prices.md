# What must be saved at a different wrapper?

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864129998) · [Stationary calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864158114) · [Persistence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864229511) · [Checks](../reviews/sibling-prices.md)

In the tagged one-list proposal, suppose every approving comparison keeps the prices at its **other** wrappers below its own serial guard. Then **there are countably infinitely many closed fixed classes**. We remove the entire rate condition on the old path from [Repeated residuals, (10)](repeated-residuals.md#5-fixed-terms-with-an-advancing-datum), assuming only finitely many approvals below any fixed guard bound. And we can use a saving instead of the price of reaching the other wrapper.

The proof gives a necessary condition for the unrestricted proposal too. Take one of the stationary calls below with **any closed tag**. One fixed approval must save at least its whole guard on displays at all sufficiently large data indices, using the other wrappers in the actual repeated comparisons. Every finite part of this tail is covered by a **single** other wrapper at each sufficiently late repetition. This conclusion holds even if the unrestricted proposal has just one class. It does not say the same about the protected P.

These are ordinary arguments for pure β, including divergent terms. The unrestricted spectrum question [Q001](../research/problem.md) remains **open**.

## 1. Terms and prices

Use [Repeated residuals §§1–4](repeated-residuals.md#1-setting) including the notation, prepared guard and guarded default there. Recall

    B[x] = λa.a D₀ (f f g a t₀ (a x) (g f g a t₀)),              F = λx.B[x].

A raw print has ten literal B fields, then M I. The operator M can be prepared to (λv₁ … v_H.I) I … I A, with H positive and A a normal guarded code. The fired code decodes to Bᴺ[x]. The back and failed fronts use x=S with S →* B[S]. Each successful front i uses a closed xᵢ with its chosen comparison

    aᵢ : xᵢ →* Eᵢ[U] ←* B[xᵢ] : cᵢ,                 bᵢ : xᵢ →* U.

In particular the old restriction of cᵢ is bᵢ. Opposite front and back expansions identify every xᵢ with S, and all raw prints are β-equal to S. We assume this [link argument](meeting-prefix.md#2-finite-data-and-repeated-choices) throughout, with no assumption that every negative trial has been installed. Require only the following extra condition on successful guards.

    {i successful | Hᵢ ≤ n} is finite for every n.                           (1)

For instance use Hᵢ ≥ i+1 as in [Carried activations](carried-activations.md#6-bounding-only-the-excess-at-selected-visits).

Use the height price of [Repeated residuals §2](repeated-residuals.md#2-a-price-carried-by-actual-residuals) from zero, permitting every step certified free by the semantic condition there. At a contraction carry the binder height plus its charge to both the result and inserted operand roots by maxima. Also carry the application value to the result and each variable value to its inserted root. Count the maximum ever seen. Projecting over any fixed reduction never increases price, concatenation costs at most the sum, and firing a decoder lets us subtract H when continuing from its prescribed output. A minimum price below is infinity in the absence of a path. No computation of those minima is assumed.

Put

    e₀ = id at xᵢ,               eₖ₊₁ = bᵢ followed by (eₖ/aᵢ)|U.

At each k use the bare exterior waves on Eᵢ for this first projection as [specified there](repeated-residuals.md#4-what-can-be-tested-on-a-single-comparison). Denote by Wᵢₖ the finite collection of **all other payloads** at that endpoint, before any additional path is projected. This includes fresh births in those waves. Fix these choices once. Use the same order inside each residual group, retaining empty groups and a nondecreasing number of bare waves as k increases, for example one per projected group. Different k or different appearances in Wᵢₖ can give the same term. The multiset can be empty.

## 2. A family of stationary targets

Recall p(r) = ⟨I,r⟩ with ⟨s,r⟩ = λc.c s r, Ω = (λu.u u)(λu.u u) and

    Λ = λl w.⟨w I,l l (λz.w (λx.z) I)⟩,       d = Λ Λ I,      d →* p(d).

Take the calls of [Repeated residuals §§5–6](repeated-residuals.md#5-fixed-terms-with-an-advancing-datum) with L=0. For each closed t put

    D = λy r v h a.a D₀ (v f f g a t₀ (a (y y r v h)) (v g f g a t₀)),
    Aₘ(t) = D D pᵐ(d) I (Ω t).

All these calls are fixed, since Aₘ(t) →* B[Aₘ(t)]. For fixed t the indices give **one** β-class. A terminal at m may have any r reached from pᵐ(d) and any t′ reached from t in place of pᵐ(d) and t. A display reaches a finite path of chosen wrappers in finished fields ending at such a terminal. Continue it along the old choices there.

We need two properties of [the offset argument](repeated-residuals.md#6-comparing-finite-displays-at-a-common-route).

1. From any reduct of a literal display endpoint one can finish at the same index for free. In particular this holds after any work in the terminal's data.
2. Given one fixed path from x to such a display at m₀, every other path from x to a display on the **same infinite route** ending at m has price at least m−c for a fixed finite c.

Indeed the opening of D D has the same four head steps and two identity guards, keeps the datum unchanged and recreates one D D. Removing the pᴸ prefix leaves the normality and all the head stops unchanged. In the common comparison the additional pair counts are both zero. Thus (13) there simply reads the reduction of the unchanged datum, and (14) uses offsets m₀ and m regardless of depth. Both properties follow without the positive-rate hypothesis used in the previous injection theorem.

Write Σ for S together with all raw prints at all the permitted index spellings. For a fixed t define

    uₘ(V) = minimum price from V to a display at m,
    gₘ    = minimum of uₘ(V) over V in Σ.

These are prices of reaching endpoints, allowing all display depths. For a term W let dΣ(W) be the least price on the Σ side of a join with W, without restriction on the path out of W. Then

    gₘ ≤ dΣ(W) + uₘ(W).                                                     (2)

For finite witnesses project the display out of W over the path from W in the join. Complete for free by property 1 and prepend the paid path to the join. The raw in this argument may have a completely different address from the birth of W.

## 3. A bounded-price alternative

**Lemma.** Fix t and n. For all but finitely many indices m satisfying gₘ ≤ n, there exist i,k and W in Wᵢₖ with

    Hᵢ ≤ gₘ,                   uₘ(W) + Hᵢ ≤ gₘ.                             (3)

Consequently dΣ(W) ≥ Hᵢ there. An actual path to W priced from its birth must cost at least Hᵢ as well.

**Proof.** For a given such m minimize price from Σ, then depth, keeping m fixed. The [minimum argument](repeated-residuals.md#7-why-the-restriction-leaves-an-injection) through its (15) uses no bound on eₖ or on other wrappers. At S a descent lowers depth. In the first ten fields a fresh choice would do the same. The last I cannot itself become Ω t′ even at a terminal, so firing is mandatory. Debit H. The rest cannot go through S or a new raw by price minimality. We have a successful i and a display from xᵢ of price at most gₘ−Hᵢ.

Now use [the two successive projections](repeated-residuals.md#iterating-on-the-one-proof) of (16) there. The first is the fixed one giving Wᵢₖ. While following the indicated choices the remaining suffix costs at most gₘ−Hᵢ, with the initial eₖ kept literally. At a first different choice a birth in the second waves would give a price strictly below gₘ from a raw. At any other different choice the suffix gives a display at m from W in Wᵢₖ at price at most gₘ−Hᵢ, as required. All free completions and descents keep m because the calls are stationary.

It remains to count indices where the indicated choices continue forever. For fixed i they give the same infinite route at xᵢ. This follows by induction on finite truncations from aᵢ, the indicated wrapper and bᵢ, with the actual labelled squares. If there is any such display at this i, fix one as the first path of property 2. Every other such path chosen in the minimization has price at most n. Thus only finitely many m can use that i forever. Now apply (1). This proves (3), and (2) gives the consequence.

In particular, if (3) can happen for only finitely many m at each fixed t,n, then gₘ tends to infinity at each tag. The next argument explains why already this divergence would rule out a finite count.

### One approval suffices when the prices are bounded

The permitted terminal spellings at m+1 are a subset of those at m, since pᵐ(d) →* pᵐ⁺¹(d). Thus uₘ(V) and gₘ are nondecreasing in m. If gₘ is bounded it is eventually a finite constant g*, say from m₀ onwards. By (1) and (3) one fixed i supplies (3) for unboundedly many m. At any m ≥ m₀ take the witness for such a later index. It serves at m as well, since the right side is unchanged. In fact it serves **simultaneously** at every index from m₀ to m.

For each m this conclusion holds at **every sufficiently large k** for the same i. To see persistence, eₖ is a prefix of eₖ₊₁ group by group, by induction in their defining squares. This is preserved on projecting over aᵢ. Factor the longer projection at the end of that prefix. Its projection through the initial waves gives exactly the earlier payload paths. Further bare waves carry these old payloads once, by [the exterior induction](repeated-residuals.md#3-two-ways-to-finish-a-field). The rest of the longer projection may reduce them further. In particular each earlier W at a different wrapper has a reduct W′ at a different wrapper in every later collection. Projecting its displays over that reduction and using property 1 gives uₘ(W′) ≤ uₘ(W). This proves persistence.

There is no interchange of the two unbounded quantifiers. If some bounded set of repetitions supplies (3) at unboundedly many indices, then even one W works for the whole constant tail by finiteness. Otherwise the first qualifying repetition for an index tends to infinity. In that case, for any finite list of early repetitions a sufficiently large index is unaffordable at every wrapper in them and becomes affordable later, with allowance g*−Hᵢ.

## 4. Exposing all indices alongside a single call

For a fixed tag t suppose A₀(t) =β S. Then all Aₘ(t) equal S. Take the field C[w,x] obtained by opening one front at the root of B[x], with w in place of the new print. In literal syntax, using the normalized successor t₁,

    G(a,j) = g f g a tⱼ,
    C[w,x] = λa.a D₀ (f f g a t₀ (a w)
                ((f f g a t₁ (a x) (G(a,1))) (G(a,0)))).

For w =β S this is β-equal to B[x]. Make Cᵛ by guarding each of its two f f and two g f heads with v, leaving both holes untouched. With free v this exterior is normal. The following driver Z is closed normal, with bound variables renamed apart.

    Z = λy r v b h.Cᵛ[v D D r v b, y y p(r) v b h],
    Zⱼ(u) = Z Z pʲ(d) I (Ω t) (Ω u).

The parameter u is any closed term. We have the literal openings

    Zⱼ(u) →* C[Aⱼ(t), Zⱼ₊₁(u)].                                          (4)

Use five head steps and the five identity guards, including I D. These steps are free. The first operand Z is normal and distinct from I. The next operand pʲ(d) cannot normalize to I. At the operand I the operator still has binders v,b,h,a with rigid head a taking two arguments. The last two operands are zeros. The identity guards have operator I. Also Zⱼ(u) =β Zⱼ₊₁(u) by d →* p(d). Thus (4) proves fixedness of all these calls.

**Uniform price.** If Z₀(u) =β S for even one u, then supₘ gₘ is finite. Take a single join

    S →* W ←* Z₀(u)

with price n on the first side. From Z₀(u) use (4) through j=m. Choose the recursive position for the first m fields and then the other position. This is a display at m from Z₀(u) of price zero. Project it over the fixed path to W and apply property 1 at the literal display endpoint. It follows that gₘ ≤ n for **every** m. No joint choice of infinitely many reductions or uniform bound on the number of free steps is required.

### What if the calls do not belong to S?

For each of the two families, if the calls with inputs u and u′ are equal and outside S then u =β u′. For the stationary family here let u vary as the tag in A₀(u). For the advancing family hold t fixed with A₀(t) =β S and vary the last argument in Z₀(u).

Here are details for both. Every finished reading of a call's first field has one distinguished wrapper with the old call's class and all other payloads in S. For A this is the literal B opening and [finished reading](repeated-residuals.md#3-two-ways-to-finish-a-field). For Z use the five forced head steps followed by the four exterior identity guards. At each stage the guard is necessary for its six-argument stop. At a terminal it is necessary for the four-argument stop or for making a nonempty tail. The sibling I D need not have fired. Even pending, its payload represents Aⱼ(t), hence S. New payloads represent S as well. These readings hold also in the presence of earlier work in the datum and tags, by weak head factorization. The distinguished call at the next position is reached from the prescribed one, with its own last argument Ω u.

From a join continue on the first side to a finite chain of distinguished wrappers ending in an unopened call with possibly reduced data and tags. For A this is property 1. For Z use the same finite completion. Mark the closed Z Z and its one recursive successor under the remaining binders. It is the only such successor designated by (4). Ignore all computations inside the sibling. A unit with normal halves stays whole until firing. If the first activation was used, project over the rest of (4), then complete the outer field by the bare waves. On the old wrapper the maximum remaining activated generation has fallen, as in [the terminal argument](repeated-residuals.md#finishing-at-zero-cost). Without a firing the call still has its full argument list. This proves existence of the stated finite continuation.

Read this finite endpoint from the other side. A first difference of wrappers would compare a call outside S with a payload in S. Thus at every field the two distinguished choices agree. At the terminal an application still having all four arguments of D, or all five of Z, is reached only before the respective self-application has fired. The other pre-field head stops have fewer operands and a binder at the head. Internal work in the last operand of either side preserves Ω and works inside the argument. Thus u and u′ have a common reduct, proving the assertion.

## 5. Consequences

First test whether any t has A₀(t) =β S. If so fix one such t for the last two cases.

1. No A₀(t) represents S. Then t ↦ A₀(t) is a closed definable injection into the fixed classes.
2. Some A₀(t) represents S and no Z₀(u) with this parameter represents S. Then u ↦ Z₀(u) is such an injection.
3. For this t some Z₀(u) represents S. Then a **single finite bound** n covers every gₘ, and one i with Hᵢ ≤ n supplies (3) with the persistence of §3.

In particular if each i has dΣ(W) < Hᵢ for every k and W in Wᵢₖ, the third case is impossible. The fixed count is countably infinite, including for a scheme merely requiring the actual prices Rᵢ(k) < Hᵢ of Repeated residuals. We used **no rate or bound on eₖ**. Even when bounding just savings, it suffices that for every t,n and each of the finitely many i with Hᵢ ≤ n, only finitely many m with gₘ ≤ n permit (3) using that i. By persistence it is enough to check arbitrarily late repetitions for failure at **one** index on each possible constant tail, independently for each i. In particular a strict price bound at the other wrappers along an infinite subsequence per i suffices.

Conversely, for a finite count the third conclusion must hold at **every** closed t. By the [finite range theorem](../sources/README.md), t ↦ A₀(t) must be constant on closed arguments, since it is closed definable and all outputs are fixed. It has to be S by the last part of §4, using two distinct normal tags. For each t the same argument applies to u ↦ Z₀(u). Thus even one tag where gₘ is unbounded implies infinitely many classes, without needing an injection in that version.

The unrestricted proposal gives the conclusion for every closed t independently of using the range theorem. Each A₀(t) has its direct opening with empty b and negative tests since its last operand Ω t cannot reach the protected normal argument Q. Thus A₀(t) =β S by approval. For each Z₀(u) take (4) as its exposure and advance the datum once on b. Join the extra front with A₀(t) by their equality to S. This only needs more work inside that sibling on the two arms. The repeated squares keep the distinguished wrapper. At every early input the pending register and its substitutions leave the last Ω u in place until the field binder. All negative tests can therefore be supplied. This gives Z₀(u) =β S too.

**Limit of the obstruction.** In (3) a single earlier activated payload could account for infinitely many different m, even at one k. Indeed (4) already gives all the stationary displays from one call. There is no assertion that progressively larger program addresses have fired. For separation, the issue left is whether one can control the saving **just to P** while retaining the forced savings to the stationary calls. The latter have one price for every index although all represent the same β-class. Confusing a price to a chosen spelling with a price to a class would lose this distinction.
