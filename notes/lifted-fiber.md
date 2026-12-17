# A single projected point and a gap in reverse rates

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7804903070) · [First failure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7805122961) · [Register](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7805468208) · [Independent periods](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7805560883) · [Checks](../reviews/lifted-fiber.md)

Can a projection reduce the upper bound to counting just the points above one fixed class? Yes. Even collapsing **every literal forward return** in that fiber leaves infinitely many more classes in the construction below. In particular this fails as an example with just two fixed points. [TLCA 25](../research/problem.md) remains open.

## 1. What survives

All classes are for pure β on finite closed terms, including divergent terms. Use the [directed price](join-cost.md#1-what-changes-when-we-apply-f) d(X,Y), the least number of parallel β rounds from X to a common reduct with Y, with no limit on the other path. Write H[x] for literal insertion in a template, H for its abstraction. At a periodic class define the **reverse rate**

    ρ⁻(q) = inf d(Hⁿ[q],q)/n      over positive returns n.

This is the limit through the returns. The triangle inequality and contexts give subadditivity. Changing q or the template by β adds at most a constant in each direction, since a comparison of open templates can be made simultaneously in every layer by parallel substitution. The rate is constant on each cycle by applying H and going around the cycle. See [the two rates](moving-phase.md#1-two-schedules).

For any rational B > 0 and integer G ≥ B we construct closed R,H and classes P,A as follows.

* R² = R and RH = HR on closed inputs. Every H-periodic class projects to P, the **only** periodic class of H on the image of R.
* P and A are different H-fixed points, with reverse rates 0 and G. Every H-periodic class of reverse rate **strictly below B** is P. Thus in particular any positive literal unfolding q →* Hⁿ[q] gives P, even on a different representative or with a β-equivalent open template. Every program passing the [two divergent tests](closed-choices.md#1-which-programs-agree) gives P at H.
* In that same fiber, for **each rational rate ≥ B and each positive period independently**, there is a closed program injecting all closed β-classes into disjoint H-cycles of that exact period and reverse rate, missing both P and A. This includes period one, so the full fixed count is countably infinite.

[Binary spellings](binary-spellings.md) and [Moving phase](moving-phase.md) collapse low **forward** rates. Here a bound in the reverse direction must allow arbitrary work on the certified term on the way to its common reduct. We use an extra component visible in every H output to obtain a uniform lower bound even as the certified term varies.

The simpler projected construction used only the first four link types of §2. It already had unwanted fixed points from D D t with D = λd t.H[d d t]. Their applications keep t and at a binder the old h packet has nowhere to go except another recursive packet, once separated from A and the R image. The final construction absorbs this **entire** family by its literal returns. An alternative test using only a finite number n of open heads and actual periodicity would identify A with P, since fⁿ A specializes to A at H.

## 2. One list and the projection

Use I = λx.x, o = λx.x x, Ω = o o and C(x) = Ω x. On an application spine Iʲ means j separate operands. Let

    D = λv₁…v_G.Ω (v_G Iᴳ⁻¹ v_G),         U₀ = D Iᴳ⁻¹ D,       Uₖ = Cᵏ(U₀),
    E = λd.Ω (d d),      X = E E,            T = λt.⟨X,t t⟩,       V = T T.

The brackets are Church pairs λs.s x y. Triples nest to the right. Then d(U₀,Uₖ) = kG. Each advance takes G successive head steps at the current call inside the permanent Ω prefixes. The only other redexes contract to themselves. Thus one round advances at most one step, and there is no earlier hit on any reduct of Uₖ. X has the same property at G = 1.

Use distinct normal numeral tags a,h,r and a fresh filler tag. The list L in §3 has a parameter u for the current spelling of the first component. An additional argument V is always installed. Write

    Jᵤ(M) = ⟨u,V,Lᵤ(M)⟩,            H[x] = J_{U₀}(⟨h,x⟩),
    R[x] = J_{U₀}(⟨r,x⟩),           Aₖ = J_{Uₖ}(⟨a,I⟩),       A = A₀,       P = R[A].

In particular Aₖ = A by forward reduction in the occurrences of U₀. Under the list print the following packet pairs. Unless restricted, x ranges over all closed terms.

| Link | First packet | Second packet |
| --- | --- | --- |
| Anchor, level zero | ⟨a,I⟩ | ⟨h,Aₖ₊₁⟩ when u is Uₖ |
| Projection | ⟨r,x⟩ | ⟨r,R[x]⟩ |
| Commutation | ⟨r,H[x]⟩ | ⟨h,R[x]⟩ |
| Projected period | ⟨r,A⟩ | ⟨h,R[x]⟩ if R[x] is H-periodic |
| Cheap return | ⟨r,A⟩ | ⟨h,q⟩ at each certified phase below |
| Choice | ⟨r,A⟩ | ⟨h,W H⟩ at each passing W |

A cheap return consists of a finite cyclic sequence of written closed qᵢ, and witnesses

    d(H[qᵢ₊₁],qᵢ) ≤ rᵢ,            mean(rᵢ) < B.                       (1)

The rᵢ are nonnegative integers. A passing W has W Ω and W (Ω Ω) periodic under Ω and Ω Ω respectively. The tests for all three conditional rows are finite positive proofs. The address scheme is total and includes every verified request, with reflexive filler at unused addresses.

By realization of links, H fixes A, R is idempotent, H commutes with R and hence H fixes P. A periodic R[x] has H[R[x]] = P, hence already R[x] = P by periodicity. Apply R to any periodic orbit to get the projection assertion. All phases of (1) likewise equal P. Any positive return with d(Hⁿ[q],q) < nB gives (1) using q followed by Hⁿ⁻¹[q] down to H[q], with only the first comparison possibly costing anything. Thus ρ⁻ < B implies membership. The simple self-application using λd.H[d d] unfolds by reduction, so P has rate zero.

For a passing W, [the repeated test](closed-choices.md#2-why-the-tests-can-be-repeated) shows that W f reduces by weak head steps to f s(f) with λf.s(f) also passing. After substitution obtain W H →* H[s(H)]. This gives W H = H[s(H)] = P by the choice link. In the argument below permit all productive specializations s(H) as comparison terms, meaning s(f) can expose arbitrarily many consecutive unary f heads. Each has a forward step to H[y] with y another such specialization. Indeed the first weak head stop is forced by each finite display and the remaining heads must come from its single argument.

## 3. Implementation and price of an opposing token

For reproducibility here are the changes to [A123](finite-without-return.md#2-normal-generators). They allow a growing spelling in a print **at no decoding cost on the right**. Use two states 0 and 1, the latter for every positive level. In an argument or binder list d expands to five distinct variables f₀ f₁ g₀ g₁ o. With observation variable b, use these open abbreviations at index t.

    Gⱼ(t)       = gⱼ d u v b t
    Fⱼ(t,y,z)   = fⱼ d u v b t y z
    Bⱼ(t,y)     = Fⱼ(t,y,Gⱼ(t))
    N           = λh.h I,           s(t) = λh.t h I
    Lᵤ(M)       = λb.B₀(N,b M).

Install d as the following four closed generators and the earlier o, and install v as V. In each generator use all abbreviations with the displayed bound variables, before installation.

    fⱼ* = λd u v b t y z.Fⱼ(t,b Pⱼ,(B₁(s(t),y) z))
    gⱼ* = λd u v b t.(B₁(s(t),b Qⱼ) Gⱼ(t))
    P₀  = ⟨a,I⟩
    Q₀  = ⟨h,⟨o o u,v,L_{o o u}(⟨a,I⟩)⟩⟩.

The inner L uses the same d and v and a fresh observer. In particular the o inside Q₀ is a variable until installation. The open P₁,Q₁ have just t free. All four closed generators are normal. With parameters installed, Q₀ in the deterministic head expansion is literally ⟨h,Aₖ₊₁⟩ at u = Uₖ. The parameters can reduce under arbitrary binders in other reductions.

The front and back expansions take eleven and nine head contractions respectively. At a node the front replaces the current token by Pⱼ and inserts the old token in a new first child. A back expansion appends a new child holding Qⱼ. Expanding once at the front from Qⱼ or at the back from Pⱼ gives identical terms with the same supplied parameters. Expanding both fronts transports equality up one level. This proves realization at all addresses.

Use the [projection at arbitrary endpoints](ordered-links.md#2-actual-joins-including-unfinished-reductions). In a join of two lists one obtains matched finite expansions, with a join of each corresponding token pair **within the original budgets and inside the common endpoint**. Raw prints are taken with the literal iterated successor and original parameters of their own side. To check the change of arity, factor both paths to that very endpoint by [Budget.factor](../formal/FrontierResearch/Directed/Budget.lean#L84). Weak head steps are taken first, the remaining rounds preserve the spine. The eleven possible stop arities agree on both sides. With at least two operands left, the last two are the wrapper and tail, compared separately. With one left compare the tails and open the head binders at a common variable. Their bodies are the front expansions with this variable at the end. The compared tails graft at these ends. In a tail, an existing child application stays split since its operator never reaches a binder. A terminal G against such an application must take all nine steps since its immediate operator at any earlier stop can still reach a binder. Two terminals need no expansion and a variable can only meet itself. These are the same inductions on smaller endpoint parts as in the cited projection. Extra operands are carried unchanged by the head steps, with no requirement that they be normal.

### Positive levels

Each request specifies a nonnegative rational weight w for its h operand (§4). Put it only at addresses i with i+3 > w. Use the [spine numerals and literal self-reference](fixed-endpoint.md#literal-dispatch-and-sparse-addresses). More explicitly, make either raw positive-level program

    t I D t

where D is a closed normal dispatcher for that side. With t normalized to Nᵢ = λh.h I … I with i+1 operands, the weak head prefix is Nᵢ I D Nᵢ →* I D Nᵢ → D Nᵢ. It costs i+3 compulsory parallel rounds with no other redexes. The unnormalized iterated successor reduces to Nᵢ. On the **priced left** we can advance to the normalized source for free by the [parallel rectangle](join-cost.md#1-what-changes-when-we-apply-f). Against a literal packet on the right, the endpoint must be a binder, so the entire prefix is paid. Then advance the left to the intended packet for free. The two fields of literal pairs compare within the remaining budget, by rigid variable head. Thus a raw h operand on the left can be used at a saving **greater than w**.

For D take λn.n I C I n with normal C, yielding C I Nᵢ. In C guard each application with the first variable as in the cited dispatcher. Its value I removes the guards. Count the operands of Nᵢ by the [sentinel calculation](key-projection.md#3-replaying-a-comparison-at-a-free-base). Decode i into a candidate with finite data and an arbitrary padding number, testing the lower bound on i and using a filler if necessary. The actual template, both guarded dispatchers and their own code parameter are finite syntax computed from the template numeral, as in [literal self-reference](contractive-tails.md#1-contracting-all-the-lists-together). This supplies H,R,A and every input for checking a proposed finite proof before interpreting the selected syntax number. The interpreter need only produce a term reducing to the displayed packet. One can use the [bracket compiler](../formal/FrontierResearch/Generator.lean) to preserve literal redexes. There is no need to run any subject term to check its certificate. Arbitrarily large padding suffices and each particular dispatch terminates up to the requested output. Only the charged **left** uses this decoder in a crossing below.

## 4. The price argument

Use descriptions s with an actual term q(s), weight w(s) and step price r(s).

* For each certified cycle take its written positions. Use rᵢ from (1). Choose wᵢ ≥ rᵢ with

      rᵢ + wᵢ₊₁ ≤ B + wᵢ.                                            (2)

  For example take the maximum over paths from i of the sum of r−B over their steps, plus r at the final position. Include the empty path. Whole turns have negative sum, so lengths below the cycle length suffice. The weights have denominator dividing that of B. At least one edge in every cycle has strict inequality by (1).
* For productive specializations take the forward steps of §2 with r = w = 0. For each R[x] take r = w = 0 and no step, using the literal term itself.

Each h operand in a positive-level print has such a description. Book its weight in §3. We minimize only over comparisons with finite price.

### Separation from the anchor

Suppose any of these q equals A. Minimize

    e + w(s) − kB,             e = d(q(s),Aₖ)                            (3)

over the descriptions and k ≥ 0. For a step to y we have

    kG ≤ d(H[y],Aₖ) ≤ r(s) + e.

The first inequality follows by comparing first components. For R[x] use its own first component directly. Hence (3) lies on a fixed nonnegative rational lattice. Among minima minimize also the number of consecutive equalities in (2) before the next strict step, taking zero for a description with no step.

Take the comparison from H[y] at budget r(s)+e, or from R[x] at e. Project to the lists and use §3. Colour the anchor link and the old right a packet red, all other sources blue. Every expansion adds one token of its level's colour. Matching shapes have the same number of children added at each level, so some red right token meets a blue left token. The tag a has no blue source. Thus the right token is literally ⟨h,Aₖ₊₁⟩ and there are only two possibilities.

1. The left token is the old h packet. This requires a step. We obtain d(y,Aₖ₊₁) ≤ e + r(s). By (2) the quantity in (3) drops or stays level with a shorter run of equalities.
2. A left print gives a new description t with d(q(t),Aₖ₊₁) + w(t) ≤ e + r(s) by the saving in §3. This strictly decreases (3) since w(s) ≥ r(s) and B > 0.

Both contradict minimality. In particular A differs from P. This argument addresses the **actual** self-referential proofs. It did not assume that released terms already avoided A.

### The price of A

In a comparison of Hⁿ[A] with A₀, repeatedly use the same crossing. The print alternative is now impossible by separation, so comparison passes to the old argument, at no extra cost. This gives

    d(Hⁿ[A],A) ≥ d(A,Aₙ) ≥ nG.

For the upper bound on the left change each of the n layers to the spelling with Uₖ at depth k, changing the terminal A to Aₙ too. This takes at most nG rounds simultaneously. Expand all n fronts once with old packets kept intact, at most eleven more rounds. From A on the right expand the terminal tail once at each successive anchor, using Q₀ of §3. These are identical expressions by the level-zero realization, successively inside the old packets. This proves ρ⁻(A) = G.

## 5. A different register gives all rational rates above the gap

Choose p,m,ℓ positive integers with p/m ≥ B. For an m-tuple x and an ℓ-tuple z put

    V(x) = ⟨x₁,⟨x₂,…,⟨xₘ,V⟩…⟩⟩,
    S(x) = (x₂,…,xₘ,Cᵖ(x₁)),       T′(z) = (z₂,…,zℓ,z₁).

Here V(x) is notation for the finite prefix on V, not application. Start with x⁰ consisting of m copies of X and z⁰ the pairs ⟨ī,t⟩ for i from 0 to ℓ−1 and an arbitrary closed t. Superscripts denote iteration of the indicated update. Write Vₖ for V(xᵏ). Each Vₖ = V. The maximum number of added Ω prefixes among its first m fields is

    bₖ = p ⌈k/m⌉,                    d(V,Vₖ) ≥ bₖ.                      (4)

Indeed the counts in units of p differ by at most one, incrementing one of the smallest fields and rotating. Advance the left V to V₀ for free by unfolding T T, then use the rigid pairs and the serial calculation for X. Also d(V,Vₖ) ≥ m since at most one new pair on the tail spine can be exposed per parallel round. Before self-application the body of T with t free has no tail redex.

Use one actual closed term with separate operands for the tuple entries. Define

    J(x,y) = ⟨U₀,V(x),L_{U₀}(⟨h,y⟩)⟩
    M = λd x z.J(x,d d S(x) T′(z))
    Zₖ(t) = M M xᵏ zᵏ.

Tuple insertion expands the updates as syntax under the binders, without any tuple projections. In J the list always uses the same installed v = V, even when the **second external component** is V(x). The first binder of Zₖ is literally J(xᵏ,Zₖ₊₁). Thus

    Zₖ = H[Zₖ₊₁],              Zₖ₊ℓ = Zₖ.

The second equality is by congruence on the supplied operands. The second component can have different spellings without introducing a different class.

### No printed input

Use (3) with Zₖ(t) in place of Aₖ, adding every Aⱼ to the descriptions with no step and w = r = 0. Fix t. Now the lower bound is bₖ ≤ e + r(s) by the **second** external component. The left after the step, or a no-step description, is already a binder. Thus the right reduction factors at its indicated first binder by [exact weak head factorization](../research/claims/C019.md). This costs nothing extra. All the no-step descriptions have second component V too.

Follow the **right old token** in the projection of §3. This time it contains Zₖ₊₁. A left old token with the same tag requires a step, and the comparison descends by (2). A positive-level left print descends by its weight as before. The extra possibility is the left anchor print, which supplies Aⱼ₊₁ or A₁ at no additional cost. Its weight is zero so (3) decreases strictly in this case too. This proves disjointness from all the descriptions, in particular from every printed h operand at every spelling used here.

### Exact periods, separation and prices

Compare two Z calls. At a pending application the last operand still has a reduct of its original pair ⟨ī,t⟩ by factorization, so both labels and the phase modulo ℓ must agree. At a binder the two right and left old positions must coincide by the preceding exclusion. By §3 the recursive calls have a strictly smaller common endpoint inside the original one. Induction on size gives

    Zᵢ(t) = Zⱼ(u)     iff     i ≡ j (mod ℓ) and t = u.

No normalization of a label is required. Since H moves the phases backwards, these are disjoint cycles of exact period ℓ. They all project to P by §2.

In fact, for n > 0 divisible by ℓ,

    d(Hⁿ[Z₀],Z₀) = max(m,bₙ).                                           (5)

At the first layer the external V costs at least m by (4). Strip n old comparisons, since each right old term misses the prints. Each step preserves the left budget. In the remaining comparison of Z₀ to Zₙ advance the left freely to its first binder and factor the right to its own. Their m fields cost at least bₙ.

For sufficiency unfold the right n times to its literal J layers ending at Zₙ. On the left in every second external component V, expose the m pairs by unfolding T T once per round for the first m rounds. At the same time in the first bₙ rounds advance **all** X registers by one Ω prefix per round, even inside each copy of T. This works by the root clause of parallel reduction, which substitutes the already advanced operand in the already advanced body. Thus the m fields and the remaining stream generator all use C to power bₙ on X. On the right every corresponding component Vⱼ for j < n can reach that same spelling by advancing individual fields and both tail generators. The list components use unchanged v = V on both sides. At the terminal Z₀ on the left advance the supplied m fields to xⁿ in parallel with the layers, leaving its self-application untouched. Its labels already agree. This proves (5), hence the stated reverse rate.

## 6. Scope and next test

The failed finite example includes the full rate test and the two divergent tests together. It also works with any subcollection of their requests as far as the two separation arguments are concerned. The uniform lower bound in (3) uses the outer components. Without a bound depending only on the local step price, minimizing over arbitrarily many certificates would be unjustified. If the rule instead accepted equality at B, the **upper-bound construction alone** for p/m = B would still supply accepted proofs at sufficiently large multiples of mℓ. Those calls would merge into P for that modified list. The lower bound in (5) depends on the original strict rule.

The obstruction for this strategy is that every fixed finite price threshold leaves a fresh register at or above it. The projection alone gives no bound on the number of classes over P. The next question is whether one can accept proofs with arbitrarily high mean while charging only the part of a comparison that reaches the first component of the next call. A positive answer needs a separation argument even for proofs of the anchor's own equations. Releasing all fixed proofs outright sends A to P.
