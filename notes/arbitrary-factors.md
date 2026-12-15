# What every rotation of a fixed point choice can miss

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726260686) · [Visits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726329281) · [Open arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726491127) · [Review](../reviews/arbitrary-factors.md)

Write ⟨a,b⟩ = λk.k a b with k fresh, I = λx.x, Ω = (λx.x x)(λx.x x). Use the literal terms

    W = λd.⟨I,d d⟩,           V = W W,                F = λt.⟨V,t⟩.

Thus V → ⟨I,V⟩ and F is injective on closed classes. A fixed point looks like an infinite sequence of copies of V, each itself an infinite sequence of copies of I. All equalities below use finite β-conversion. The measurements will distinguish some implementations of these identical observations.

**Result.** Suppose M(N t) = F t on all closed inputs t. Choose an arbitrary closed G with G t = N(M t) there. If Y gives a fixed point of every closed operation then M(Y G) is fixed by F. Allow arbitrary finite chains of these changes, with fresh choices of factors at every step. Even their union misses a **closed injection of all closed β-classes** into the fixed classes of F. There is no bound on factor size and no required equation with F or t free.

There is a stronger result for finite systems. Allow any map P carrying one system of simultaneous equations to F by (1) below. Require just one simultaneous solution whose image has slow evaluations in §1, automatic if every F-solution occurs. Use any simultaneous choice programs correct on all closed operations. The same injection misses **all** these outputs. Separately, with independent unary equations the minimum number of choices needed takes every positive integer value.

A [previous obstruction](../research/approaches/A052.md) covered arbitrary supplied cuts or a factorization lifted to a free operation. The [diagonal test](diagonal-choices.md) concerns a different way to vary the argument list. Here we use pointwise equations at a single closed F. This F has infinitely many fixed classes. Neither universality of the obstructions nor a finite example for [TLCA 25](../research/problem.md) is claimed. All proofs are ordinary.

## 1. Changes of system and the observation

Use n ≥ 1 unknowns. For each i take a nonempty finite list Jᵢ of indices from 1 to n with repetitions allowed. Write t[Jᵢ] for the indicated argument list in order. Take closed terms Gᵢ and write G(t) for the tuple with entries Gᵢ t[Jᵢ], using literal applications and no projections. Thus unary independent operations use Jᵢ = (i), and arbitrary simultaneous operations can use Jᵢ = (1,…,n). Write P t for the closed P applied to all coordinates. Require

    P G(t) = F(P t)                for all closed tuples t.                (1)

No agreement on free inputs is presumed. Require a simultaneous solution y = G(y) such that P y passes the slow evaluation test below. This y need not itself be a uniform choice. The condition prevents taking P to be constantly an arbitrary difficult solution.

Use the [unshared closure machine](pointed-tests.md#1-the-cost-of-an-observation), counting syntax visits, keeping all variable lookups and opening each displayed binder with a fresh rigid name. At a pair, display its binder and then the rigid name with two pending operands. Select the indicated operand with its stored environment for a new segment with empty stack. For an F-fixed input do the following.

1. Go to the second component j times, then to the first, where j ≥ 0.
2. Within this V go to the second component r times, then to the first, for some fixed r ≥ 0.
3. Measure either the segment from there through displaying the I binder, or the segment from opening that binder at x through displaying bare x. Use only the selected segment.

The prefix and final shapes follow from fixedness, confluence and weak head factorization at the displayed pairs and I. A conversion of b steps changes each segment length by factors at most 4ᵇ independently of j and r. At a push the operator and operand separately retain their classes when the push survives. Each push lasting more than 2·4ᵇ visits through its matching pop survives. These are the [local replay and argument rules](long-arguments.md#1-a-configuration-preserved-by-conversion), including through descents with free names.

For the slow test require for each fixed r and either measurement that the limsup of the j-th roots is one. Equivalently for every real b > 1 the costs are O(bʲ). Constants may depend on r,b. The ordinary Curry value (λx.F(x x))(λx.F(x x)) passes, since each indicated field has a literal I with no work in the body other than its variable. Thus (1) with surjectivity on solutions suffices. For the missed injection we will need just the second measurement at r = 0.

In a single rotation the maps M,N give inverse bijections on solutions, by the two pointwise equations in the introduction. They satisfy M(G t) = F(M t). Finite chains compose to another such map, still bijective on solutions. This also permits arbitrary changes to a pointwise equal operator, by using identity on that step.

## 2. Which visits are unchanged?

In a template A(t) count only visits **inside** a filling of a variable tᵢ. Label those visits by i and the position in the filling, merging all copies. Include the visit to its root. There is no artificial lookup at an insertion. Use literal capture-free substitution. We need two rules for any successful sequence of finite observations, using shared choices of descent.

**Interior rule.** If A(t) = B(t) for every closed tuple, the words of interior visits in each segment agree at the same closed fillings.

Choose markers Zᵢ = Ω eᵢ with distinct closed normal eᵢ, for example λv.v(v(…v)) with different positive numbers of v occurrences. These markers have only self-steps, cannot provide binders and have no proper occurrences of each other. Join the two templates at these fillings. Lift each path by retaining variables for all copies of the inserted markers and omitting self-steps there. No lifted contraction needed a marker to be a binder. At the common endpoint the surviving marks from opposite paths are disjoint or coincide with identical indices. Thus the lifted endpoints agree except at disjoint positions where one side has a variable and the other a literal marker.

At the actual closed tuple the two paths lift by substitution, without reducing inside any filling. Each step preserves the sequence of interior visits. It can copy the filling, but it deletes only exterior visits to the contracted application, binder and bound variable. The filling is closed and its internal positions are unchanged. Track the original positions, with no assertion matching every syntactic residual. Finally at the two lifted endpoints the first entry at a mismatched position would force one of the successful runs to enter the literal zero Zᵢ, which cannot return even with pending arguments. Before such an entry all operations, including descents, agree with those positions treated as holes. Hence there is no such entry. This proves the rule without inferring equality of the open templates.

**Exterior rule.** When changing fillings to convertible ones, the words of visits to positions in the unchanged template agree. Use a common reduct in each filling. The local deletion rule now removes only interior visits. Boundaries are respected since the steps are inside closed fillings, even at the root of a filling.

If equality in the interior rule is to a template with no visit to a given coordinate, there is no visit to that coordinate on either side. The same reasoning works when the templates have other free names held fixed. We use it only for successful observations. Identical costs for arbitrary divergent computations would require a separate argument.

## 3. How much work can the ordinary system do?

Fix r and the segment being measured. In the ordinary finite term

    P Gⁿ(y),                  n = j+1,

call the outer P and its application spine the outside. A block at depth i is a copy of Gₗ and its whole application spine there, before entering any of its arguments. Depth zero consists of the blocks applied immediately as inputs to P. Its children have depth one. Count individual visits by positions, even when two copies have equal syntax. The last tuple y is the terminal.

**No terminal is visited** through the entire observation ending at the measured segment. Indeed P Gⁿ(t) = Fⁿ(P t) on all closed tuples by (1). The right side's first n layers need nothing from P t. Apply the interior rule. In particular all these ordinary segments work unchanged for arbitrary terminals.

Write aⱼ for the number of outside visits in P y at this measurement. In P G(y) let bⱼ count the visits in its depth-zero blocks, excluding both the outside and all terminal visits. Then the total number of visits in the measured segment of P Gⁿ(y) is exactly

    aⱼ + Σ_{i=0}^j b_{j−i}.                                               (2)

For the outside use the exterior rule and Gⁿ(y) = y. For depth i compare P Gⁱ(t) with Fⁱ(P t), setting t = Gⁿ⁻ⁱ(y). The interior rule retains the visits to the top blocks inside t. On the right we are simply making the measurement at j−i in P t. The first i literal F applications introduce no visits inside t and supply no further lookups inside it. Finally Gⁿ⁻ⁱ⁻¹(y) = y and the exterior rule for the template P G(−) identifies these block visits with those counted by b_{j−i}. This keeps even the coordinate and position within the top block. We need only aggregate counts over copies of that coordinate at depth i.

Both aⱼ and bⱼ are subexponential in j. For bⱼ apply the slow test to P G(y) = P y, using a single conversion independent of j. Hence (2) is subexponential too, by summing a geometric majorant. For a Curry image it is O(j+1).

### A stronger bound at a split

For unary operations suppose also P(Q t) = Fˢ t for all closed t, s ≥ 1, with some closed z,v satisfying Gˢ⁺¹ z = Q v. This holds for rotations with a reverse map Q and Gˢ = Q P. It need not be assumed in (2). In this case the ordinary cost becomes constant from j = s, and only the last s+1 blocks are needed, regardless of a reference solution.

Use z as terminal. The argument for no terminal visits in (1) already works without assuming y. Put k = j−s and t = Gˢ⁺¹ z. In P Gᵏ(t) no exterior positions relative to t are visited **in the measured segment**. Indeed change t to Q v. The template P Gᵏ(Q u) is equal pointwise to Fʲ u. It reduces openly to j literal pair layers with some reducts of V in their first components and u as final continuation. For this open reduction insert a closed inert marker Ω e with e normal. Join at that marker. The leading pair layers are rigid after F contracts. Lift the path. The final continuation position cannot be a fixed literal marker on the lifted side, by pointwise agreement at I and cancellation of pairs. Thus it is the variable u. The earlier V components may be left unspecified. In the open run following j continuations one therefore reaches bare u with empty stack. At u = v the remaining computation starts in the closed v with no older bindings needed. In particular the later selected field segment contains no visit from outside v. The exterior rule proves the assertion at t. For precision, the claimed open prefix needs only the pair **shape** and final continuation. The marker can be chosen to avoid every reduct of V since those are prefixes of V ending in V and have no Ω.

The interior rule from P Gᵏ(t) to Fᵏ(P t) now identifies the whole measured word with the interior word of this one t in the measurement at layer s of P t. As before there are no terminal visits. Furthermore, no visit to the block root at depth k occurs there. To count consultations of t itself, wrap its occurrence as I t before changing t to Q v. Entering t now requires an immediately preceding push, pop and lookup of this I wrapper in the same segment. The count of such pushes is unchanged by substitution of Q v, by the exterior rule, and is zero by the same open-prefix argument with the wrapper in place. Erasing the wrapper restores the original count of root entries. Thus the block-root contributions used below are restricted to the last s depths.

### All s root contributions can occur

Use l and r′ for the Church projections, g t = ⟨I,t⟩. Define literal templates with the indicated projections as applications. Start with P₀(t) = t and G₀ = F. For s ≥ 1 put

    Pₛ(t) = ⟨ ⟨l t,V⟩, Pₛ₋₁(r′ t) ⟩,
    R₁(t) = P₁(t),        Rₛ₊₁(t) = ⟨l t, Rₛ(r′ t)⟩,
    Gₛ(t) = ⟨I, Rₛ(t)⟩.

As operators abstract the one argument of the completed template. In particular each Gₛ is a single binder with the indicated pair as body. We have Rₛ(g t) = Gₛ₋₁(t) and g(Rₛ(t)) = Gₛ(t). Also Pₛ₋₁(Rₛ(t)) = Pₛ(t) by induction. Thus these are s genuine rotations with composite maps Pₛ and gˢ in opposite directions. They satisfy the split hypotheses by composition, including Gₛˢ = gˢ Pₛ pointwise.

For the first I binder at j = s all last s block roots occur in its measured segment, once each. In Pₛ(Gₛ(t)) following the first s second components leads to s second projections on Gₛ(t), with t = Gₛˢ(z). Exposing the next pair consumes the initial Gₛ and s−1 pairs in Rₛ, reaching the binder of P₁ applied in the template to s−1 second projections on t. Those projections are suspended. The field segment therefore reads

    l ((r′)^(s−1) t).

For q = 0, l(Gₛ(y)) enters that Gₛ once and selects I. For 1 ≤ q < s, reading l ((r′)^q Gₛ(y)) enters that Gₛ once then continues with l ((r′)^(q−1) y). The intervening selectors use only the displayed pairs. This proves the count. The preceding split calculation shifts the same word to every later j.

## 4. What a choice program can add

Use fresh variables f₁,…,fₙ. A tuple pᵢ of open programs is productive for the lists J if each pᵢ exposes head fᵢ with the indicated number of arguments, each of which is again productive for its indicated coordinate, to every finite depth. There are no other free names. The arguments need not be literal repetitions. We consider

    P(p₁(G),…,pₙ(G))                                                       (3)

with each Gᵢ inserted for fᵢ. Productivity alone need not give fixedness. It suffices here for the exclusions even if fixedness is tested separately.

**Every simultaneous choice qualifies.** Suppose closed programs give solutions at every tuple of closed operations of these arities. Substitute the variables as operations. For the resulting p use two tuples of markers Zᵢ as in §2 with all codes distinct across both tuples. The simultaneous equations at just these two tuples imply productivity. Indeed at the first tuple a reduction can expose Zᵢ applied to the required list, by confluence. Lift the path. The exposed operator Zᵢ can only be fᵢ or a literal Zᵢ. The latter would remain unchanged at the second tuple, impossible by rigidity of both heads. A marker cannot occupy an application extending the indicated head since that would contain another marker properly. At both tuples the resulting arguments now agree by β with the prescribed solution entries, by cancellation. Repeat. One may use the actual weak head path at each stage by factorization, since the rigid open head and arity persist and the arguments are individually convertible.

### Simulation

Run the ordinary term of §3. At a block of coordinate i reached through a particular sequence of children substitute the choice calculation on that path. The first open run to fᵢ pushes its prescribed arguments and leaves them pending at fᵢ. With G installed and any stack underneath, it executes the same prefix through the pushes and intervening administrative work, then starts Gᵢ. The stored arguments are precisely the child computations in their actual environments. None of the older stack is used before entry into Gᵢ. A child may be visited more than once. At repeated entry its unevaluated closure is the same.

To see the correspondence inductively, identify an ordinary subcall with the indicated closure. A visit to its root, an application pushing the last argument, initiates the prefix. When it finishes, the ordinary application spine has also pushed the indicated child calls in the same order. In Gᵢ and the outer program use identical visits, extending the corresponding environments at each pop. A lookup enters corresponding closures. A display permits identical choices of descent. No terminal is visited before the measurement, so the simulation needs only finitely many prefixes. In particular the stored open arguments in other parts of the computation need never be replaced by normal forms.

Every push made within a substituted prefix stores a **closed** argument after inlining. This includes its final pending pushes. The open prefix uses only the operation variables and bindings made by its own program. In particular it cannot store a rigid name introduced by the exterior computation. Consequently in the measured segment on the body at fresh x,

    number of completed pushes whose operand is β-equal to x
        ≤ ordinary visit count in (2).                                    (4)

This remains true if an exterior push encloses arbitrarily much program work. One counts its initiation only once.

## 5. An injection missed by all these systems

Define

    D = λd u w t.⟨ ⟨u,V⟩, d d (λx.u(u(w x))) w t ⟩,
    X(t) = D D I I (Ω t).

Use arbitrary closed t. Four head steps expose the pair. The first component is ⟨I,V⟩ = V. In the continuation the updated function reduces to I under its binder, so X(t) = F X(t).

Take r = 0 and the measurement in the body of I. The variable w is carried unchanged through successive bindings to I. At layer j the update from a to a+1, for 0 ≤ a < j, supplies calls to the earlier function u twice and makes one application of the then current w. The base function and every update are β-equal to I. Thus at every such w push the argument inlines to a term β-equal to the fresh x.

For clarity, before opening the field, its binder has only been displayed. In its body the outer u runs on the inner application. Each such function forwards control to its argument exactly once, with no change to the underlying stack. This follows by induction from I, with the new function calling the previous one twice and the current w once in succession. All arguments along this path equal the original x by β. Hence for fixed a there are exactly

    2^(j−a−1)

such pushes from that update. Each lasts a+3 visits through its pop, since w uses a+1 lookups to reach I. No variable alias is compressed.

Suppose a b-step conversion identified X(t) with (3). Fix a large enough that a+3 > 2·4ᵇ. All these distinct pushes would survive with operands β-equal to x. Their count grows exponentially with j, contradicting (4) and §3. This single argument excludes every finite arity and every permitted choice of P,G at once, including every chain of rotations.

**Injectivity.** In the segment exposing the outer binder of layer j, the setup push storing Ω t lasts j+8 visits, from four pushes, j lookups of d and four pops. The other three pushes store terms with abstraction reducts. In a comparison with X(t′) take j large enough for this push to survive. Its matching operand cannot reach a binder and hence equals Ω t′ by β. Cancellation gives t = t′. The converse is immediate.

The obstruction is to the form of the choice. These missed classes are nevertheless mutually inseparable by any computable β-invariant classifier total on all F-fixed inputs. Its composite with X is total on all closed terms and invariant by β, hence constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). One can take I and λa b.a as distinct tags. This gives the pair on the actual promised domain, including nonnormal representatives.

## 6. A strict hierarchy for independent choices

Now Jᵢ = (i). For pᵢ productive, let dᵢ(k) be the number of visits in the kth unary layer of its open run, **less two**. The application push and the visit to fᵢ account for two. Thus dᵢ(k) ≥ 0. Use the actual closure at that layer reached by descending k times. The definition allows other operation variables in the syntax, though none can be consulted in a productive prefix before fᵢ.

For each fixed r in the measurement through the I binder, let cᵢ(r,j) count visits to the root application of block i in the calculation of bⱼ. Write a(r,j),b(r,j) for the numbers of §3. The same proof gives an exact expression for the length at (3),

    a(r,j) + Σ_{k=0}^j b(r,j−k) + Σᵢ Σ_{k=0}^j cᵢ(r,j−k) dᵢ(k).          (5)

Indeed every visit to that application initiates the same program prefix at depth k. One push was already counted and the free head visit is replaced by the ordinary first visit to Gᵢ. A prefix cannot straddle the boundary between measurements as it makes no intervening display. This explains the subtraction of two. On the unary split of §3, c vanishes for indices ≥ s when a fixed reference is used, by the same no-terminal comparison. The general proof needs only cᵢ(r,j) ≤ b(r,j).

Let ρᵢ be the maximum of one and the limsup of the kth roots of dᵢ(k). The limsup of the j-th roots in (5) is exactly

    max( {1} ∪ { ρᵢ : cᵢ(r,h) > 0 for some h } ).                         (6)

Each indicated coefficient gives a lower bound along a fixed shift k = j−h. Infinite rates are allowed. For a finite maximum take any larger b and use O(bʲ) bounds for the two factors separately. This gives O((j+1)bʲ) after summation and b can decrease to the maximum. The first two terms in (5) are subexponential. Rates are invariant on β-classes by §1. Thus an output using n independent choices has **at most n distinct rates greater than one** over all these measurements.

### Attainment

Fix n distinct integers mᵢ ≥ 2. Use the same operation g = λv.⟨I,v⟩ in every coordinate. The ith choice, given any operation f, is

    Cₘ = λd u.u (f (d d (λx.uᵐ x))),             pₘ(f) = Cₘ Cₘ I,

where uᵐ x means m nested applications. It reduces to f pₘ(f) even with f free by reducing the update back to I. Use the first and second projections l,r′ of Church pairs. Define P = A A where

    A = λd z₁ … zₙ.⟨ [l z₁,…,l zₙ | V], d d (r′ z₁) … (r′ zₙ) ⟩.

Here [u₁,…,uₙ | V] is the n nested pairs starting with u₁ and ending with tail V. Applying P to the g zᵢ makes the list V up to β and the tail P z. This proves (1) even openly. Supply p_{mᵢ}(g) in the coordinates.

At r = i−1 and layer j the selected field has the cost of reading the first entry of this ith stream after j second projections, with the actual closures. Each application of the accumulator u to an argument at depth h of that stream takes tₕ visits from dispatch of u to entry into the argument, excluding the latter visit. It obeys

    t₀ = 3,                 tₕ₊₁ = 3 + mᵢ(1+tₕ).

The base uses lookup, pop, lookup. An update adds lookup and pop, the final lookup of x, and one application with a previous dispatch for each use of u. The stream driver also uses h lookups of d with a bounded number of setup visits. Reading the jth entry forces each of the depths 0,…,j exactly once, since each second projection continues in the unique stored tail. The j surrounding second projections in the zᵢ bindings and the final first projection add O(j+1) visits. Each such binding leads directly to the preceding projection application or to the original stream, and each selector has constant work. The list and exterior displays precede this measurement. Thus the rate is mᵢ. The rest of the fields come from literal V.

For a reference tuple use m = 1 everywhere. The same recurrence gives tₕ = 3+4h, so these costs are polynomial. In the bodies of the I fields the fresh variable displays immediately. This proves the slow condition. Now (6) proves that the displayed output needs exactly n independent choices. For different n the rates separate these classes, and for a single n the tuple of rates recovers the ordered list of integers.

## 7. Scope

The use of a slow image is substantive. With constant P at any F-solution and arbitrary G, (1) holds. Allowing such maps without a slow image would let even one choice give every solution. The hierarchy measures independent choices, while the missed injection also excludes arbitrary finite mutually recursive choices with a slow image. The factor maps can be changed after seeing the output sought.

On the other hand the examples themselves cannot be periodic points of a common finite-count operator together with the slow Curry value. The [uniform cost comparison](pointed-tests.md) rules this out already by the field measurements. This leaves the unrestricted count open. Can the obstruction to reaching a class by all rotations occur when **every** finite observation has comparable cost on all solutions, including after arbitrary contexts and descents? A positive answer would have to use data beyond the large costs in this proof.
