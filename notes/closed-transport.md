# A return rate that depends only on the closed action

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806522859) · [First calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806611971) · [Changes of system](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806930411) · [Review and checks](../reviews/closed-transport.md)

Suppose F,H agree on every **closed** input, including divergent inputs. Let X be a common fixed point. Count parallel β rounds from Fⁿ X to a common reduct with X, charging nothing on the X path. Divide by n and take the limit. **The answer is identical for H.** This remains true for arbitrary words of length n from any finite family with the same action. There is no finite-count hypothesis.

This direction matters. In the [rigid tuple argument](open-transport.md#5-where-closed-substitution-still-matters) the last step under closed agreement would need an equality at free variables. We obtain the reverse rate directly, without that step. It is preserved through arbitrary changes of system satisfying the closed laws in §3. This excludes access to certain fixed points even by passing through arbitrarily many systems of arbitrary finite dimensions and using a directed return. These are ordinary proofs in finite λβ. The [unrestricted count](../research/problem.md) remains open.

## 1. A literal consequence of agreement on closed arguments

Use templates M,N with free names among x₁,…,xᵣ, where r is positive. Assume M(u) =β N(u) for every closed tuple u. For **any prescribed closed tuple X**, there is a template C in three lists of names with actual reductions

    M(x) →* C(x,X,x),             N(x) →* C(X,x,x).                     (1)

In particular there exists P(x) with M(x) →* P(x) openly and N(X) →* P(X) literally. Use P(x) = C(x,X,x). For several output fields apply the statement separately. Nothing here says that M and N agree openly.

### A finite certificate

Use the [waiting stages](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection)

    Wₙ = D D L n̄,                  D = λd c j.c I c j d,     I = λv.v,

with D,L normal and Church numerals. Take distinct normal selectors πᵢ = λa₁…aᵣ.aᵢ. Write Vₙ for the tuple with entries Wₙ πᵢ. Let L I perform a cumulative bounded search given c,n,d. Look for a finite certificate consisting of a number j, a template C, and the two reductions

    M(x) →* C(x,Vⱼ,x),            N(x) →* C(Vⱼ,x,x).                    (2)

Search all syntax and paths, including the choice of j, independently of any reductions of the stages themselves. On success return the literal tuple λs.s X₁ … Xᵣ. Otherwise return d d c applied to the successor numeral.

For precision about self-reference, use the [same recursion theorem implementation](erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) for the numerical test involving the text of L. The bounded check at n recognizes certificates coded at most n. From an index for this test one writes L by inserting a guard variable in front of every application of the program and abstracting the guard. Supplying I removes these guards. This construction of the text does not run the test. The ordinary recursion theorem gives the index computing the stated bounded check using its own L. To obtain literal output let the program first select between two fresh continuation variables by the computed Boolean, then substitute the actual alternatives. For failure the successor can be normalized with d,c still free. For success strip only the added guards, leaving the redexes of each Xᵢ intact. Thus a failure at n gives Wₙ →* Wₙ₊₁, and a success at n gives Wₙ πᵢ →* Xᵢ. By cumulativity, once a certificate exists this last reduction holds for **every** n. In particular we can finish (2) into (1) without any changes to the free x.

### Why search succeeds

Suppose no certificate exists. Each stage has just the initial redex D D, and every transition contracts it. The stages are cofinal among all reducts of W₀ by the [complete development argument](guarded-arguments.md#2-a-general-erasure-lemma). W₀ cannot reduce to a binder. Every proper closed subterm of a stage can reach a binder, since it is normal or one of D D and D D L. The stage itself has an immediate operator reaching a binder.

Take a join at V₀ and track the two sets of inserted arguments W₀ πᵢ. Each whole marked application is transported, copied or erased at external contractions. Steps inside its operator leave a reduct of W₀, which can never expose a binder. Its selector is normal. Thus no contraction crosses the boundary of a mark. Each history separately gives disjoint marks at the join.

Advance the operators of all outermost marks of either history to one common late stage Wⱼ, transporting both histories. If no marks remain choose any j. A strictly nested mark cannot survive. It would have to be a closed term without binder reduct in a proper subterm of Wⱼ, in the normal selector, or equal to Wⱼ, whose immediate operator reaches a binder. In the case of coincidence the normal selectors identify the same i. Thus every surviving site belongs to just the first history, just the second, or both. Abstract these three sets by independent lists of variables, respecting i. This gives C. On the first path replay with the initial arguments free, skipping steps internal to those marks. All unmarked positions in this history remain literal, including the second-only marks. Replay on the other path as well. This proves (2), a contradiction.

This argument also works for any finite set of templates agreeing on all closed inputs. Take a common reduct and index the lists by nonempty subsets of histories. The input in a list is x for histories in that subset and X for the others. Finite confluence, disjointness and the stage check are unchanged. In particular the conclusion gives a **single** open reduct P of a chosen template for which P(X) is reachable from every template at X.

## 2. Rate and the price of a finite word

Use tuples of any one positive dimension, with literal simultaneous substitution. A closed system consists of a tuple of templates with only the input names free. For one entry use the [directed comparison](join-cost.md#1-what-changes-when-we-apply-f) d(S,T), the least number of parallel rounds from S to a common reduct with T, infinity if none. Each round contracts any subset of the redexes present initially, inside first. For a tuple take the maximum over entries. The triangle inequality follows by a diamond rectangle, which also shows that advancing the charged source by arbitrary reduction is free. Applying the same context to comparisons preserves a common bound. Simultaneous substitution of compared inputs into compared templates costs at most the maximum of their bounds on each path.

Let F be a system and X a closed tuple returning at time e > 0. Put

    r_F(n) = d(Fⁿ(X),X),       ρ_F(X) = inf r_F(n)/n

using positive multiples of e. This is the [reverse rate](moving-phase.md#1-two-schedules). Subadditivity gives convergence along returns, so the choice of e does not matter. Changing the representative costs at most the sum of its two directed comparison costs, independently of n. Applying F to comparisons then continuing around the orbit shows that the rate agrees at every phase.

Let ℱ be any **nonempty finite family** of systems defining the same action as F on all closed tuples. We may include F. A word w of length n in ℱ acts by composition. For each n divisible by e,

    n ρ_F(X) ≤ d(w(X),X).                                                (3)

As n grows through these lengths, the ratios d(w(X),X)/n converge to ρ_F(X) **uniformly in the word**. More precisely, take a multiple m > 0 of e and any template G agreeing with Fᵐ on closed tuples. Then

    max_{|w|=km} d(w(X),X) ≤ c + k d(G(X),X)                             (4)

with c independent of k. The cost at G(X) need not come from a word.

**Proof.** For every word u of length m take Pᵤ with

    u(x) →* Pᵤ(x),           G(X) →* Pᵤ(X)

by §1. Hence d(Pᵤ(X),X) ≤ d(G(X),X). Choose a common finite parallel bound c on the open paths on the left. At k successive blocks change all the templates simultaneously, paying c just once. Indeed induction on the number of blocks uses the maximum rule, with the input at the next block being the path already obtained. Now compare the resulting word of P's to X from the inside out, paying at most d(G(X),X) per block by the triangle inequality. This proves (4).

Take the repeated letter F on the left in (4), divide by km and let k tend to infinity. This gives m ρ_F(X) ≤ d(G(X),X), including (3) with G any single word of the indicated length. For the upper limit use G = Fᵐ and cover the remaining outer block of length below m by the maximum cost over the finitely many such words of return length, including zero. Take the infimum over m. In particular the rate for H coincides with that for F even if they agree only on closed inputs.

**Consequences.**

* The infimum defining the rate is unchanged even if at each return time m one minimizes over all programs presenting the closed action Fᵐ. If one of these prices equals m ρ_F(X), all words from each fixed finite family have price n ρ_F(X) + O(1) at X. This includes a literal return X →* G(X) at any such presentation. Bounded prices for one presentation alone do not exhibit an attaining block.
* An identity Fᵃ = Fᵇ on closed tuples for different nonnegative integers forces rate zero at **every periodic point**, since the rates for the powers there are a and b times the original one. In fact, if a < b then each such X satisfies F^{b−a}(X) = X by cancellation around its orbit. Applying (4) with m growing in that residue class can use one fixed return program G = Fʲ, j ≥ a a multiple of b−a. The proof still leaves c dependent on m.
* The zero-price case has a stronger form. Given finitely many closed Xᵢ and programs Gᵢ representing the same closed action F with Xᵢ →* Gᵢ(Xᵢ), there is one **open reduct** P of F with Xᵢ →* P(Xᵢ) for all i. Obtain one open reduct for each i by §1 and join them by finite confluence on the open term. The same argument works for a common power, taking a common multiple first if the literal returns have different lengths and iterating each template.

## 3. Compositions, changes of system and bounded returns

Take systems F,H of possibly different finite dimensions. Let S send F-tuples to H-tuples and T go the other way by templates. Assume only the following equalities on **closed** tuples, for some ℓ ≥ 0.

    S F = H S,          T H = F T,          T S = F^ℓ,          S T = H^ℓ.   (5)

Here juxtaposition of maps denotes composition. On periodic classes S and T are bijections respecting the actions and least periods. Indeed the two composites are bijective there, with inverses given by going back ℓ steps on each cycle. For every periodic X of F,

    ρ_H(S X) = ρ_F(X).                                                    (6)

To prove this we may increase ℓ by any nonnegative amount b by using Fᵇ T in place of T. Choose ℓ divisible by a period of X. For n a positive multiple of that period use S Fⁿ T as a presentation of H^{n+ℓ}. By §2 with Y = S X,

    (n+ℓ) ρ_H(Y) ≤ d(S Fⁿ T Y,Y) ≤ d(T Y,X) + d(Fⁿ X,X).

The last inequality just applies the context S Fⁿ to the first comparison and S to the second. Divide by n and take the limit, then reverse roles and use T Y =β X. This proves (6). It suffices in this direction that Y = S X, T Y =β X and S Fⁿ T presents the indicated powers at an unbounded sequence of these n.

In particular a [rotation](moving-cut.md#1-the-difference-between-chosen-and-actual-classes) from F = T S to H = S T on closed tuples preserves the reverse rate. So does every finite chain, with arbitrarily many new rows and pointwise changes of presentation. Agreement on all fixed classes of one system alone is insufficient. For example the identity and the H of [Lifted fiber §1](lifted-fiber.md#1-what-survives) agree on all H-fixed classes but assign rates zero and G respectively at A.

### An exclusion independent of the cuts

Fix that H at any rational threshold B > 0. The construction has a fixed point P of rate zero. Every other periodic class has rate at least B. At every positive period and each rational rate ≥ B it has a closed injection of all closed classes into disjoint cycles of that period and rate. All these points project to P by one and the same closed idempotent commuting with H on closed inputs.

Take **all** finite chains as in (5) starting at H. In any terminal system allow every periodic solution with bounded reverse prices, including all solutions with any literal return in any presentation of any positive power. Transport each solution back through the chain. The union of the answers is exactly {P}, by (6) and the empty chain. More generally even allowing every solution with reverse rate strictly below B gives precisely the same singleton. Each terminal system itself still has at least as many other cycles at the given rates, by bijection. This exclusion uses no syntactic bound on programs or on cuts. It concerns the specified rate restriction. The [earlier observation test](arbitrary-factors.md#1-changes-of-system-and-the-observation) on another operator excludes all pointwise choices under its assumptions. An arbitrary choice need not come with a directed return proof.

A loop satisfying (5) with H = F permutes all periodic classes preserving their reverse rates. In particular if an operator with two fixed classes has different rates at them, every such loop fixes them both. This conclusion requires actual closed laws in (5). Merely having the same fixed set for different reversed systems in a [parameterized exchange](factor-loops.md#1-the-permutation-and-its-fixed-points) need not give them.

## 4. Repeated inputs and the finite-count test

Let Δ repeat input fields by a surjection σ from s positions onto r indices. Suppose B on s fields, G on r fields satisfy

    B(Δx) =β ΔG(x)     on all closed tuples.                              (7)

For periodic X under G the reverse rate of ΔX under B is **exactly** that of X under G. Δ is injective and (7) iterates on closed inputs, so the periods already agree.

For a return time m compare Bᵐ(Δx) to ΔGᵐ(x). By §1 choose open reducts of the entries of the first tuple whose specializations at X are reducts of the corresponding entries of the second tuple at X. Lift these paths to independent names y for all s inputs. Changing free names never creates a redex. Thus we have a system P with

    Bᵐ(y) →* P(y),                 ΔGᵐ(X) →* P(ΔX).

By the proof of (4), d(B^{km}(ΔX),ΔX) ≤ c + k d(Gᵐ(X),X). Conversely select a single position for each index i. Use §1 on Gᵐ(x) and those selected entries of Bᵐ(Δx), now in that order. This gives the converse rate inequality. No projection law for B away from the diagonal is needed.

### A rigid presentation

Write E(x) = D(Δx) as in [Open transport §3](open-transport.md#3-a-bound-on-both-paths-through-a-tuple). The rigid tree D contains binders, applications of locally bound variables to subtrees, and independent holes omitting all enclosing names. Suppose for a single closed H,

    H(E(x)) =β E(G(x))     on all closed tuples.                          (8)

A discrepancy of reverse rates at even **one** periodic tuple X gives a closed injection of all closed β-classes into the fixed points of H.

Indeed, feeding Ω to all inputs yields an open action H(D(y)) =β D(B(y)) by [Erasing arguments §6](erasing-arguments.md#6-how-to-get-the-open-equation). Cancel the rigid tree at closed arguments to get (7). Unless there is already an injection into the fixed classes of H, some positive power Hᴺ z reduces openly to D(A(z)) by [the same test](erasing-arguments.md#1-the-test). Then the [two-sided comparison](open-transport.md#3-a-bound-on-both-paths-through-a-tuple) for D and B gives equal reverse rates at E(X) and ΔX. This proves the assertion. The lower bound ρ_H(E(X)) ≥ ρ_G(X) needs no hypothesis beyond (8), by the one-sided comparison there.

The discrepancy test includes the free serial example H z = z C of that note, with rate three at the normal pair and zero for the constant rows. The closed version still applies if the proposed G has **no** open agreement with those rows.

In particular suppose H ⟨x,y⟩ = ⟨F x,S(x,y)⟩ only for closed x,y, and H has finite fixed count. Then over every periodic A of F, the minimum reverse rate among periodic pair lifts is its own, attained at the same least period. Apply the equality just proved to the literal rows (F x,S(x,y)). Their minimum and its attainment follow by the [nested second component argument](open-transport.md#4-what-this-forces-at-fixed-and-periodic-points) directly on tuples. This does not transfer the full running-maximum bound with constant error to an arbitrary closed law.

For a one-input E and m ≥ 2 the closed law H E = E Hᵐ therefore forces zero reverse rate on every fixed class at finite count. Indeed E permutes the fixed classes, multiplying the rate by m on each step. Going around the permutation proves the assertion. This leaves open the logarithmic estimates proved under an open law.

## 5. Limits of the comparison

Use the [literal list](finite-without-return.md#2-normal-generators) J with links from every closed term to I. It retains its old payload under the fresh binder at every completed forest. Take Ω = (λv.v v)(λv.v v), and put

    L(x) = Ω J(x),            A = L(I),            K(x) = A.

The templates agree on all closed inputs and have just one periodic class. But L(x) cannot lose x by the old payload and cofinality. Every reduct of Lⁿ(A) for n > 0 contains a reduct of L^{n−1}(A) as a **proper** subterm. Mark the inserted term under J. It has no binder reduct because of Ω, so outside steps replay with a free variable. At least one mark survives by retention. It stays proper under the outer Ω. Iterating the argument gives size at least n+1 at every reduct. Thus

    d(A,Lⁿ(A)) → ∞,                   d(A,Kⁿ(A)) = 0.

Indeed a fixed budget gives just finitely many reducts of A. One may also use actual applications of λx.L(x) by contracting all wrappers on the uncharged side with the following precaution. A comparison to the applications gives a comparison to the literal iterates with at most one **additional** round on the charged side by a diamond rectangle. Conversely every literal iterate is reachable from the applications.

This is unbounded disagreement in the **opposite direction** from §2. Both forward rates are nevertheless zero. For each positive m the self-application of λv.Lᵐ(v v) reaches m layers around itself in one round and must represent A by uniqueness for the power. By iteration the forward rate is at most 1/m. Changing representatives costs a constant. Both reverse profiles stay bounded by the literal return at K.

For a strict example in (8) let P = ⟨A,I⟩, C = λa b.P, H = λz.z C. Choose G(x,y) = (L(x),I). The closed law on pairs holds and fails on free inputs by retention. The only fixed pair P has reverse rate three, while the tuple has rate zero. For the first calculation the first complete development of Hⁿ P for n positive leaves a developed pair followed by n developed copies of C. Each subsequent group of three developments consumes precisely one operand, exposing a new developed pair. No earlier intermediate at the outer level has a binder at the root, whereas every reduct of P does. The [triangle property](replication-rate.md#4-comparison-costs) therefore forces 1+3n rounds, which also suffice by leaving the copies of A alone. The whole fixed set of H is countably infinite by §4.

**Next question.** Can the constants in (4) be avoided when the reverse budgets are bounded but positive at every block? Even under a closed identity between powers we have only a zero rate in general here. For the original count, a discrepancy test under a closed tuple law still needs a way to force the discrepancy from two distinct fixed classes. No such implication is claimed.
