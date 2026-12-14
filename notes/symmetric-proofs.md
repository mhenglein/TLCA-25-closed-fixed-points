# A finite test for symmetric proofs

14 December 2026 · [A119](../research/approaches/A119.md) · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7700362646) · [Review](../reviews/A119.md)

## 1. What the test decides

Let f,a,b be distinct rigid variables. Write ≈ for contextual β-conversion with the additional equations f a = a and f b = b. Given p with no other free variables and a proof of f p ≈ p, ask whether p is **high**, meaning p =β fⁿ b for some n ≥ 0. The last equality uses only β.

For a family of proofs we can bound the number of full parallel β-rounds needed to answer yes. A weaker test suffices to exclude yes on another family. In particular, one closed operator with two distinct fixed anchors can defeat all these guesses of a third class simultaneously, even with the directed tests of [A110](finite-templates.md#6-a-positive-test-at-one-closed-operator). The example in §4 has **no** directed proof with the three rigid variables. Completeness on all symmetric proofs remains open.

## 2. The two paths and the last block

In a term mark every maximal subterm fᵏ c with c either a or b, including k = 0. Its skeleton replaces each such block by c. Two terms are aligned if they have the same skeleton. For the directed comparison also require that at every b position the exponent on the left is at most the exponent on the right. There is no order requirement at a.

Any β-step on one side replays on the other side of an alignment, keeping alignment. No block can be reduced or used as a binder. A contraction outside can copy or erase whole blocks and can add a common number of f layers immediately above a surviving block. This preserves the directed comparison too. Consequently two terms related by ≈ have aligned β-reducts. The corresponding assertion holds for ≼, which permits just b → f b at b. Indeed existence of such reducts includes each generating step in the appropriate direction. For transitivity join the two reductions in the middle by β-confluence, then replay the continuations on the two outside terms. Comparing the resulting block lengths proves the assertion. This proof works under binders, avoiding capture.

Apply this to f p ≈ p. A reduct of f p still starts with f. If the entire reduct is a block, the corresponding reduct of p gives the answer immediately, high for b and non-high for a. Otherwise we obtain ordinary reductions

    p →* R,                  p →* f Q,

with R and Q aligned. We can find such data or the whole-block case by search. Record the blocks in R and Q as Vⱼ and Uⱼ, respectively. Give each position j its own fresh variable in the common skeleton S.

**Necessary last block.** If p is high, R normalizes to fⁿ b. Lift that normalization to S by replacing the blocks by the fresh variables, which cannot create or destroy a β-redex. The result is fʰ j for some j at a b position. There can be only one surviving block, since every b was marked and the normal form has just one. The identical reduction on Q ends at fʰ Uⱼ. Comparing the two normal forms of p gives

    Vⱼ = f Uⱼ.                                                        (1)

Call these b positions eligible. The identity in (1) is literal. It proves the directed exclusion immediately for f p ≼ p, where all the lengths on the R side are at most those on the Q side. For a symmetric proof there might be many eligible positions. The issue is whether the computation ever selects one.

## 3. Bounding the time to a yes

Use [Lévy's labels](../sources/README.md#parallel-exposure-times) with the [date rules of A015](../research/approaches/A015.md#dates-on-syntax-nodes). Give every node in p a value q in the rationals with −∞ allowed. At a contraction put c equal to the old abstraction date plus one. At each substituted occurrence take the maximum of the occurrence date, c and the inserted root date. At the result root take the maximum of its current date, c and the contracted application date. No other date changes. These operations respect componentwise order. Labelled confluence gives identical dates in the two normal forms reached from the same dated p.

Carry q along both paths. Read the dates on S from R and from Q, retaining the **root** date of a block on its fresh variable. Call the resulting vectors A(q),D(q). The f and application outside Q are excluded from D. Assume the finite test

    A(q) ≤ D(q)        at each node of S.                              (2)

For every eligible j consider all nodes **strictly below** the root of Vⱼ in R. Let B be the greatest of their dates, with maximum of the empty set equal to −∞.

**Bound.** If p is high, every node of its dated normal form has date at most B.

Use the common computation to fʰ j of §2. At every stage the R root of a copied block behaves exactly like the corresponding fresh variable. Its strict interior stays unchanged. The same is true on the Q side. By (2) and monotonicity, at every node of fʰ j the date from R is at most the date from Q. In the final normal form of p these positions from Q are shifted by one layer. Thus the application dates are nondecreasing from the outside through application h+1. At j itself we compare the date of application h+1 with the root date of its **immediate argument**. That argument was already strictly inside Vⱼ in R, even if Uⱼ is just b. This bounds all h+1 application dates by B. The dates of the first h head variables f likewise do not exceed that of the head f at layer h+1, also strictly inside Vⱼ. All remaining nodes lie there too. For h = 0 only the comparison at j and the strict interior are needed.

Two forms of the test follow.

* If a displayed application or head f on the second path already has date greater than B, high is impossible. Those positions survive every further β-reduction.
* Suppose every **initial redex abstraction** in p has finite date and let m be their minimum. When B is finite, high is decided by testing the result of max(0,⌈B−m⌉) full rounds for the form fⁿ b. When B = −∞, test the starting term itself. If there is no initial redex the starting term also suffices.

For the second assertion, after k full rounds every remaining redex has abstraction date at least m+k. In each round every old redex is developed, and creation of any new redex places the incremented date of a contracted binder in its abstraction label, as in A015. Under any further reductions the lower bound persists. If there is still a contraction in a normalizing suffix, take a position of least depth contracted in that suffix, and the last contraction there. Its new root persists to the normal form with date at least m+k+1. This contradicts the bound for the stated k. A normalizing suffix exists whenever p is high, by confluence and normality of fⁿ b.

We can search for successful q and paths. The first test also applies when some initial redex dates are −∞. Failure of either test to certify an answer leaves the case undecided.

## 4. An infinite case missed by every directed proof on the three variables

Use Church pairs ⟨x,y⟩ = λk.k x y, with k fresh, and set

    G(x) = ⟨b,x⟩,                     D = λd s.f (d d ⟨b,s⟩),
    T = λt w.⟨w,t t (f w)⟩,          S(x) = T T x,
    p₀ = D D S(b),                    p = (λg z.p₀[f:=g,b:=z]) f b.

Here G and S abbreviate literal expressions. The last presentation has one free occurrence each of f and b. Start both paths by reducing to p₀. Unfold S(b) once for R. Unfold D D S(b) through the two head steps for f Q. This gives

    R = D D ⟨b,T T (f b)⟩,           Q = D D ⟨b,T T b⟩.

They differ just at the eligible block. This certifies f p ≈ p. The f of that extra block and the outside f have the same original variable occurrence in p, as do the two final b occurrences. Matching these origins does not establish high.

Assign 0 to the binder λd of the first D in p and −∞ to everything else. The only finite coordinate of A is the same binder. Both copies of D in Q have root date 1. The outer application of f Q has date 2. The strict interior of the eligible block has dates −∞, so (2) holds and the first test excludes high. As an independent check, D D x →* f (D D G(x)) exposes arbitrarily many layers without inspecting x. A finite normal form fⁿ b cannot agree with such a term.

**Directed obstruction.** There is no proof fᵈ p ≼ p for any d > 0. We can work with p₀ by β. At every reduct of p₀ with m leading f layers the remaining term is an application whose last argument is a reduct of Gᵐ(S(b)). To check this, D is normal. In D D x one can reduce x or reach

    (λs.f (D D G(s))) x′

with x →* x′. Any further steps under the binder still leave that final argument, up to reduction. On contracting the pending redex the term becomes f applied to a reduct of D D G(x), by substitution. The same reasoning applies recursively. More explicitly, the reduct family at x consists of D D x′, pending applications (λs.f U) x′ with U a member of the family at G(s), and f applied to a member of the family at G(x). This inductively generated family is stable under substitution in x and under reduction of the base argument. It is closed under one step by induction. In the pending case U[s:=x′] belongs to the family at G(x′), hence also at G(x). Neither of its first two shapes has head f.

If fᵈ p₀ ≼ p₀, take directed aligned reducts. The unconsumed tail cannot be a whole block in either reduct, by the two shapes above. The exposed depth m is therefore the same on both sides and m ≥ d. Comparing their last arguments gives

    Gᵐ⁻ᵈ(S(b)) ≼ Gᵐ(S(b)).

Taking m second projections and then a first projection gives fᵈ b ≼ b. This contradicts the directed comparison on these normal terms. The obstruction concerns proofs with f,a,b rigid. It need not persist after specializing one of them.

## 5. Consequence and limit

Enumerate symmetric programs with a high witness or a non-high certificate from §§2–3. Include the whole-block case and take β-closure. High on this family is decidable under the promise of membership by searching the two disjoint lists. The same holds for every symmetric program if every non-high one has a certificate, a condition we have not proved. The two extra anchor rules cannot produce a bad head of [A110 §2](finite-templates.md#2-two-exceptions-and-a-fresh-index), by substituting Ω,Θ Ω,Θ Ω as in [§7](finite-templates.md#7-the-symmetric-test).

Use [A110 §5](finite-templates.md#5-exactly-when-the-same-rule-works-on-a-larger-family) on the certified programs, adding the directed family of A110 §6 and any finite portfolio. This gives closed F,A,B with A and B distinct and fixed. A high p specializes to B. A certified non-high p specializes to a fixed point of F by the symmetric equation, and a single F application gives A, so the specialization already equals A. Thus no member of this symmetric family yields a third class. The construction still has infinitely many other fixed classes. Nothing here lifts an arbitrary solution at this F to a proof on rigid variables.

Is there a symmetric proof whose infinite case escapes **all** choices of paths and dates in these tests? The [fixed-count problem](../research/problem.md) remains open.
