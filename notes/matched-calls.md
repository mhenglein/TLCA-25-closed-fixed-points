# What must happen before the first query of an input?

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7802949220) · [Review](../reviews/matched-calls.md) · [Tests](../experiments/matched-calls/trace.py)

Use pure λβ. Let F be any closed operator, z fresh and C any term context. Suppose a path in the weak head tree of

    C[Fⁿ z]

reaches z as head, with k arguments. Think of a first query to the unknown value at depth n. Its answer need never return. We give a necessary condition on **this very calculation**, in the written syntax of the finite iterate. The condition uses neither a fixed point oracle nor a cost estimate for evaluating the answer.

If F has finite fixed count then for each integer b ≥ 2 and each nonempty tuple of closed normal terms a₁,…,aₘ, some constant c works for every context, path and n > c. Before that first query there must be a single contraction supplying an argument used at least

    1 + b + … + bⁿ⁻ᶜ⁻¹

times as a function in the query's own segment. At all these uses the binder reduces to the projection λp₁ … pₘ w v.v, the stack has exactly k+m+2 operands and the first m reduce to the prescribed tuple. The reductions to these normal forms take at most c parallel rounds. §1 gives the simultaneous constraints at all generations, including lower and upper bounds on the ranks.

**If this condition fails, one closed term injects all closed β-classes into the actual fixed classes of F.** It suffices to fail on one sequence of paths, with no restriction on what F does at other inputs. The construction differs from just imposing a large [total visit count](pointed-tests.md#4-what-a-finite-list-forces) or requiring long rows in a [displayed label](first-uses.md#4-ordered-chains-on-both-sides). It measures repeated activations of one operand and works even if the query leads to divergence after every fixed filling.

This is an ordinary proof. We do not rule out such calculations in general. The [closed count](../research/problem.md) remains open.

## 1. The test

Assume C has one designated hole. Multiple holes can also be filled together. Follow deterministic weak head reduction to a binder or a variable head with its list of arguments. A segment consists of the steps to this display. One can descend under a displayed binder with a fresh name or into any one displayed operand. Stop at the first display headed by z. Do not contract any other redex. At each step record the consumed binder and its entire operand list. Call the list length the arity. As usual spine arguments are in application order.

Use [ordinary ranks and supplies](open-acceleration.md#1-which-events-must-keep-supplying-other-events). All labels start at zero. At event e consuming a binder of rank r add e to the tokens on each inserted root and on the result root of the contracted redex, raising the corresponding ranks to at least r+1. Also take union and maximum respectively with the old variable or application labels there. Preserve surviving internal labels, discard marks on the consumed binder and retain labels across descents. Write e →ₛ t if e's token occurs on the binder at t. Each such edge increases rank. In particular its endpoints need not be adjacent.

Write H = λp₁ … pₘ w v.v and use the following closed normal term, with bold p denoting the list p₁ … pₘ. The notation gᵇ v means b successive applications.

    V = λu 𝐩 w h g f.g (f (u u 𝐩 w h (λv.h 𝐩 w (gᵇ v)) f)).

We show that some integer c ≥ 1 has all the following properties simultaneously at each first query with n > c.

1. There are n−c+1 events sᵢ, c ≤ i ≤ n, in increasing order. Every earlier one supplies every later one. The binder and first operand at each reduce to V within c parallel rounds, and the following m operands to a₁,…,aₘ within that budget.
2. From each sᵢ there is a chain of m+2 supply edges through successive arities decreasing by one to an event dᵢ. Its first operand reduces to H within c rounds. For i < n these chains finish before sᵢ₊₁. Event sₙ has arity k+m+5 and lies in the final segment.
3. After dₙ in that segment, there are disjoint sets Bⱼ, c ≤ j < n, of bⁿ⁻¹⁻ʲ events each. Every e in Bⱼ has arity k+m+2, binder reducing to H and first m operands reducing to the tuple, all within c rounds. On the indicated indices we have

       dᵢ →ₛ e    exactly when    i ≤ j.

   All the binders in the union of the sets Bⱼ are literally the same up to names. The ranks satisfy

       i−c ≤ rank(sᵢ) ≤ i+c,
       i−c+m+2 ≤ rank(dᵢ) ≤ i+c+m+2,
       j−c+m+3 ≤ rank(e) ≤ j+c+m+3.

The first event d_c supplies the whole union. In particular the largest set alone has exponential size at **bounded rank** for fixed b, m, c. Different tuples or bases may require different constants. One may weaken the test to any of these consequences to obtain sufficient conditions for infinitude.

## 2. Installing repeated uses

For any closed t take

    I = λv.v,     G₀ = I,     Gⱼ₊₁ = λv.H 𝐚 t (Gⱼᵇ v),
    Xⱼ(t) = V V 𝐚 t H Gⱼ F,       X(t) = X₀(t).

Inductively Gⱼ reduces to I. One setup block, the m+5 pops starting at V, gives

    Xⱼ(t) →* Gⱼ (F Xⱼ₊₁(t)) →* F Xⱼ₊₁(t).

Hence X(t) =β F X(t) **for every closed t**. Bracket the initial call in C[X(t)] and only follow calls descended from that occurrence. Other occurrences of the same syntax count as ordinary computation. Head evaluation cannot enter part of a marked call before demanding the whole. When demanded it performs the setup, then dispatches Gⱼ as above, before resuming ordinary computation. All this work forms one uninterrupted block even in the presence of additional arguments. Inside it the continuation is passed through, and no aᵢ or t is inspected.

Until the first query of z the trace in §1 is exactly the ordinary part of this trace, with a pending call at level j replaced by Fⁿ⁻ʲ z. Indeed a block before this query has j < n. Skip the block, retaining its F and making the same replacement at the next level. At ordinary steps the only relevant substitutions carry whole calls, so the two calculations stay synchronized. At the query we instead start a block at generation n. This gives one line of descent from generation 0 to n, even when there were other uses and duplications. Use the setup events on **that** line only.

Let Sᵢ be the first pop in setup i on the line and Dᵢ its pop at h. From Sᵢ through Dᵢ the arities fall by one per pop and a result token supplies the next binder. The rank at Sᵢ is exactly i. Its two half terms start with zero root labels, and each successor V is put in both positions through the variable u. They carry all earlier S tokens. Ordinary operations affect at most the root of the whole call. The binders after u up to h are literal nested binders, with no internal raises on their roots before the successive pops. Thus Dᵢ has rank i+m+2.

In the final block Gₙ executes the following list of groups of H pops. Write L₀ for the empty list and obtain Lᵢ₊₁ by putting i first and then concatenating b copies of Lᵢ. Each occurrence of j in Lₙ denotes one **first** pop at H introduced in update j, with all m+2 arguments and the k exterior ones still pending. Its binder is literally H. The first m+1 arguments are 𝐚 and t. Group j occurs bⁿ⁻¹⁻ʲ times. Its H bears precisely the D₀,…,Dⱼ tokens among the D tokens, and has rank j+m+3. Indeed h is passed unchanged into the next setup, and also inserted directly into the new operator position in Gⱼ₊₁. Substitutions of the later G terms only label their roots. They do not add labels inside the earlier H binders or to their roots. Applying Gⱼ₊₁ puts a mark on the whole resulting application, not on H.

It matters that **each update installs a newly marked use**. Starting with the work in G₀ and only duplicating it later would leave the early operator at low rank. Starting instead with a free operator h and sending its first power to its b-fold power would lose the equation on the pending arguments. The displayed update both preserves fixedness and forces many high uses.

## 3. What matches in the common reduct?

Suppose X(r) =β X(s) with r and s closed and inequivalent. Fix a common reduct reached on both sides within c parallel rounds, increasing c to at least one. The same budget works in every C. No normalization of F, r or s is assumed.

Use the [projection of head events](open-speed.md#2-transporting-a-supply-of-an-argument). For clarity, during one parallel step each successive original head contraction is either executed in the comparison, or still present with components reduced by one parallel step. After the latter contraction, the continuing states are still related by a parallel step, by simultaneous substitution. This tracking preserves the old ranks on matched binders and the tokens of all matched events, using the same fresh token at corresponding steps. At a displayed variable spine or bare binder a reduction acts only inside its components. Thus the path continues with the same descents. The claim iterates over c rounds. Every event of rank at least c survives. The two inherited rankings at the common term differ by at most c, and this bound persists under the same subsequent maximum and successor operations. In particular a matched record component on either side can reach the common component within c rounds. Any supply between two matched events is present on both sides or neither.

On both sides stop just after the last **first H pop with index at least c** in the final block. Such a pop exists as n > c. Earlier segments have identical displayed constructors on both sides, by §2. The projections of these truncated traces are two prefixes of the very same computation at the common term. Pull the shorter projected prefix back along the other path, using either orientation in a tie. No property of the computation after these prefixes is needed.

All Sᵢ for c ≤ i ≤ n survive in the shorter projection, as do their setup chains through Dᵢ and the selected H pops of indices c through n−1. **Each must match an ordinary event.** To see this, consider Sᵢ first. Both its binder and first operand are V, normal, and it has the tag of its own side in operand m+2. Among marked events only a first setup pop can have binder convertible to V. A proper setup suffix with g still pending has fewer initial lambdas and a rigid variable head under them. With g supplied the remaining binder reduces under its lambda to a term headed by f, since Gᵢ =β I. The G dispatch binders are convertible to I, and H and its suffixes have fewer lambdas. A first setup pop on the other side would force r =β s by comparison of the tag operands.

No ordinary event supplies a marked binder. Between blocks all ordinary tokens on pending calls are confined to whole-call roots. During a block such a token travels on the root of the entire computation of that call, eventually reaching the root of F applied to the successor call. It never reaches a binder inside the block. External operands also stay outside until the block finishes. Consequently **all** the indicated chain and group events match ordinary events, by following the supply edges starting at Sᵢ.

In the longer raw prefix the preimages are therefore all **before** the start of its final block. This proves their occurrence before the first z in the finite calculation, subject to checking the labels and component bounds when the marked calls are removed.

## 4. Transfer to the actual open iterate

At ordinary events erase the marked calls as in §2. This preserves all tokens from ordinary events, including the entire relation between them. A token on a whole-call root goes to the same root after setup and dispatch, as just checked. A newly copied call gets only the corresponding root changes. Removing the contributions of the marked events can only decrease ranks. Thus the upper rank bounds follow from the original ranks and c. For the lower bounds use the chain among the ordinary images of S_c,…,Sᵢ and then the successive supplies up to Dᵢ and into its selected H uses. The same comparisons prove the exact incidence in §1. A direct supply to several binders forces their literal agreement in this situation. Include the g pop just after Dᵢ in the comparison. It survives by the result supply and also has an ordinary image. Its arity is one less than that of Dᵢ. Thus at the matched dᵢ the result-root token must be consumed **by the time** this g image fires. Indeed the first drop of arity by one requires taking the first remaining external argument and consumes that token. The g image precedes every selected H image it is being compared with, since the selected uses are in the final dispatch. All their supplies from dᵢ must therefore travel on copies of its **first operand**.

A copy bears the token at the root and its interior is closed except for already opened names. It runs independently until its first pop of an external argument, when that binder receives the token. Without taking such an argument the root token cannot reach a binder in a later segment. Descent through a display discards the root mark. All uses in question therefore consume the very same weak head binder of this operand, with fresh names identified. This proves literal agreement using just d_c.

**Normal components.** On the longer side each specified component before erasure reduces to its required normal form in at most c rounds. It is important to justify this also after replacing pending calls by finite open terms. Give occurrences of the protected pair V V their generation index. Their only internal redex is the whole pair. Contracting it introduces a single pair at the next index. In a parallel round that new pair cannot also contract. Every ordinary event before the final block has only indices at most n in its record, and some can be equal to n. We explain the extra protection needed for these late indices below.

The c-round path on a component here is a **projection of the original comparison**, not an arbitrary normalizing path. With inherited ranks it contracts only binders of rank below c. In one parallel step the redexes retained after a matched head contraction are residuals with the same abstraction ranks. The same holds across descents. This is the bounded-rank projection in [open-speed §2](open-speed.md#2-transporting-a-supply-of-an-argument). Every generation-i pair that can occur during such a comparison has both half roots of rank at least i. This holds at an ordinary record by §2 and persists as pairs are copied or contracted. Thus no contraction reaches into a generation-n pair.

Translate these comparisons under the following finite expansion, using fresh parameters at every level.

    Pₙ = λ𝐩 w h g f.z
    Pᵢ = λ𝐩 w h g f.g (f (Pᵢ₊₁ 𝐩 w h (λv.h 𝐩 w (gᵇ v)) f))    (i < n)

Replace each marked V V by its Pᵢ. A contraction of the marked pair now translates to literal identity. Every other contraction commutes with the replacement, including duplication or erasure, so each parallel round still takes at most one round. The required normal endpoints contain no marked pair. All marked pairs at the **start** of a component path occur inside whole calls. The expansion of each such call reduces forward to Fⁿ⁻ⁱ z by the G calculation. Advancing a source for free by the parallel diamond preserves an upper bound on the number of rounds to a normal form. This completes the transfer. In particular F and the tags did not have to be normal.

If the condition fails for some b and tuple, two inequivalent labels cannot have equal images under X. Abstraction in the tag of X(t) gives the claimed closed injection. Conversely finite fixed count forces a collision since there are infinitely many closed normal labels.

## 5. Controls and boundary

Take F = λx q.q x and I = λx.x. Every fixed point has an infinite sequence of displayed binders and variable heads by successive unfolding, so none can normalize. For n ≥ 1 the term (Fⁿ z) I … I with n arguments reaches bare z. Its trace has three events per level. The exponential test fails and gives the closed injection of §2.

Even supplying the expected normal forms at the right arity many times need not give the required incidence. For example take m = 2, both aᵢ and the tag equal to I. Put

    A = λu y.u (u y),       Q = λx.H I I I x.

Prefix the previous calculation U by (Aⁿ² Q) U, with n² iterations of A. This performs 2 raised to n² applications of Q before U. Each uses the literal H at arity four, with exactly the requested tuple. **Every one has rank zero.** Each H is a literal binder inside Q and remains untouched until the pop. The only other binders encountered outside these H blocks come from A, its second binder, Q, F, the second binder of F and I. None has normal form H. So this path still fails §1, although the total work and even the number of occurrences of the displayed profile exceed every fixed exponential eventually. These controls concern individual paths. They do not show that all the earlier tests fail on this F.

The reverse shortcut also fails. A designated-looking block can occur at another position. For example use V from §1 and put a literal application V V 𝐚 t H I (λr.I) in operator position with argument U. It reaches I and passes on U. The whole setup including the normal half V is present in an ordinary computation. Such an insertion does not give the projected comparisons of §3 at arbitrarily many generations.

If for some fixed tuple and b every c admits a first query violating the test, finite count is excluded. A uniform bound on query depth under finite count would give equality of finite head views on **all** inputs to one power of F. Indeed the open term could never consult its input on a path, so all displays would persist and no divergence could be repaired by filling that input. Our argument still permits the required auxiliary computations in all the prefixes. In particular total visit counts alone do not control how often a single supplied projection is invoked. Can a fixed finite F realize the simultaneous supply pattern at unbounded depth **on every path to the first query**? Even a positive depth bound would leave the case of unequal closed classes agreeing on all finite observations.
