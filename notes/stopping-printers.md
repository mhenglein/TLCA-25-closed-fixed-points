# What happens when a list stops printing?

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781283855) · [Stop](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781405560) · [Parameters](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781481073) · [Feedback](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781622118) · [Review](../reviews/stopping-printers.md)

**Question.** Can the [two-list candidate](key-feedback.md#1-the-two-lists-and-the-upper-bound) protect its answers by stopping the prints on detecting a merger? Stopping even its first list as specified below forces infinitely many fixed classes. The intended two can still merge. A negative answer to this repair leads to an exact count for a different construction with a parameter. It also restricts the keys of a hypothetical finite example with feedback. **The spectrum is open.**

These are informal arguments about finite untyped λ-terms modulo pure β. All counts allow every closed term. Write = for conversion, →* for forward reduction, ⟨u,v⟩ for λs.s u v with fresh s and Ω for (λz.z z)(λz.z z). A literal expression specifies syntax up to renaming. We use the [directed comparison](../formal/FrontierResearch/Directed/Budget.lean)

    d(x,y) ≤ i    iff    x ⇒ⁱ r ←* y for some r,

with parallel β including idling. The diamond gives a rectangle across any finite advance. Thus advancing x cannot increase d, and d(x,z) ≤ d(x,y)+d(y,z). Advancing y need not be free.

## 1. Delaying a tagged solution

Suppose F x →* T(x) on a fresh variable, with T(x) literally an abstraction λa.B(x,a). For Q = λx.T(x) use the normal code C = λj.Q′, replacing each application u v recursively by j u′ v′. With J₀ = λr s.r s, the term C J₀ reduces to literal Q by undoing these instructions. Let c bound the number of rounds of the open reduction

    V(x) = λa.C J₀ x a →* T(x).

This includes supplying the fresh a to the restored abstraction. It uses no η. Given h ≥ 1 set g = h+c, I = λv.v. Superscript g in an argument list means g separate copies. Use an expression σ(t) normal at a variable t, initially just t.

    U = λr p t a.p J₀ (r Iᵍ r p σ(t)) a
    N = λu₁ … u_g.U                 (unused binders)
    X(t) = N Iᵍ N C t
          →* V(X(σ(t))) →* T(X(σ(t))).

Hence the identity choice gives a closed program in t returning fixed points. For cycles of length l ≥ 2 take tags equal to pairs of an l-way selector and an arbitrary closed label. With e₀,…,e_{l−1} the selectors use

    σ(t) = t (λi v k.k (i e₁ … e_{l−1} e₀) v).

This rotates the phase, preserving inequality on these tag classes by pair cancellation. Now X(t) = F X(σ(t)), so F acts by the **inverse** rotation on these points. Use all spellings of the indicated tags in each case.

Two details keep track of actual reductions.

* In a comparison d(X(t),W) ≤ p to a literal abstraction W, the left must spend g rounds before it can expose a binder at the root. Until the g leading binders are consumed there is just one possible contraction outside t, on the spine. U,N,C and all I are normal and at most one guard can be consumed per round. The tag may reduce even during these rounds. After the last guard the residual is U N C t′ with t →* t′. Advance it on the left in the displayed calculation. Thus

      d(T(X(σ(t′))),W) ≤ p−g.                                          (1)

* If two X terms have a common reduct which is an application, its final operand is a reduct of **each** tag. Indeed by [exact weak-head factorization](../research/claims/C019.md), on the head prefix the last argument is left untouched until it is consumed, whereupon the result is immediately the binder V. The restricted suffix preserves the outer application at every earlier stop. If the common reduct is a binder, it is on the right a reduct of V(X(σ(u))) for right tag u, by the same factorization. Consequently a comparison costing p on the left to X(u) at this binder yields

      d(X(t), T(X(σ(u)))) ≤ p+c.                                        (2)

  The extra c pays for the right decoding. Just discarding a delay on both sides or changing the right syntax freely would be unjustified.

### A criterion

For a set M of literal spellings suppose comparisons of T(x) to T(y) in i rounds give d(x,w) ≤ i for w literally y or in M. It suffices to require this for the probes x = X(t) and the right inputs used below.

First take σ(t) = t. Suppose for every fixed y in M there is z in M with d(y,T(z)) ≤ b, for a common b < g. Then **no X(t) equals a member of M**. Otherwise take the least p = d(X(t),y) over such hits, varying the spelling of t as well. The hit makes y fixed. Append its comparison at cost ≤ b, use (1) and read the result. We get a hit at cost ≤ p+b−g < p.

Now two unequal tags cannot give equal outputs. Take a least cost of such a comparison. Its endpoint has to be a binder. By (2), (1) and reading we recover a comparison at cost ≤ p+c−g < p. A hit in M is impossible and the old right input gives the same contradiction to minimality. This proves injectivity on **all** closed tag classes. The same argument works for the cycle tags whenever the hit step holds for y equal to a probe, since σ preserves inequality. In particular each label then supplies an orbit of least period l. An infinite image gives exactly countably many classes by countability of syntax.

## 2. A stop on the first list

Let F x →* T(x) = ⟨G(x),J(x)⟩ where G(x) is the literal installed [A123 list](finite-without-return.md#2-normal-generators). The second field can be any fixed expression in x. Take the actual expanded successor s(t) and the raw endpoint programs E,D there. Assume at indices k ≥ K both programs at the numeral for k give Ω up to β. There is no time or size bound on the earlier prints. They may even include the final operator.

Take M to consist of the two **raw** programs at each k < K, supplied with the unnormalized index sᵏ(0) (successor expanded by insertion). There is a finite b as in §1. For each fixed member y use z literally y and take the maximum of these finitely many directed costs or zero. This argument does not compute b.

Here is the reading step. Strip the outer pair, retaining the bound i at the G field. Continue the common endpoint there to the i [forest waves](finite-without-return.md#cofinal-finite-forests) on the left. Each wave extends full parallel development, so this is possible by the triangle property. At the old left wrapper a x the payload has received just i parallel developments, one in each wave. At the same position on the right we find a reduct of y or of a raw program. Indeed the [finished forest reading](finite-without-return.md#reading-a-finished-forest) takes whole five-step head blocks at a forest root and opens the three-step tail block when that tail reaches an application with forest operator. It only needs to normalize indices on the left. On the right each new index is a reduct of the expanded successor on its previous index, hence of sᵏ(0) at level k. Every newly introduced payload therefore descends from the corresponding raw program. Later reductions stay inside its wrapper. A program at k ≥ K is excluded since Ω has no abstraction reduct and every X(t) has one. This proves the required reading for these probes. Thus **one stopped coordinate suffices for infinitely many fixed classes**, even if the other keeps running.

In fact this gives the cycles of §1 at every least period l. For a fixed l enlarge M by the first l−1 forward F-iterates of each member satisfying Fˡ y = y. Any hit now satisfies this equation, so for each such y choose the literal predecessor z in that finite orbit, wrapping back to the original spelling. Use the maximum of d(y,T(z)) for these choices. The reading only adds raw sources as before. Take the delay separately for each l.

For the intended test write B = G(Ω), A = G(P), take any specified fixed P of F and S fixed by x ↦ ⟨B,J(x)⟩. Keep a mandatory link S — Ω in G. Let J link every member of the B row to S as in [the upper bound](key-feedback.md#1-the-two-lists-and-the-upper-bound). Keep J running. Then S is fixed and A = B iff P = S. While no signal occurs let G link to Ω every fixed x different from P, in the sense of eventual coverage if the search never stops. This coverage holds, for example, for the unrestricted tests there. Stop the optional trials in G by printing Ω,Ω beyond the first detected proof of A = B. Use finite proof checks by stage on the actual compiled syntax and reserve the mandatory address first.

* If there is no signal the two targets differ and coverage gives exactly two.
* A signal forces infinite count by the preceding argument. The same reasoning applies to a signal testing P = S. If J also stops, key equality alone need no longer give row uniqueness.
* As a control, allow all fixed x and reserve one additional mandatory trial P — Ω. Now the merger is forced, both mandatory trials are finite, and the signal occurs. Even a stop on equality of the solutions can be too late.

The syntax can be compiled by simultaneous recursion on program indices as in the cited upper bound. The control tests the inference from a cutoff to separation. It does not show that the specific negative test there fires. We used no reading result for a stop confined to the modified J with its extra key parameter.

## 3. A prescribed set of parameters with one solution

Let U₀,U₁,… be uniformly computably enumerable sets of closed terms, each saturated under β. There is a **single closed binary H** such that for every closed key z, writing H_z x = H z x,

* if z belongs to every Uᵢ, H_z has exactly one periodic class, which is fixed,
* if z misses Uⱼ, H_z has a closed injection of all closed classes into its fixed classes. For every l ≥ 2 it has disjoint cycles of least period l indexed by all closed classes.

Here periodic means equality to a positive iterate. The program for the injections in the second case can be computed from j, the list program, a spelling of z and l. Nothing has to decide which case holds.

### The list and what a comparison sees

Use the literal abstraction L(Y) of [C021](../research/claims/C021.md), which differs from the normal generators of §2. Let

    H = λz x.L(⟨z,x⟩),           B(z) = L(⟨z,Ω⟩).

The kernel of L is generated by β and all listed links. We need also the exact statement of [Directed.Project.project](../formal/FrontierResearch/Directed/Project.lean). If d(L(X),L(Y)) ≤ i then d(X,W) ≤ i for W literally Y or a literal end of the list. This follows the old input through arbitrary common reducts including pending binders.

Number closed syntax effectively, and take Dᵢ = Eval(ī) for a fixed interpreter on canonical Scott numerals. Each Dᵢ converts to the closed term numbered i. One can first compute a [normal term code](../formal/FrontierResearch/Interpret.lean) then interpret it. Write actual Dᵢ syntax in the tests. A trial specifies

1. a closed key spelling w, a level m ≥ 0 and finite proofs of w ∈ U₀,…,Uₘ,
2. a nonempty finite cycle of indices i₀,…,i_{r−1}, with finite witnesses at every phase s, read cyclically, of

       d(Dᵢₛ, L(⟨w,Dᵢ₍ₛ₊₁₎⟩)) ≤ m,                                     (3)

3. one selected phase s of that cycle.

For each valid trial print the link

    ⟨w,Dᵢₛ⟩ — ⟨w,Ω⟩.

For invalid trials print ⟨Ω,Ω⟩ on both sides. Use even indices 2n and their odd partners 2n+1 for the two ends of trial n. In C021 take Scott zero, successor and a partner program moving even to the next odd and fixing odd. Thus the extra odd links are reflexive. The checks use finite data, including explicit parallel steps and reductions in (3). The numeral programs can be built by ordinary recursion on an index. Given a trial-checking index, compute the finite syntax of the list with that index in its universal machine and hence the syntax tested in (3). Fix an index for the resulting checker by the program recursion theorem. Checking syntax does not execute the list it describes. Both valid and invalid trials terminate. This requires no quotation of z or x supplied to H.

**Literal dispatch.** Arrange that deterministic weak-head reduction of each raw end first reaches a binder of the form ⟨w′,Dᵢ⟩ or ⟨w′,Ω⟩, with w′ = w (or Ω in the invalid case). Only the second field requires the indicated exact syntax. Select a branch by applying its computed constructor to continuations. In the Dᵢ branch use the [Scott accumulator](regular-separation.md#the-list) starting at zero. Explicitly use Turing's Θ applied to

    λr n t k.n (k t) (λm.r m (λz s.s t) k).

Supply the computed Scott count i, literal zero and the continuation λv p.p w′ (Eval v). Each successor increments the accumulator by inserting a binder pair without reducing it. Thus the final call puts the literal numeral for i into Eval behind the pair binder. Counting can use any term converting to the numeral. Run the computation against two fresh variables as exits, obtaining one of the two constructor cases at the head, then substitute the continuations. No address or proof term is left in v. The other branch can return the pair with literal Ω directly. All earlier head steps have pending arguments. In particular we do **not** bound the price of reducing a right raw program to some convenient representative.

For later use suppose

    d(L(⟨v,x⟩), L(⟨w,y⟩)) ≤ i.                                        (4)

The kernel gives v = w, because every link preserves its first projection. Project as above. In the old-input case strip the rigid pair to obtain d(x,y) ≤ i. If a raw end is found, the endpoint of this projected comparison is a pair. By exact weak-head factorization it descends on the right from that end's first binder, just described. Therefore the printed key equals v up to β and d(x,Dᵢ) ≤ i for its selected phase, or d(x,Ω) ≤ i. The latter is impossible when x has an abstraction reduct. These conclusions do not assert any uniform bound on the cost of changing key spellings.

### Count in both cases

If all tests hold, take **any** periodic orbit in reverse order. Choose decoded representatives of its finitely many phases. Each comparison (3) at w literally z has finite cost by Church–Rosser. Choose m large enough for all of them. All required membership witnesses exist, and all phases can be selected. Every phase maps by H_z to B(z) by realization of the links. Since these images constitute the orbit it is the singleton B(z). Existence follows by the ordinary fixed-point theorem. In particular B(z) really is fixed at such z.

If z misses Uⱼ take any h ≥ max(1,j) and apply §1 to F = H_z with literal layer L(⟨z,x⟩). Let M_z consist of the literal decoded phases of valid trials with key convertible to z. All their levels are **strictly below j** by saturation. If j = 0 there are no such phases. The indices and addresses need not be bounded.

Suppose some X(t) equals a member of M_z. Minimize p = d(X(t),Dᵢ) over such hits at the chosen delay and tag family. Use any witnessing trial and append its comparison (3). Keep its own w on the right. Apply (1), then (4) with the new left probe. The old right input is a phase of that same trial, and every possible new printed phase is again in M_z. This gives another hit at cost ≤ p+m−g < p. Thus there are no hits. Now apply (2), (1) and (4) to a least comparison of outputs on unequal tags as in §1. This proves the injections and the asserted periods.

One can also compile **one program taking z** for each h and period. Code the binary H instead of Q, carry z just before the tag and use

    U = λr p z t a.p J₀ z (r Iᵍ r p z σ(t)) a,        X(z,t) = N Iᵍ N C z t.

Here the exponent uses the guard count of §1, with c taken for decoding and applying the binary program on open inputs. The key can now reduce during a guard round too. Minimize over all spellings of the same key, just as for the tags. In (1) the residual has the reduced spelling in both places and (4) needs only equality of key classes. The last operand is still the tag. Thus for every z with a missed test j ≤ h the same program is injective in the specified tags at z. Solutions for distinct key classes are distinct by their equations and preservation of the first projection by the kernel.

A simpler version for fixed points alone restricts the cycle to one phase and bounds its **index** by m instead of testing the price in (3). At a missed test there are then only finitely many possible Dᵢ, even with infinitely many aliases of z. To use §1 one also needs to know each such Dᵢ is fixed at z. Include a positive fixedness proof in each trial. One may then use the finite maximum of costs to the actual z layer. The explicit price test above also works when the key is chosen by the input.

### The kernel at a failed key

At **every** key z, even with only some levels enabled, each valid cycle at that key already consists entirely of B(z). Indeed (3) makes it an orbit, and the actual links make all its images B(z). As L outputs abstractions, B(z) differs from Ω. Thus on inputs ⟨z,x⟩ the only possible nontrivial kernel block in the second field is {Ω,B(z)}. It occurs exactly when there is a valid trial at the key, equivalently when H_z B(z) = B(z). For the converse use the kernel comparing the two distinct inputs at B(z) and Ω. Invalid trials are reflexive. This describes the kernel at the **finished** list. It does not let us discard repeated prints when constructing that list.

## 4. When the key is computed from the proposed fixed point

Keep the list of §3 with (3), take **any** closed q and let

    F x →* T(x) = L(⟨q x,x⟩).

For fixed h ≥ 1 use §1 with σ the identity on all terms. If z = q X(t) misses Uⱼ with j ≤ h, then **X(t) differs from X(u) for every u ≠ t** modulo β. Indeed in the no-hit proof minimize over probes with key z and hits in M_z. Reducing the tag preserves the key class. The comparison appended in (3) has the certified w on the right. Reading (4) gives another member of M_z even if the next decoded term is *not fixed by F*. We never need q Dᵢ to be the certified key. For a tag collision minimize over unequal tags giving equal outputs with key z. The right output has the same key by congruence. The old-input case contradicts minimality exactly as before.

A single such separation forces infinitely many fixed classes. A closed program t ↦ X(t) of finite range would be constant. Otherwise dovetailing conversions to a finite exhaustive list of distinct outputs decides a nontrivial β-invariant predicate of t. This is impossible by the [waiting-name argument](equivariant-numberings.md#1-setting). A term can run this total test on its own syntax code and then return a witness for the opposite answer.

Consequently at finite count every probe passes U₀ through Uₕ at its own key. The keys themselves range over a finite set. Taking the maximum of the first failures on the non-enabled members shows that at all sufficiently large delays **every probe has a fully enabled key**. At such keys the exact correspondence is

    z ∈ ⋂ᵢ Uᵢ and q B(z) = z    ↔    B(z) is fixed by F with that enabled key z.

Indeed apply §3 to any fixed x at such a key to get x = B(z). Conversely use fixedness of B(z) in its row. In particular absence of such a key implies infinitely many fixed classes.

One additional constraint holds on arbitrary fixed x. If x ≠ B(q x) and F y = x, then F y = F x so q y = q x. The kernel just computed gives y = x. Thus this x has only itself as predecessor even on the whole space.

This bound concerns all closed tags but only the specified delayed programs. It gives no exhaustion theorem for F. Even with a finite list of fully enabled solutions we still need to control every fixed x whose own key has a failed test.

## 5. How much can a positive schedule express?

For each fixed k ≥ 1 the test **at most k fixed classes** on closed syntax is Π₂-complete under computable many-one reductions. Its complement is Σ₂-complete. The upper bound asks, for every tuple of k+1 terms with finite fixedness proofs, for some finite proof of equality of two different positions. Invalid proof tuples are harmless. For hardness take any decidable R(e,i,n). Let Uᵢ contain exactly those terms convertible to a numeral ē for which some n satisfies R(e,i,n). These sets are uniformly c.e. saturated and the numerals are pairwise inequivalent. By §3, e ↦ H ē answers

    ∀i ∃n R(e,i,n)

by one fixed class on success and infinitely many on failure. Thus even this promise suffices for the lower bound. If desired, the [universal injection transformation](congruence-feedback.md#5-leaving-one-component-free) preserves the count, giving the same hardness with injective operators. The claim about the upper bound concerns the counting test itself.

But the intersection in §3 cannot omit just one class K. Some Uⱼ would then be exactly the complement of K, deciding equality to K by parallel search and contradicting the waiting-name argument. The same obstruction applies to removing any nonempty finite set. In fact for any closed parameter map and any missed test on its image, the pullback of the missed region contains a tail of the [universal zeros](zero-return.md#3-one-sequence-chosen-before-the-maps). Thus coding a Π₂ predicate on **numbers** does not put the [exceptional row](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/4d04e258d7b32b8469938ed8660ed4b7c997500b/notes/exceptional-row.md) within reach by simple substitution. That question concerns a family on classes.

**Next test.** For the feedback equation of §4, can a fixed x with key z outside the intersection exist at finite count? A partial key can have many fixed points in its own row without q returning z on any of the new points. The missing implication has to involve q.
