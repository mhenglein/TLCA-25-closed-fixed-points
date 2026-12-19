# Which finite proofs of fixedness can one operator absorb?

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7866507098) · [One extra child](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7866527520) · [Graphs and correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7866664139) · [Position](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7866736430) · [Review](../reviews/forward-certificates.md)

The [previous operator](closed-replacements.md#6-the-other-fixed-classes) missed a family because its code used a different normal form. We replace the code test by finite proofs that can refer to one another. A comparison at one state can cost arbitrarily much. The field used for the comparison can have arbitrarily many children, even at zero cost.

**Result.** There is a closed injection F on the closed β-quotient with different fixed classes V and X satisfying all of the following.

* Every fixed point admitting a graph of §1 equals V. This includes every fixed point of reverse rate strictly less than two. It also includes the old tag families, with arbitrary closed tags.
* For every closed program C with C(V) = X there is an m with C(Fᵐ y) = X for **all** closed y.
* X has reverse rate 4. At each integer reverse rate r ≥ 2 there is still a closed injection of the entire closed β-quotient into fixed points outside V and X, even at rate 4. Thus the full count for this F is ℵ₀.

We give ordinary proofs for pure β on finite untyped terms, including divergent ones. Write = for conversion and →* for forward reduction. [Intrigila's problem](../research/problem.md) remains **open**.

## 1. The rule

Use two [normal-generator lists](closed-replacements.md#2-literal-lists) J outside K, with the precise change of terminal in §2. Put

    F y →* J[K[y]],             X = J[I],             V →* F V.

Here J[Y] and K[z] are the literal initial fields. A finished field is a finite ordered tree under a binder. Each node carries a single wrapped payload. Its width is the number of immediate children of the root. After installation J includes a parameter R₀. In a finished outer field we allow different reducts of R₀ at its different nodes and terminals. Call an outer payload Y ordinary if J[Y] = X.

Write d(A,B) ≤ h for a common reduct costing at most h parallel β rounds **from A**, with no charge from B. Use idling. The parallel diamond gives the triangle inequality and allows any free advance on the first argument. The [development triangle](../formal/FrontierResearch/FastestPoint/Development.lean) gives a useful choice of endpoint. When d(A,B) ≤ h, do h successive waves at A, each a full parallel development with any further reduction. The resulting term is a reduct of B. Indeed the first paid step can be continued to the full development. Project the remaining steps over this continuation and repeat.

A submission consists of a nonempty finite directed graph. At state i give the following finite data.

1. A term qᵢ in finitely many parameters, with an open proof F qᵢ = qᵢ.
2. A finished J field Eᵢ with one designated payload a finished full K field. Give proofs that all the other outer payloads are ordinary. **Every** payload of the designated K field is a successor term qⱼ with a substitution of terms in the current parameters for its parameters. Put in an edge i → j for each such slot. No payload may use the surrounding field binders.
3. A comparison d(Eᵢ,qᵢ) ≤ cᵢ with the parameters free. Supply the paths and an integer cᵢ ≥ 0. On each directed cycle the mean of the cᵢ must be strictly less than 2.

No bound on the graph, the widths, or the individual costs is shared between submissions. Instances use arbitrary closed parameter values. Substitution preserves every comparison at the same cost by idling inside the substituted terms. Use simple cycles for the finite test. Write N for a positive integer strictly greater than the maximum sum of cᵢ−2 on any finite walk, counting the source at each step. Deleting cycles can only raise the sum, so N is computable. Include the empty walk.

**Examples.** Any fixed q with d(Fⁿ[q],q) < 2n for some positive n passes. Here F[z] abbreviates the literal J[K[z]]. Use q followed by Fⁿ⁻¹[q] down to F[q], then repeat. All but the first step cost zero. This gives the reverse-rate assertion by taking the infimum of these ratios. Switching from application of F to its displayed template changes the numerator by at most a constant, by simultaneous parallel substitution [as here](moving-phase.md#1-two-schedules).

A forward return q →* F q passes even if q has no normal form. In particular all the calls with Q I →* F in [the previous construction](closed-replacements.md#5-changes-at-x) pass with this installation's d₀, including the second code, at a free tag. One should distinguish the proposal q* →* F q there. A full development also develops each tag. That calculation alone gives the proposed literal return immediately for normal tags. The present test permits leaving any tag intact. It also admits a loop that unfolds directly to the indicated fields with a finite number of back expansions already made, pointing to itself and V. No reduction undoing those children is needed.

## 2. A terminal with compulsory children

The purpose of the change is to add children in advance without storing a particular spelling of V in the outer generators. Use I = λu.u, normal Church numerals ē, and s(t) = λu v.u (t u v). Define

    D = λd x.x (d d),          R₀ = D D,          Rₙ₊₁ = λx.x Rₙ.

Each Rₙ has one redex. Its reducts are exactly Rⱼ with j ≥ n.

In K put p=f, q=g, m=D, with d a closed normal parameter to be installed. Use the macros below at free p,q,m,d,a. The variable a is the field name and w is the **whole** wrapper, usually a y. All macros expand literally with fresh binders.

    H(t,w,v) = p p q m d a t w v
    h(t) = q q p m d a t
    T(t) = (m m) h(t)

    f = λp q m d a t w v.H(t,a Front,(H(s(t),w,T(s(t)))) v)
    g = λq p m d a t r.H(s(t),a Back,T(s(t))) (r h(t))
    K[y] = λa.H(0̄,a y,T(0̄)).

Front and Back are normal at the generator variables and use none of a, w, the tail or the continuation. Write Hₑ, hₑ, Tₑ for installation at ē. In one block Hₑ replaces its root wrapper by the front at e and inserts a new first child with the old wrapper. The tail calculation is

    Tₑ →* hₑ R₀ →* Hₑ₊₁(a Backₑ,Tₑ₊₁) Tₑ,
    Rₙ₊₁ hₑ → hₑ Rₙ →* Hₑ₊₁(a Backₑ,Tₑ₊₁) (Rₙ hₑ).                  (1)

Normalize successors as needed. These last two lines add a last child. Every Rₙ hₑ equals Tₑ.

### Arbitrary reductions

A finished forest at level e has root Hₑ(a y,v) with tail v either Tₑ or a level e+1 forest applied to a tail at e. At a full field abstract a at level zero. The payloads may be arbitrary closed terms. The following reading uses [exact weak head factorization](../research/claims/C019.md).

* At Hₑ the successive spine lengths eight through one first return to eight at a complete front. A full stage has no abstraction reduct. A nonempty tail application therefore persists, and cannot reach a bare terminal, whose immediate operator has an abstraction reduct.
* To reach a nonempty finished tail from Tₑ or Rₙ hₑ, the first block of (1) must be completed. All earlier head stops have an immediate operator reaching an abstraction. It cannot reduce to the first child stage. After the block read the left and right parts separately. In particular a full stage at index e can only finish at index e, allowing unnormalized source indices convertible to ē.
* For n > 0 a bare terminal is impossible from Rₙ hₑ. At the first stop the immediate operator is an abstraction and cannot reduce to D D. After the first head step and before the block ends, the last argument is closed, while hⱼ contains free a. After the block the nonempty tail persists. Hence any finished tail from Rₙ hₑ has at least n immediate children by recursion on its suffix.

Thus all old wrappers in a finished reduction occur once each, with only internal reductions of their payloads. New ones arise only by prints, with indices possibly still unnormalized. One wave can add exactly two immediate children, by taking one front at each old stage and one back at each old terminal, developing the old payloads internally. This extends full development. In particular at Tₑ **both** D D and g g in hₑ fire in full development. Supplying the developed hₑ to λx.x (D D) and completing its remaining arguments gives precisely the first line of (1). A newborn print can then be advanced for free.

## 3. Installation

For clarity here is the syntax of J. Its formal p,q denote the two **outer** generators. Let b be the outer field name. Write u,v,m for the inner f,g,D and k for a further parameter. Put

    A(t,w,z) = p p q d u v m k b t w z
    G(t) = q p q d u v m k b t
    fⱼ = λp q d u v m k b t w z.A(t,b Print,(A(s(t),w,G(s(t)))) z)
    gⱼ = λp q d u v m k b t.A(s(t),b I,G(s(t))) G(t)
    Jₖ[y] = λb.A(0̄,b y,G(0̄)).

Take J = J at k=R₀. Use Xᵢ = J at k=R₄ᵢ on I, so X₀ = X and Xᵢ = X. Inside Print, X(k′) stands for the last macro on I, with k′ replacing k, still at the free p,q,d,u,v,m. Write k⁺ for λx.x (λy.y (λz.z (λl.l k))). Set

    Print = λa.N(t) d a (a X(k⁺)) (k (v v u m d a 0̄)).                  (2)

The last argument is k h₀ of K with local name a. The outer stage and terminal have eleven and nine arguments, and their blocks are exactly the [old ones](closed-replacements.md#2-literal-lists) with extra parameters. Develop every old copy of k once per wave. On reading from Xᵢ, every k used by one of its fronts is a reduct of R₄ᵢ, even though different copies can advance independently.

Enumerate every finished full K field with a marked slot and arbitrary closed payloads elsewhere, each request arbitrarily late. At index zero take the initial field with its one slot marked. Make the body into a template on d,a,w,z, replacing the entire marked wrapper by w and the final T₀ of the root tail by z. N(t) reduces at the corresponding numeral to the literal abstraction of that template.

### Inner outputs and the parameter d

Use the [same code for V](closed-replacements.md#3-a-closed-program-that-prints-one-of-its-own-fields). Namely

    J₀′ = λl q a r s b.q I,     Q(d) = λi.i (i d I) d,
    P(d) = λx.x J₀′ Q(d) I (x x),       V = P(d) P(d),
    Back = t I I P(d) P(d).

The front at a valid address reduces to the literal Fᴺ[qᵢ] of §1, using the chosen graph, state, and closed argument texts. Address every such request. Use V on failure. Take

    d₀ = λj.guardⱼ(λd y.J[K[y]]),                   F = d₀ I d₀,

where guardⱼ replaces each application M L recursively by j M′ L′. Use d=d₀ throughout the installed terms. Supplying I recovers the literal field template, and V →* F V. Thus also the back and failed fronts can be advanced to F¹[V], treating V as a cost-zero loop with N=1.

Use [directed decoding](closed-replacements.md#3-a-closed-program-that-prints-one-of-its-own-fields) for the front and N. Compute normal data on numerals, decode by bracket abstraction to the literal output, and make the decoder normal on free t by guarding applications with t I I. Prefix N(t) by t I I as well to ensure a variable head at free t. Nothing runs an enumerated closed term. For numerical self-reference, from an index e for a front program one can write the text of K, then of the outer decoder for the K templates, J, d₀, F and V. This is a total text operation, requiring no run of the program. Given e and an address, check just a proposed finite proof with those texts including the paths in §1, then return the desired syntax or V. The numerical recursion theorem gives an index computing this operation at its own index [as here](contractive-tails.md#1-contracting-all-the-lists-together). In particular no unbounded search for a successful comparison is needed. The front can ignore its formal d and output the specified installed syntax. The computation of N uses a variable d in the output template. All generators remain normal.

### What a raw outer print forces

Suppose a raw (2) at a reduct of R₄ᵢ reduces to a finished full K field with closed payloads. Its root has at least **4i immediate children** and it has some wrapper a X′ with Xᵢ₊₁ →* X′.

First keep w and z free in the decoded body. Both persist in every reduct. In a wave the old wrapper persists and the root tail ends at z, which takes no steps. These waves are cofinal by §1. Confluence gives persistence before decoding too, since an erased free name could never return. On restoring the last two arguments of (2), neither can supply a binder, so each survives in at least one place with only internal reductions. Even the actual k⁺ when the front fired is a reduct of R₄₍ᵢ₊₁₎. Only the wrapper heads in the finished K field use the field name a in operator position. This locates a X′.

For i > 0 consider a surviving copy of Rₙ h₀, n ≥ 4i. It still contains free a, by completing its tail using (1) and waves. It has no weak head form, excluding a variable and a wrapper. Proper operator prefixes of a stage, a terminal or hₑ can reach a binder, and the remaining arguments outside wrappers and tails are closed or a. Before the first back block is complete, the exclusions of §2 rule out a bare terminal. A full stage cannot be reached either. At the stops before h₀ takes its final argument, the spine has fewer than eight arguments. After that step the immediate operator has no abstraction reduct. Hence the copy must be a nonempty tail. Its first child has level one by §2, so it is a suffix of the **root** tail. Reading the rest by (1) gives the required bound. More precisely these children lie **to the right** of the selected slot. The two restored arguments have surviving disjoint copies, since they started disjoint and cannot supply a binder. Thus the marked wrapper is outside the suffix. If it is at the root count all children to its right. Otherwise count the children strictly after the child containing it.

### Values

The [two kernel calculations](closed-replacements.md#2-literal-lists) still apply. Opposite expansions install each link. Conversely score a finished forest for each block of the equivalence generated by the front/back links. Add one for each payload in the block, subtract one for each child whose parent front belongs to the block. The reading preserves the score. Advance a join to a finished forest by waves. The independent parameters of J all equal R₀, so its actual front values equal the ones computed at R₀, and all its back values are I.

Every approved q is fixed and satisfies K[q] = K[V] by its link since Fᴺ[q] = q. Applying J gives q = V. Thus all the K prints equal V and K is injective. In J all links are from (2) to I. At R₀ the tail argument is literally T₀ and the marked wrapper contains X₁ = X. This includes the initial K[X], proving F X = X. All the raw outer prints are ordinary. None of these calculations needs V ≠ X.

## 4. Excluding a comparison to a whole graph

Here is a single argument used twice. Consider a sequence Zⱼ of closed terms with the following property, for each j ≥ 0.

Given a finished J field with one specified full K field and all other outer payloads ordinary, suppose it is a reduct of Zⱼ. In the specified K field **some** payload is a reduct of Zⱼ₊₁, with at least 2j immediate children to its right, in the convention of §3.

Then **V ≠ Z₀**.

Call the inner front and back outputs at normalized indices the raw terms. Each can advance to N literal layers on a submitted state. There is at least one such raw term equal to V. Consider triples (raw,j,h) with

    d(raw,Zⱼ) ≤ h.

Advance to the first initial layer, then make h waves, processing its retained full K field too. Use one full development per wave in the old inner payloads, without extra work there. Normalize the indices before taking the new prints and leave them raw at birth. Newly created outer prints are ordinary. The resulting term is a reduct of Zⱼ, so use the property above.

**Starting bound.** Every triple satisfies h ≥ 2j, by induction on h. If the selected slot is new it has received at most h−1 internal rounds from a raw term. This gives the bound by induction at j+1. At h=0 there are no new slots. For an old slot, a front leaves the number to its right unchanged. If the slot was the root, it now lies in the first child with all former children still to its right. A back adds exactly one. At this first layer the old slot began with zero to its right. Thus h ≥ 2j. This induction is needed because a newly printed **root** can already have many children to its right.

**Descent.** If V = Z₀ there is a triple. Choose one minimizing h−2j, a nonnegative integer. Continue the same comparison, first through its N initial layers, then along its submitted graph. At each step let l,i be the current allowance and target index. A padding layer costs c=0. A graph state q with d(q,Zᵢ) ≤ l costs its c by

    d(E,Zᵢ) ≤ c+l.

Do c+l waves as above on the prescribed field E, or on the initial layer at a padding step. On an old selection the new comparison starts at that slot's original payload with allowance c+l at index i+1. On a new selection it starts at a raw with at most c+l−1 there. Thus l−2i increases by c−2 at an old selection and by at most c−3 at a new one.

No new selection is possible. During padding it contradicts minimality immediately. Afterwards the initial loss 2N exceeds every possible prefix sum of c−2 in this graph. All substitutions give valid instances of successor states, so there must be an infinite walk in this **one finite graph**. Along it l−2i tends to minus infinity, by removing simple cycles of strictly negative sum. But at every step with initial width w the old selection requires

    w + l + c ≥ 2i.                                                      (3)

The widths and costs in the graph are bounded, a contradiction. This proves the assertion for Z.

For Zⱼ = Xⱼ the required property follows from §3. Read the specified K field as an outer payload from J at I. It cannot come from I, whose body is a variable. It must come from a raw (2) of §3. Hence V ≠ X. As in [the original injection](closed-replacements.md#4-separation-and-injectivity), if F y = X, then K[y] belongs to the outer link block of I and differs from I. Join to the corresponding print and finish on the K side. Its required X slot cannot be new since every new one equals V. Thus y = X. Outside that block the outer kernel is equality. Inner injectivity now proves that F is injective on **all** closed classes.

## 5. Escaping at a prescribed rate

Fix any integer r ≥ 2. For every closed t construct applications Wᵢ(t) for i ≥ 0 with the exact head calculation

    Wᵢ(t) →* J[λa.H₀(a Wᵢ₊ᵣ(t), Rᵢ h₀)].                                (4)

Here i counts individual children. Write Rʳ(k) for r layers λx.x (…) around k. The following gives a normal driver with only t and Rᵢ subject to independent computation.

    A = λd k l t.l M fⱼ gⱼ f g D d₀ d k l t,
    Wᵢ(t) = A A Rᵢ I t.

In M abstract the ten arguments following M in the body of A, in that order. In its body write the right side of (4) with generator constants fⱼ,gⱼ,f,g,D,d₀ replaced throughout by their first six variables. Write R₀ for the outer parameter using the fifth variable applied to itself. Use k for Rᵢ, and d d (Rʳ(k)) l t for the recursive call, where d,k,l,t are the last four variables. All heads under construction are variables, so M and A are normal. The weak head steps yield (4) literally. Before the field binder every head stop retains t as its final operand. After one **full development** one can finish the same calculation with Rᵢ₊₁ and t* in place of Rᵢ and t, since the only other old redexes are inside the two arguments.

At fixed t all Wᵢ(t) are equal since Rᵢ = R₀. Equation (4) gives fixedness. At any finished outer reduct use exact weak head factorization to take (4) first. The retained outer wrapper carries a reduct of the indicated K field and all other outer payloads are ordinary. When this retained field is finished, the old W slot has at least i children to its right by (1), and all other inner slots represent V. To see the positional detail, either the root slot stays at the root or a front inserts its child before the old tail. Every later front and back retains the entire old tail or its separate descendants on that side.

**Exclusion from X.** If some Wᵢ(t) = Xⱼ, minimize the directed allowance from such a W to such an X, over all i,j and closed t at this r. It is positive since every X reduct is an abstraction. Pass to the result of full development on W and complete (4) as described above. This saves one round by the development triangle. Complete the special tail by (1) before charging any further rounds. Apply the remaining waves in this field as in §4. The original K field must contain a reduct of Xⱼ₊₁ by §3. This cannot be in any V slot. The original Wᵢ₊₁₊ᵣ(t*) therefore has a smaller allowance to Xⱼ₊₁, a contradiction. There is no comparison between r and 4 here.

**Exclusion from V.** Apply §4 with Zⱼ = Wᵣⱼ(t), i.e. index r times j. Its old outer payload cannot be ordinary, since applying J to it gives W₀(t) ≠ X. So in the hypothesis of §4 it must occupy the specified field. Its W successor has at least rj ≥ 2j children to its right as required. This proves W₀(t) ≠ V.

**Recovery of the tag.** Suppose Wᵢ(t) = Wⱼ(u) with t ≠ u modulo β. Minimize the allowance from left to right over all such comparisons, with r fixed. At zero, the right must reduce to the left application. Exact weak head factorization before the first binder gives u →* t. At positive allowance pass through full development on the left as above and take the remaining waves. The old outer fields must meet because neither is ordinary. Within them the old W positions must meet because neither is V. This gives the smaller comparison from Wᵢ₊₁₊ᵣ(t*) to Wⱼ₊ᵣ(u), still with inequivalent labels. Thus λt.W₀(t) injects the whole closed quotient.

## 6. Exact reverse rates

For Y = W₀(t) put s=r and for Y = X put s=4. For every n ≥ 1,

    sn ≤ d(Fⁿ[Y],Y) ≤ max(sn,9).                                    (5)

For the lower bound start at the first literal layer with any sufficient allowance h, and take the h waves. As in §4, the right-hand reading at depth j requires at least sj children to the right. For X use the stronger bound in §3. The selected slot cannot be new because the corresponding right successor is not V. Thus the next literal layer has the same allowance h to that successor. At j=n−1 this gives s(n−1) ≤ h. Write dₙ for the least h. By the triangle inequality and stability under contexts, dₘₙ ≤ m dₙ. Thus s(mn−1) ≤ m dₙ for every positive m, proving the lower bound in (5).

For W unfold n times on the right by (4). On the left, in the K tail at depth j change R₀ to Rᵣⱼ by rj rounds. In the final W₀(t) change its explicit parameter to Rᵣₙ in rn rounds. Work at these disjoint positions in parallel. No change to t is needed. Thus dₙ = rn at every n. In particular the one-state loop at W₀(t) has a cost-2 comparison when r=2. Allowing that cycle mean would absorb these examples in the corresponding changed program.

For X use index zero of (2). On the left at each depth j<n change every outside J parameter there and the K terminal parameter of its initial payload to R₄ⱼ. At the final X change both outer parameters to R₄ₙ. In parallel with these 4n rounds, at each of the n enclosing J fields take one **back** at the root terminal, creating a child with I. The nine successive contractions at each of these disjoint backs take place with simultaneous advances inside the k argument and then inside all its copies, using the parallel root rule at substitution. Leave the successor of zero unnormalized in both arms. On the right, at Xⱼ take one **front**. Its root now carries the print (2) at zero and its first child carries I. Decode the print to the initial K field with tail R₄ⱼ h₀ and slot Xⱼ₊₁. Continue at that X for the remaining fronts. These are the same literal expressions, proving (5). Hence dₙ = 4n once 4n ≥ 9. This also explains why a link merely equal to the requested field would not suffice for this upper bound.

Consequently the graph rule captures exactly the fixed classes of reverse rate less than two in this installation. Indeed every approved class equals V, which has rate zero. The integer families at and above two escape, with X and an entire injection at the same rate four.

## 7. The replacement result survives

Use the [cofinal presentations at X](closed-replacements.md#5-changes-at-x). Concretely, use finite outer J fields whose payloads are I or full K fields each with at least one designated payload of the same outer kind. Use finite nesting and arbitrary closed other K payloads. All these presentations equal X, still allowing different R indices in J. To see this first replace the R indices by R₀ using β. By induction each designated payload equals X. The **entire** surrounding K field occurs among the requests of (2), with all arbitrary slots as they stand and the root terminal restored by R₀ h₀. At any outer level it can therefore be exchanged with I. Use a link at a later level, transport it back using fronts, and for a nonempty tail first take one extra front to exchange on an empty child and then reverse. Reduce child forests by induction and delete them from the end using inverse backs.

These presentations are cofinal. In each wave process the existing structural fields as in §§2–3. Complete newborn (2) to its literal template, finishing its root suffix by (1) and retaining the new X occurrence at the advanced parameter. All additional K payloads there are allowed to be arbitrary. There is no requirement that they remain equal to V after a change. In particular the counter itself stores just copies of λx.x (…) and D D. A counter storing expanded K tails inside the J parameters would require a separate argument for changes inside them.

Now let C(V) = X. Advance a join to such a presentation on the X side. On the other side follow all residuals of the inserted P(d₀) P(d₀), marking the new recursive call after firing a marked root. The coefficient left by that firing equals F, as in [the cut proof](closed-replacements.md#cutting-the-calls). The half has one leading binder followed by a variable head. The only structural redexes outside arbitrary slots have operators fⱼ,gⱼ,f,g or D with respectively eleven, nine, eight, seven or two initial binders. Hence every surviving marked call lies inside an arbitrary slot. If m bounds the number of marked firings along any lineage in this finite history, read every generation i as Fᵐ⁻ⁱ y. External reductions replay by substitution and marked firings preserve the value by the coefficient identity. The resulting presentation gives X for every closed y. This proves the replacement assertion.

### Scope

Replacing the numbers 2 and 4 throughout by any positive integers b and a with b ≤ a gives the analogous statement, with graph costs c−b, padding loss bN and r ≥ b. The positive saving in §5 works even for r=a. The same absorption at X is compatible with a rate gap of any prescribed integer size.

**Next question.** Can one exploit the difference between X and W at exactly the same cost? At b=a, allowing equality at the threshold in this graph rule would merge **both** into V. For W use its one-state witness in §6. For X take as E the initial J[K[X]] after a single outer back expansion. It already has the ordinary I child. Advance both parameters of its innermost X to Rₐ in a rounds. On the X side use one front and decode the print at zero as in §6. This is a one-state graph with cost a, also for the altered program. A test of the actual positions reached by the proof, including all newly printed children, would need to distinguish them without presuming that a term is already outside X.
