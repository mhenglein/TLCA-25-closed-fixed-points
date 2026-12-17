# When can two readings move the old input?

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7791228433) · [Address test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7791510673) · [Review and checks](../reviews/paired-readings.md)

There is an exact obstruction to changing the designated slot in the first list. It uses the order of the compatible addresses, including matches **between prints**. One matching address can suffice even when the back prints all give Ω. With a change in the invalid entries, that case requires at least three participating addresses. The price here is a common cap on each arm inside the slots carrying pairs. We also extract the obstruction from ordinary parallel reductions of the whole term.

The application is to [the two-list construction](key-feedback.md). We use a version with the same gate convention on the two fields and require the negative tests on both. The full count is one or two in this version too. We give a necessary condition for one. We do not know how to rule it out. These are ordinary proofs in finite untyped λβ with the gate and route dependencies specified below. [TLCA 25](../research/problem.md) remains open.

## 1. The address test

Use the [A123 forest](finite-without-return.md#2-normal-generators). A node at level i has one input, a front and initially an empty list of children. In one front expansion put a new child with the old front at the beginning of the list and write the front print in its place. In one back expansion append a new child carrying the back print. Thus after f front and b back expansions we have, in order,

    f front prints,  the original input,  b back prints.

Position 0 is at the root and each positive position is the input of a child at level i+1. Children can be expanded independently. These descriptions apply to finite expansions. In particular the f copies in this formula need not have undergone the same later reductions.

At each **valid** address i let the front be a token Vᵢ and the back a dark token. At other addresses use two inert tokens, or two dark tokens in the original convention. All inert tokens match one another, as do all dark tokens. The old starting token R and each Vᵢ are of a third kind, called light. Use any symmetric reflexive compatibility relation on the light tokens. Tokens at different addresses are indexed separately. No cross-kind matches are allowed. A comparison consists of two expansions to the same ordered forest shape, with compatible tokens at every corresponding position. We ask if, starting at R on both sides, **the two old occurrences can end up at different positions**. Call an address j a neighbour when valid and R matches Vⱼ.

**Exact test.** The change is possible precisely in the union of the following cases.

1. There are two different neighbours.
2. There is a neighbour j and there are valid i,q distinct from j with i < j, i < q and Vᵢ matching V_q.
3. Some address i < j has two dark prints, for some neighbour j.

No transitivity is needed. Case 3 is absent with inert fillers.

**Proof.** In a comparison of a light input and a dark one starting at level k, the old light occurrence must meet a front print Vₜ at t ≥ k. Conversely a match with such a Vₜ suffices. Advance both old inputs to level t by one front expansion on each side at each intervening level, using the new first child. There take one back step on the light side and one front on the dark side. This realizes the match and the two dark tokens in the child agree. An inert input cannot meet a light one by any expansions. For instance count inert tokens minus a correction at each node with inert prints, subtracting its number of children there. This total is the indicator of the initial inert input.

For different old positions follow the two inputs down through the equal positive front counts. At the first unequal counts at some i, orient the readings by f < f′. If the old inputs are X,Y respectively, both light, then at position f compare X to the front print at i. This is direct if f = 0 and otherwise takes place in a child. At f′ compare the back print at i to Y in a child. Inert prints are impossible. With dark prints both old inputs need later neighbours. With valid i, Y needs a match at some t > i and X either matches Vᵢ or has a comparison with Vᵢ with different old positions starting at i+1. These are necessary conditions regardless of any further children. The valid alternative also suffices. Use f = 1, f′ = 2 and two children on each side, so the only other position is an identical front. With two dark prints the same choice suffices given both later matches.

In particular some neighbour j is necessary. Suppose it is unique and cases 2 and 3 fail. Start with X,Y each either R or an earlier valid token with index less than j and strictly below the starting level. A later neighbour of either such input can only be at j, by uniqueness or the failure of case 2. Thus at an unequal split i the comparison with Y forces i < j. The dark option is excluded and X cannot match Vᵢ directly. Recur with X,Vᵢ starting at i+1, with the same hypotheses. This cannot continue up to j. This proves necessity, starting at X = Y = R.

For case 1 split at the earlier neighbour, using the later for the dark comparison. For case 3 split at i, using j twice in distinct children. For case 2 split at i and use j for the comparison with the back. In the other child compare R and Vᵢ by splitting them at the smaller of j,q, orienting the inputs so the light input with that neighbour takes the front match. Use the larger for the remaining comparison with the dark token. This proves sufficiency.

**Why the extra cases matter.** At addresses 0,1 with two dark fillers at 0, take just neighbour 1. The two child comparisons at 0 use exactly the same address, even with Ω for every back. With inert fillers, use three valid addresses 0,1,2 and just two off-diagonal compatibilities R with V₁ and V₀ with V₂. Again the two old inputs each meet V₁. There is also a comparison of the two other prints. Requiring two distinct *direct* matches to R would lose both possibilities.

## 2. Prices for genuine β paths

Use **Scott** indices with zero λz s.z and successor on t given literally by λz s.s t. Use the [Scott guards](stored-keys.md#1-the-price-and-a-serial-test) and normal G generators there, with no threaded key in G. Take the old token R to be any closed term with a pair reduct. Each valid front Vᵢ is the actual raw print on the literal numeral, with a pair reduct. Valid backs reduce to Ω. For inert fillers use K = λu v.u for both decoded answers on an invalid trial. These three sorts cannot agree by confluence. In finished expansions the payloads are closed inside the wrappers. There is no requirement of a normal form.

For a nonnegative integer t declare two light tokens compatible if they have a **single common reduct** reachable from each in at most t ordinary parallel rounds. Allow idling. Taking the two directed distances separately would not require the endpoints to agree. Write q for the least t passing §1, with infinity allowed. Then q is exactly the price of changing the old slot between two expansions of G[R] if we allow free exterior expansions, followed by parallel work in the payloads with this bound on the light slots only. For sufficiency make the two expansions literally and perform the joins independently. In the other slots take any finite joins to Ω or K as appropriate. We have deliberately put **no cap** on those joins. In particular the formula need not be sharp for a price on the entire path.

Here is the direction needed for a lower bound with **all** steps charged.

> Two paths of at most t ordinary parallel rounds from installed G[R] to the same term, giving different old positions on common completion, imply q ≤ t.

We give details to handle paths that stop halfway through a list block. Use the [additive histories](key-feedback.md#4-routes-under-a-directed-bound) to follow a choice along each specified path. We need equality of the unlabelled endpoint. Its two readings need not have equal weights. When extending the common endpoint, make the same continuation on both sides. The choice of completion does not affect equality of old positions. Join two such continuations by a residual square and finish again. The square preserves each reading's additive histories separately for any initial weights. At a finished forest the old wrappers travel once, separately, and the position of each can be traced back uniquely, as in the cited route argument. Thus two distinct positions on one completion cannot agree on the other.

**Exterior and interior.** Under the binder a call each a Y a box, with only reductions inside Y internal to it. All exterior occurrences of a are used in this way. The content can still have free **index variables** under pending binders. No other pending variables occur free in it. To check this invariant, keep the following sorts for the exterior syntax only.

* A numeral expression is generated by index variables, zero and the literal successor. It is normal and closed under replacing an index variable by a numeral expression.
* Use separate generator sorts for f and g, a sort for boxes and one for forests and tails. Allow a forest or tail applied to another of that last sort, giving that sort again. The two generator sorts accept argument sorts (f,g,index,box,tail) and (f,g,index), respectively, giving the forest sort. Treat the generator occurrences in the first two argument positions as values of the indicated generator sorts. The binding of f in the first generator has the same sort as the generator itself. These are just checks on finite parse trees with named sorts, not a claim of simple typability. Use the corresponding suffixes for partial applications and the indicated binders at the remaining arguments.
* Each wrapper a Y is of box sort, with Y free only in the index variables of its context. An exterior box argument can also be a variable of box sort. The two normal generators satisfy these checks by their literal bodies. Substituting a term of the required sort preserves the check, by induction on the body. In particular only index substitution can enter Y, and it inserts a normal expression. A box is never an operator.

Thus an old exterior redex cannot acquire a residual inside a box, and an internal step stays internal on every surviving copy. The same assertions hold under unapplied binders. They concern the installed term, with the initial a never supplied.

**A common completion.** Project the path of the first reading over sufficiently many waves of exterior expansion of the source. A wave completes the old block at every stage and terminal and does nothing inside boxes. After as many waves as there were individual steps the entire projected path is internal. Indeed after r waves the first r groups of residuals are internal. After these groups the next group is a development of old redexes, and the only exterior redexes at a finished forest are the initial generator redexes. The next wave consumes them, carrying the internal work along. This is the [exterior completion argument](serial-projection.md#2-counting-only-transmissions-of-both-marks). The opposite path out of the endpoint consists entirely of residuals of exterior steps, hence is exterior by the preceding invariant. This gives one completion to a finished forest. Being outside all a boxes is a syntactic fact on this common continuation, so the other reading has the very same exemption.

**Reading at the endpoint.** Each reading now has its t rounds and then only exterior steps. From installed G[R] to this finished target take the complete head blocks of [A123 §2](finite-without-return.md#reading-a-finished-forest) first, then read the smaller targets in the tails. This gives the expansion of §1. In detail, a finished stage has five arguments again, so the head prefix takes whole five-step blocks. A terminal giving a nonempty tail must take its three steps first because the resulting operator has no binder reduct. A nonempty tail reduces separately in its two children. At all these exchanges the steps replayed after moving a forced head step first are its ordinary opposite residuals, with coincidence omitted. They preserve the additive endpoint. Each paid parallel round still uses at most one round, by parallel substitution. Equivalently, factor through one necessary head step by projecting the rounds until that step is consumed. All steps in a round containing the head step are in its parts or other operands and can be replayed together. A free exterior suffix stays exterior. Thus each final light slot is reached from its raw source within t rounds, with no charge hidden in the suffix. The argument records the positions of the two old inputs, since the block factorizations preserve the respective histories and each old wrapper travels whole. Now use necessity in §1.

**Why use Scott indices here?** With a reducible successor, work outside a box on an index could be transported inside by substitution. The exterior argument as written uses the normal literal successors at every step. The computable dispatch can still use any convenient numerals after decoding the Scott index.

## 3. Applying the test to the two lists

Use [Key feedback §§1–2](key-feedback.md#1-the-two-lists-and-the-upper-bound) with both lists installed and

    F x = ⟨G[x],J[x]⟩,       B = G[Ω],      A = G[P],
    S = Y (λx.⟨B,J[x]⟩).

Use G of §2 with inert fillers. In J keep the threaded key B and link every q′ = ⟨B,J[q′]⟩ to S on positive proof. Write each list as λa.M a (a x) up to the two administrative applications, with its own closed M. Use the previous second-field convention for **both** protected fields. For i = G,J let mᵢ(p) be the guarded bracket code of the corresponding M. Set

    D(p) = λx s.s (p (λa.m_G(p) a (a x))) (p (λa.m_J(p) a (a x))),
    U₀ = λc.c I I I,        Q = λe.e I e,       E = λp r.p D(p) (p (r U₀ I) Q r),
    P = Q E,               R = I (E U₀ I) Q E.

In D(U₀) I I I each field at x = I gives U₀ (λa.mᵢ(U₀) a (a I)), reducing to I since mᵢ(U₀) reduces to I. The arguments in the surrounding contractions are used. The only discarded middle identities in the code checks have other copies as in Key feedback §2. Thus the same two Q readings cover the active sites, with the same two exceptions and repair at (I D(I)) P. The head calculation gives R →* P before a binder, and P opens to the pair with each field I (λa.mᵢ(I) a (a R)). Each now has the literal a R from the outset. Let c bound the fixed path from this first field to installed G[R] and also the one to A. In particular P is fixed.

**Program.** In G use the special valid front ⟨B,J[S]⟩, and ordinary valid fronts x given by fixedness proofs with the following negative certificates. All valid backs give Ω. Supply

    a : x →* T(U),         b : x →* U,

where T is a pair of finished fields with the same designated old input U in both fields. Include a path from the installed F layer at x to this pair witnessing those old choices, of length at most C. Use the finite squares and negative instructions of [Stored keys §§2–3](stored-keys.md#2-the-same-child-at-each-comparison) independently in **each** field starting at U. In G take the actual exterior choices from the installed layer, allowing the other slots their prescribed print values including Ω and K. No auxiliary conversions to S are required of those two sorts. Use the conversions of selected children back to x and the specified factorizations and completions. Include the finite data in the trial. Require k ≥ C+c for an ordinary valid index k and k ≥ c for the special one. Extra computable padding on these data is allowed. As in [Key feedback §3](key-feedback.md#3-what-a-collapse-would-cost), use literal decoding, repeated trial opportunities and simultaneous recursion on indices. Computing terms and installation lengths from the program index does not execute the trial checks.

We specify the dependence on the earlier tests. A canonical infinite route in a specified field transports along a given join from R. If after a it selects U and the tail there agrees to every length with the same route transported through b, the negative test for that field cannot pass. Indeed this is the shift used in Stored keys. The prescribed three projected splits preserve the choices. A least depth display compatible with the continuation must gain three levels when projected, by pulling the last display back to U. The two opening histories give the bounded repair. Compare the same display at the repaired spelling on the b arm and inside the old wrapper on the a arm. The unit shift and the [interval bound](gate-intervals.md#4-reading-a-bound-at-the-repaired-spelling) give the finite allowance. The forward cut along agreed choices gives the forbidden root hit within it. These steps use actual route agreement, without inferring it from slot values. For G the five- and three-argument stops of the original [cut proof](labelled-cut.md#2-direction-of-the-cut-comparison) apply. The canonical route argument of [Key feedback §4](key-feedback.md#4-routes-under-a-directed-bound) applies with the identical protected a R. The G generators are normal, the old wrapper persists and other print contents are closed. The K fillers do not affect the histories or the cut.

**Upper bound.** Both S and P are fixed. They coincide precisely when A = B by the special link and the single B row, since J identifies all members of that row. For every closed fixed x different from P, join to its installed F layer and finish both exteriors. The two original inputs are reducts of x. Join them inside the wrappers to a common U, supplying b from x. The required finite squares and early factorizations exist. Selected early inputs reduce to reducts of x keeping outside names free. A positive root test would imply x = P. Hence the ordinary trial can be printed, giving G[x] = B and x = S. This includes nonnormal solutions. Nothing about compatibility of different addresses was needed.

## 4. The cost of disagreement

For ordinary parallel distance d to a common reduct, charging only the first arm, put

    h = min { d(Vᵢ,R) | i valid }.

Assume a collapse. Then h is finite and h ≤ d(B,A). Indeed finish that comparison from B and A, reading the old P in the A field. The other input Ω and the non-light prints cannot meet it. Section 2 on the B side bounds the cost of the matching raw print. Use R →* P. Also h ≤ q. Keep the distinction between a directed comparison, a common cap on two paths to a **single** endpoint, and a change of the old position.

By the [serial guard](stored-keys.md#1-the-price-and-a-serial-test), a minimizing raw front at k gives an output x with

    n = d(x,R) ≤ h−k−1.

Indeed the mandatory k+1 successive identity steps precede release with final argument K. No such stop can be a reduct of R, whose last operand before the pair is E or a reduct of R. Project over the rest of the decoding. The special front is excluded, since its first field B would give h ≤ d(B,A) ≤ n+c by the bounded installation to A at an abstraction reduct of R.

Take any path of m rounds

    R →* Δⁿ x,

where Δ is complete development. Such paths exist by triangle. Transport the canonical **G** route back to x using the indicated Δ path. It must choose the specified U along a. To see this project the n-round path over a. At the resulting pair the first field comes from G[x] within C+n rounds. On the R side factor through the forced pair and project over its installation to G[R], extending the common field by at most c rounds. Now use the common exterior completion and reading as in §2. If the R input did not match the old x input, some raw front would meet a reduct of R at cost at most C+n+c < h. Both old choices use the actual paths.

The two induced readings at U must therefore differ by the negative test in §3. Let j be the number of initially agreeing G choices. With w = max(|a|,|b|), counting parallel rounds, we claim

    q + j ≤ m + w + c.                                                     (1)

Here are the details specific to the two-sided price.

* As in [Key budgets §3](key-budgets.md#3-one-application-of-the-comparison), Δⁿ preserves a parallel round and its square with the original round in additive labels. Thus Δⁿ x reaches Δⁿ T(U) and Δⁿ U in |a| and |b| rounds. The protected old payload of the former is exactly Δⁿ U. Its induced history from R costs at most m+|a| by head factorization and restriction to the whole a R copy, as detailed below. The other history costs at most m+|b|. They give the same first difference since the common transport from U is bijective.
* Descend through the agreeing choices on this common term as in [Key budgets §2](key-budgets.md#2-two-readings-of-the-same-endpoint), with G now having the same literal wrapper. At a pair move the forced head steps first. The remaining path costs at most the original number of rounds less one. The first nonidle round from P consumes its head. From R that round still leaves Q and E with an operator converting to I before them, so the following head computation to the binder still passes P. Use the [suffix bound](inner-delay.md#2-the-open-argument). Before finishing a field, trace the selected wrapper back from a common completion. It comes from a whole a R′ already present in the field with R →* R′, since the literal a R travels whole and no payload can give a new exterior wrapper. On an agreed choice the same continuation traces to the very same ancestor on both readings. Restriction to R′ costs at most the suffix bound, even if earlier steps were copied. An extra prefix on the enclosing application never enters the payload. This also justifies restriction at the old wrapper of Δⁿ T(U), which itself travels whole. At a pre-pair stop with last argument E the two readings cannot differ by the fresh last argument calculation there. At a stop with last argument reduced from R both readings take that argument through the unique old choice on the free input. The first-round saving holds on that argument. Thus after j agreements the first difference has two histories of cost at most m+w−j.
* The first difference is at a pair. Factor to the common first field. Project each history over the prescribed installation to G[R]. This gives two paths out of the common field, each of length at most c. Join these paths by a residual rectangle, using the **same** continuation of the common field for the two readings up to the labelled square. From each installed G[R] the resulting path has at most m+w−j+c rounds, since only the opposite installation is extra. These histories have different old positions. Apply §2 to obtain (1).

If the m-round R history goes instead to an arbitrary common reduct reached from x in n rounds, the same proof gives q+j ≤ m+w+c+n. The two restrictions out of U can be different n-round paths, so completing their labelled rectangle may add n before descending. This is precisely the extra cost we had hoped to avoid. With the specified Δ endpoint, (1) needs no such addition. In particular

    m−n ≥ k+1+j−w−c + (q−h)

in (1). The additional threshold is determined by **two or three participating addresses** for the inert version. This does not imply that q−h is strictly positive.

## 5. Nearly doubling the price at the first different G choice

Here is a control for dropping the extra n in §4 at an arbitrary common reduct. We use a **different operator** with two actual lists. Both children in the fixedness comparison are the very same U. The comparison takes boundedly many parallel rounds while the first disagreement recedes. The prices on the two incoming arms can both be arbitrarily near half the price required on each arm after completing the two readings. This concerns the **specified** histories. It makes no assertion that a different incoming join could not avoid that disagreement.

### Literal programs

Fix positive integers d,j and put N = dj. Let τᵣ(v) be v applied to r separate copies of I, left associated. Write τᵣ = τᵣ(I). Use Scott indices and write e(t) = t I (λr.I). We use G with parameter l built into the generators, back e(t) ω ω and front

    V(t,l) = e(t) D D I (e(t) l l I) (τ_{2N}(e(t))),

where ω = λu.u u. Here J is another plain Scott list with both prints e(t) ω ω, giving Ω, with **no** key parameter. In either installed list, superscript v guards each initial generator head by v. For example replace f f g t (a x) (g f g t) by v f f g t (a x) (v g f g t). The bodies of the generators do not change. At v = I clearing two identities installs the list. All templates are inlined. Let Mₗᵛ(a,y) be the guarded G body at a with the **whole wrapper** replaced by y, so Gₗᵛ[x] is λa.Mₗᵛ(a,a x). In dependency order let

    D = λw v u t.⟨λa.u a (a (w w v u t)), Jᵛ[w w v u t]⟩,
    L₀ = λl v a y.Mₗᵛ(a,y),       L = L₀ L₀ I,
    F x = ⟨G_{L₀}[x],J[x]⟩,           Hᵣ(u) = D D I u τᵣ,         P = H₀(L).

D is closed normal. In L₀ the front is normal with variables t,l, including the guarded tag. Even inserting L₀ for l keeps the generators normal since both occurrences of l in the front have a variable-headed prefix. So L₀ too is closed normal. L reduces to the literal λa y.M(a,y) for the installed G body with l = L₀. Drop this subscript in what follows. The four head steps of Hᵣ(u) give

    ⟨λa.u a (a Hᵣ(u)), Jᴵ[Hᵣ(u)]⟩.

Consequently P is fixed. Every G front can reduce to literal H_{2N}(L) by reducing the e prefixes, avoiding work in D D, L or the resulting tag. This takes boundedly many **parallel** rounds independent of N and of the Scott numeral. The heads e(t) in the tag are disjoint. In particular all these fronts equal P. Every G back gives Ω.

**Price.** We claim

    d(Hᵣ(u),P) ≥ r                                                        (2)

for any closed u, where d here denotes the directed price, separate from the integer d in N. Induct on the size of a common reduct. At a nonabstraction endpoint the last operand must be a reduct of each tag by the four head stops. The other tag is I, requiring r rounds on the first side, since each next tag redex is newly created. At a pair endpoint factor the head steps first, preserving the incoming round bound on the suffix. In J both old calls are in literal a wrappers after the four steps. On any common completion of this field to a finished forest they must coincide in position. A new print is Ω up to conversion and the old call has a pair reduct. Trace back as in §4. The very same old wrapper in the pair endpoint contains a common reduct of Hᵣ(u) and P with at most the original cost on the first side. Its size is strictly smaller. This proves (2), in particular for r = 2N. The same lower bound 2N holds from each raw G front to P by projecting over its literal decoding.

### The fixedness square

Let Cₛ be λa y over the body of G expanded once at its front with that print replaced by Hₛ(L), leaving y in the child. Thus

    L →* C_{2N} →* Cₛ         (0 ≤ s ≤ 2N).

The first part takes bounded parallel work. The second takes 2N−s rounds in the tag. Put

    T = H_N(C_N),           Bᵢ[v] = ⟨C_{2N−di}[v],J[v]⟩       (0 ≤ i ≤ j),
    x = B₀[B₁[…B_{j−1}[T]…]],       U = B₁[…Bⱼ[T]…].

Here Cₛ[v] is installed, with v literally in its old wrapper. T opens to Bⱼ[T] in a constant number of rounds by the four head steps, the two C applications and removal of guards. It is equal to P by reducing the tags and advancing L to C_N. All Bᵢ[v] equal F v, so x = P. For a open every terminal T in x in parallel. This gives B₀[U], with the same U in both fields. On the installed F side expand G once and decode its print and do the U advance in both old slots. For b advance every displayed C tag by d rounds, leaving terminal T alone. This gives literally U. All these bounds are independent of j at fixed d. The price counts rounds, not the number of copies in the written terms.

### Two short paths, two expensive readings

Join x and P by opening P along every old branch through j layers, always expanding the G front once as in C and bringing its print to the indicated tag. At remaining comparisons T against P open both once. In J join the old T and P by advancing L to C_N on the P side and reducing the tag to I on the T side. In G the T side already has front H_N(L) and old T in the first child. On the P side expand **only the back** at the root. Match as follows.

* At the root compare H_N(L) to P by the N tag steps.
* In the child compare T to the back print giving Ω, as inputs of level one. Expand the back on the T side and the front on the other. This puts T opposite a raw front giving H_{2N}(L). Join those by advancing L to C_N and reducing the tag from 2N to N on the latter side. The remaining child has two prints giving Ω.

This uses at most N+O(j+1) rounds on each incoming arm with an absolute constant. First expose all controllers and list blocks, using constant work per layer in parallel over copies. Then all indicated changes of tags, including those in disjoint C terms and the new C_N in the comparison to T, run in parallel. In particular the d-step differences at earlier layers do not cost an additional N.

The resulting route at x follows the old G inputs j times and takes the front at T. On U via a it follows the old G inputs j−1 times and then the front of Bⱼ. Via b it follows the old G inputs j times. This follows directly by the given openings, in which a performs the same terminal opening used in the comparison and b changes only earlier tags. The positions persist at every common continuation. At any completion retaining these readings there are two paths out of P to the same term with different G choices at that level. Each costs **at least 2N−O(1)**.

To see this, descend through the agreeing positions. Each time the old call has a literal a wrapper from the pair step. The installation of L passes it to the only old G position. As in (2) and §4, restricting at this very wrapper cannot increase the bound, without spending an installation allowance at every level. Here the j pair levels in the common prefix including the level of disagreement are already exposed at U. At any common completion of the two paths out of U, these pair heads and their selected wrappers persist. No pre-pair comparison is needed on that prefix. At the differing field, install G[P] on both histories and use the common exterior completion of §2. On *each* side some raw front occupies the other reading's old P position. By (2) and its raw consequence this requires at least 2N rounds on that side including the cost of the opposite installation. Only a constant allowance at this last installation is needed.

Taking d large and then j large rules out replacing the sum of the two incoming prices by their maximum plus any fixed allowance for the comparison lengths. This example does not have the protected gate of §3. Its parameter L in the call can advance before the opening, and the front programs deliberately return a spelling of P. In particular this argument does not supply a valid minimizing negative trial.

**Even with a literal installed layer.** Denote the literal pair in F x by F[x]. Take x′ = F[x] and U′ = B₀[U]. Then x′ →* F[U′] by performing a in the two old slots. Also x′ →* U′ by the front installation and b in those slots. Thus neither a pre-advanced front nor two different children are necessary at the initial split. Open P once more for the incoming comparison, following both old inputs with the previous join. Restriction on the first arm at U′ gives the reading via a on B₀[U], with a first old choice followed by the former restricted reading at U. The other reading has the same first old choice with the former b reading at U. The disagreement moves down one level and the price bounds change by at most an absolute constant.

## 6. Limits and resumption

The inert rule removes a source of spurious agreement between the old input and different copies of a single address. It cannot rule out a switch by itself. Under collapse every approved front equals S and hence P, so any two approvals give the first case of §1 at some sufficiently large finite price. No order or sparsity of addresses alone gives an estimate at the required price. One must control the reverse path to a developed trial or avoid completing the two readings with that allowance.

Freeze the proposal that simultaneous return in both fields makes a maximum of the two incoming prices sufficient. The control uses a parameter **in the designated recursive call**, which the gate in §3 cannot carry through a return to literal P. It also shows why the more expensive comparison needs to respect the actual incoming choice. The exact certificate for a possible change of position in G does not resolve the growth on the path to it. The tests here do not give a third class for the original two-list construction, or exclude the merger of its two known solutions.

A next test outside these price estimates is to start from the conditional merger and use the resulting **different closed histories to one term** as a source of a new fixed class. A proof for the version of §3 would have to contradict its upper bound. In particular a change of old position that only rearranges finitely many slots is insufficient. The concrete question is whether a repeated choice can be retained by a single ordinary term whose class escapes both rows even when every one of its finite approximations is absorbed.
