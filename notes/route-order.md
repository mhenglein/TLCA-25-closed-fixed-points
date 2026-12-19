# Prescribing finite routes in the tagged list

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858658940) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858818384) · [Checks](../reviews/route-order.md)

In [Meeting prefix](meeting-prefix.md) the upper bound is two closed fixed classes for a particular program, even if the two proposed points merge. Can the order of all the slots, or a common finite prefix of the protected route, prevent a merger? The following are ordinary arguments in pure β, including divergent terms and reduction under binders.

* At the default S, one β conversion can match two finite families of finite routes exactly when the common prefixes and **signed gaps** of §2 agree. At a different fixed class every conversion back to the starting term preserves one whole infinite route.
* At any finite list of spellings of S prescribe a finite route on each. There is **one open reduct of the operator** and **one common reduct of the spellings**. The latter has a literal return using the former. On each starting spelling this gives a negative certificate following the requested choices. Even the squares can be the same at every repetition. The prescribed routes may differ on repeated copies of the same input.
* If P and S merge, at **literal P** a single frame suffices to follow the canonical P route for exactly k choices and then disagree, for every k ≥ 0. Each comparison passes the negative test. The canonical route itself cannot be the repeated route of any negative certificate.

Thus the ability to follow **every finite prefix**, even in the controlled way in §4, is compatible with failure on the infinite route. We do not know if the merger happens in the program admitting just the negative trials. Its count and [TLCA 25](../research/problem.md) remain **open**.

## 1. Inputs and routes

Use the [tagged syntax and two-pass call](meeting-prefix.md#1-a-tag-with-a-known-origin). Write I = λu.u, t₀ = λh.h I and s(t) = λh.t h I. At formal p,q and local a use

    G(t) = q p q a t,                     H(t,x,v) = p p q a t (a x) v,
    B[x] = λa.a D (H(t₀,x,G(t₀))),
    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v),
    g = λp q a t.H(s(t),U₀(t),G(s(t))) G(t).

Install p=f, q=g. The operator is F = λx.B[x]. Here D is the closed normal tag of the cited construction. The results on order need only the following properties of that construction.

1. S →* B[S] and each raw print V(t) or U₀(t) at an actual index represents S. In particular this holds **before separation** by opposite expansions and the certified fixedness proof on every successful trial. For the repeated comparisons take Z = U₀(t₀) literally. Its first field is already present, Z = B[W], with W =β S since the back prints the fixed S with padding. The ten initial layers are more than necessary.
2. Use the [finished fields and their completion](nested-cuts.md#1-the-list-and-the-new-terminal). The wrapper a x is one token with payload x. A node is a stage with its token and an ordered list of children at the next index, encoded down the right spine of its tail, ending at G. A front replaces the root token by a fresh one and moves that old token into a new first child. A back appends a new last child with a fresh token. Both new children start childless. Other children persist. The moves are six and four head steps respectively, with index normalizations as needed. One can do them without changing any old payload.
3. Every spelling of S has a finished field reduct. In every such reduct all payloads represent S **openly** in the surrounding names. Indeed join to B[S], finish, and use persistence once for each old wrapper. The same argument at any fixed x gives x or S as the only possibilities. If x ≠β S, exactly one payload represents x. It comes from the old x in B[x]. This applies to arbitrary finite presentations, since a common reduct of two finished fields can be further completed from both.
4. A finite route chooses one wrapper in each of a finite sequence of nested finished fields, continuing inside the chosen payload. Use the [additively labelled agreement and transport](key-feedback.md#4-routes-under-a-directed-bound) as applied to this list in [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices). At a contraction add the application and binder weights plus one to the result and each replaced variable weight to the corresponding inserted root. Work up to agreement at a common labelled completion. A finite number of routes on one spelling can be exposed together. Take successively common labelled completions of their witnessing reductions and finish the exteriors, preserving selected wrappers. At a shared wrapper continue inside its one payload. Persistence and reflection hold because the head of an old wrapper persists exactly once and has a unique earlier path. Transport along a specified path is bijective, with inverse given by prepending the path, and can be composed along finite zigzags. No independence of the zigzag is assumed.

An infinite route is specified by compatible finite prefixes. In particular if a closed fixed x differs from S, the choice of the x payload at every depth is a well-defined infinite route on each spelling. Each step of any conversion respects that route, by the unique choice in item 3. No effectiveness of finding this route is claimed.

## 2. Exact order at a split

At a single field name a token by the positions on its path in the ordered tree, with children numbered 1,2,…, padded on the right by infinitely many zeros. Thus selecting a node's own token puts 0 there. For an ordered pair of different tokens record the **first coordinate of disagreement**, starting at zero, and the **second value minus the first** there. For two finite routes record the lengths and the length of their common prefix. In the first field where their selections differ, if any, also record this signed gap with its coordinate.

**Theorem.** Give two finite indexed families of finite routes, on spellings x,y of S respectively. They can be matched simultaneously by transport along a single conversion x =β y iff lengths and all ordered pair records agree between the families. A single join suffices. In particular every finite route can be sent to every other of the same length by a loop at one spelling. Two distinct slots at a split generally cannot be interchanged.

**Necessity.** Compute the records in a joint presentation. A front at a node translates the next coordinate of every token there by +1, including zero, keeping the remaining coordinates. The previous root token now has zero suffix in the new first child. No token elsewhere changes. A back fixes every old address. Hence the records persist, whether the moves are above, at or below the first disagreement. This proves independence of joint presentation by taking a common labelled completion. For transport over a reduction make the comparison in a completion reached through that reduction. This proves necessity also for the inverse and compositions. Mere preservation of the relative order would miss both the coordinate and the size of the gap.

**Alignment in one field.** Take any finite nonempty number of finite trees, each with the same nonempty set of distinct marks on tokens, at most one per token. Suppose their pair records in that field agree. We can extend the trees to one shape with each mark in the same position throughout. All marked positions can be leaves.

At the current node take the next indices of the marks, taking zero at the node itself. Their pair differences are independent of the tree. Indeed they are zero until the recorded first disagreement and at it they are given. Thus each vector differs from a reference vector by a constant. Add fronts independently so all vectors agree and all indices are positive. This is possible by choosing a sufficiently large common translate. Pad to the same number of children by backs. Continue in each child with marks. For termination one may fix in advance a common depth strictly greater than every original mark depth. On descending one level, a mark still below the current root has consumed one old address digit. A mark already at that root has gone into a new childless node. A mark at a childless node can be advanced similarly at every remaining step. Thus at the chosen depth every mark is at a leaf. In subtrees without marks use backs to reach a common shape, taking the largest existing arity and recursing inside the original children or empty leaves. Each of these procedures is finite. With just one mark the shape alignment works without any hypotheses on positions.

**Sufficiency.** Expose each family jointly. In a field group the continuing routes by their next selection. The partition is the same on both sides and the distinct groups have matching records. Align their tokens as above and recurse inside them for the remaining lengths. This uses only finitely many levels. Wherever no further choice is imposed take a common reduct of the corresponding payloads. They represent S by §1, so one can use a closed common reduct by including S itself in the finite join. Normalize the indices and use the same local binder names on both sides, fresh throughout. The resulting syntactically equal terms give the required arms. Transport sends each finite route to the specified one by the construction of the join. Zero lengths and identical routes impose no extra mark.

A version for **infinite routes with displays** holds if P =β S. End a finite route at literal P by reduction and continue with P's canonical old choices. Use these routes on both sides. Record equality or the first disagreement of each pair, including the gap as before. The criterion is again exact.

Indeed these routes are preserved under specified transport by [projection of displays](release-balance.md#1-the-terms-and-the-paths). A parallel round can require another opening at the terminal, and prepending a path costs no extra opening. Expose on each side joint prefixes through every first disagreement, using at least one field. Each remaining group now carries a single infinite route. Its tail in the exposed payload still admits a display. To see this project the original display into the joint presentation, continuing through as many canonical openings as necessary. The selected wrappers already present survive, so restriction to the payload gives the required display. Align the common prefixes as for the finite theorem, leaving these particular payloads alone. At each paired terminal group extend both displays to a common length using canonical openings. Align each new pair of single choices by the one-mark construction, leaving the final literal P intact. There the continuations agree. Only finitely many choices were used to build the join. This argument provides no criterion for arbitrary infinite routes without a prescribed terminal.

## 3. One frame for many returns

Write T[z] for a finished field with one specified payload replaced by a fresh variable z occurring just there. Require the other payloads to be closed. Powers mean literal nesting and T⁰[z] = z.

**Theorem.** Let x₁,…,xₙ be closed spellings of S with n ≥ 1. On each xᵢ prescribe one arbitrary route of finite length kᵢ. Put h = 1 + maxᵢ kᵢ. There is one T satisfying

    B[z] →* T[z] openly,       Z →* T[Z],       xᵢ →* Tʰ[Z]                (1)

such that the specified positions along T carry the requested kᵢ choices on the last arms. In the second reduction the selected Z is a new back from address zero, untouched from its birth. At U = Tʰ[Z] one has U →* T[U] by just the second reduction on the deepest Z.

Here the arms from the xᵢ are **separate**. Even when xᵢ = xⱼ literally they need not be the same path or carry the same weights. If the prescriptions differ they may transport different routes to the same positions of the common term.

**Proof.** On each xᵢ expose the requested finite route, by an actual reduction. At its last payload, which still represents S, expose one more finished field and take a back at its root terminal. This generates the literal Z since the root index is t₀. Mark the resulting new wrapper and the kᵢ previously selected wrappers. Include two further fields in the following construction.

* At B[z] mark its old wrapper.
* At Z = B[W] take one back at its root and mark the new wrapper containing Z. In particular the remaining old W represents S.

Use §2 with **one mark per field**, aligning all these individual fields simultaneously, including those at different depths. There is no pair condition. Work in each exterior without reducing the selected payload. Thus an inner field being aligned moves whole inside its enclosing wrapper. All selected positions now have the same address in the same finite shape. At any other position take a common closed reduct of the corresponding finitely many payloads, including S in their join. This works even when spelling a payload required enclosing names. In the open arm z occurs only in the marked wrapper. Normalize indices. This gives one and the same T and actual reductions

    B[z] →* T[z],             Z →* T[Z],             xᵢ →* T^(kᵢ+1)[Z].

Complete the shorter powers to h by using Z →* T[Z] in the last slot. The original wrappers stay put relative to the designated paths. All choices here can be found effectively on the promise, for example by finite joins and search. No program deciding the promise is used.

### The actual negative certificate

Use the comparison and repeated squares of [Meeting prefix §2](meeting-prefix.md#2-finite-data-and-repeated-choices). Write bᵢ for the last arm of (1), p for U →* T[U] as above. Supply

    aᵢ = bᵢ followed by p,               B[xᵢ] →* T[xᵢ] →* T[U].

In the right arm substitute xᵢ in the open reduction, leaving it intact, then use bᵢ. The restriction to the old xᵢ is literally bᵢ. The other payload paths are the actual paths from the raw prints in the open reduction.

At each repeated square the upper path is bᵢ followed by p, the left side bᵢ, the bottom p and the right side the identity. Both composite paths agree even with labels. The right restriction to the indicated U is the identity. Thus the next square is the same, with the permitted reset between squares. In particular the repeated route at xᵢ transports over bᵢ to one selecting the given positions in the h layers of U. Its prescribed initial kᵢ choices follow by persistence.

For clarity, take the early cuts on these paths, retaining the exact remaining reduction as in that trial. For the first h choices the successive early terms are

    Tʰ[Z], T^(h−1)[Z], …, T[Z], Z.

Indeed all earlier fields are already finished and p only extends the deepest Z. On dropping a layer the remaining path just adds the missing copies of T at the bottom. Once at Z the path to the next finished field starts by the very reduction Z →* T[Z] in (1). Its selected wrapper comes from one full back at G(t₀), moving only by front blocks at lower stages. Use the six-operand stage stops after each required number of fronts and the four-operand terminal stops after the required backs. On the Z arm schedule all root fronts before the marked back from the outset. They pass the entire old tail once and the back uses the same t₀, so this gives exactly the planned tree and marked position. Subsequent fronts pass the marked wrapper whole. No generator or numeral normalization enters the selected raw. Consequently the early payload is Z again. Any later additions at that payload supply just the remaining path to U. This verifies the cuts also for repeated choices beyond h. Equivalently, after j cuts the remaining path adds min(j,h) copies of T from the deepest Z in T^max(h−j,0)[Z].

Every early input is a literal abstraction, so cannot reduce to the application P. Take any m ≥ 2, compute the word bound and the finite allowance on U as in that trial, and provide the squares and cuts through the required length. No estimate of how large the allowance is needed for existence. This constructs an actual negative certificate. In particular, at the program accepting all those certificates, a closed term admits one **iff** it represents S. The other direction uses the supplied fixedness proof and opposite expansions at the address of its trial. The proof does not use xᵢ ≠β P.

## 4. A split after any number of canonical choices

For a front and a back write C(u,v) for the normalized two-slot field

    λa.a D (H(t₀,u,H(t₁,v,G(t₁)) G(t₀))),

where t₁ is normalized s(t₀). Here is a test for a merger using the smallest shape with two distinct positions. There is a closed R and a T[z] = C(R,z) such that

    B[z] →* T[z] via a front,
    Z    →* T[Z] via a back,
    P    →* T[Z] via its prescribed opening and a back                   (2)

iff P =β S. In these arms only the root payloads need further reduction after the specified blocks and index normalizations. Indeed those payloads are respectively V(t₀), W and P. A common reduct exists precisely under the stated equality. This test at one address does **not** give a bound on finding R.

Assume the equality. Fix this R once. For any k ≥ 0 first take the prescribed opening of P followed by the open arm of (2) on the old P. Repeat k times, then take the last arm of (2). This gives b from P to U = T^(k+1)[Z]. Apply the square and early-cut proof of §3. It works with this b because all k+1 initial fields are already present and the return on Z uses a fresh back. In the first k layers the selected **child** carries the old P. In the last layer the old P instead supplies the **root** payload, the child carrying the new Z. Thus the repeated route agrees with the canonical route for **exactly k** choices. The first disagreement always has signed gap +1 at coordinate zero, measuring from the canonical choice to the repeated choice.

Conversely the canonical route itself is impossible as a repeated route of a negative comparison at P. It belongs to the set of displays to P, with depth zero. Transport over the path b of an arbitrary comparison would give a finite display on U agreeing forever with its repeated route, contrary to [the meeting bound](meeting-prefix.md#3-proof-of-the-prefix-bound). The distinction between arbitrary finite agreements and one infinite agreement therefore remains even with the same template T in (2) for all k.

**Control.** In the [one unfiltered seed example](meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed) the seed is a padded power of P certified fixed by the prescribed opening. Opposite expansions identify it with S, so (2) applies. All the hypotheses on the printed payloads and the literal default Z hold there. Even if the program does not enumerate the new comparisons, their finite paths pass the stated local test. This gives genuine instances with a merger where the finite and infinite conclusions differ. The same applies if a front is reserved for P itself and all other trials use only the negative test. Neither control supplies a negative test **in advance** to authorize its seed.

## 5. The finiteness restriction on families is sharp

The [infinite family test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7858875482) already fails for **one choice per route**. At B[S], let rⱼ be the token supplied by the j-th back at the root, j ≥ 1. Let sⱼ be the token supplied by the first back inside that child. Thus their addresses in a joint presentation using only these backs are

    rⱼ = (j,0,0,…),            sⱼ = (j,1,0,…).

All the pair records agree between the two indexed families. Each finite part admits one matching conversion by §2. But no one conversion matches them for all j.

Here is the additional restriction on a finite conversion between literal fields B[x], B[y]. For some integer c, every sufficiently late root back j on the first side matches back j+c on the second side, **without a change of choice inside that child**. In particular rⱼ maps to rⱼ₊꜀ in the second field. A zigzag can be replaced by a join with the same transport. Replace two arrows going out of a common source by a labelled common completion using the same source weights. The transports around that square agree by the definition of route and the reset rule. This eliminates one change from backwards to forwards after composing successive like arrows. Finish the field by a common extension.

Consider one arm from a literal field to that finished endpoint. Factor out the root fronts, then read down the old tail, using the [finished-target argument](finite-without-return.md#reading-a-finished-forest). The head steps to the six-argument stage stop give a finite number of front blocks. A child application in the tail persists with its two components reducing separately because its operator has no abstraction reduct. The old terminal G(t₀) supplies the remaining children by four-step backs. At a nonempty target a shorter stop cannot work, since the immediate operator at the earlier stop can still reach a binder. At the final G(t₀) no further full back is possible. All the exchanges here preserve transport by the labelled substitution squares. In particular the root terminal, initially on a **normal** index, is passed as a whole exactly once by each root front. Only the backs on that tail supply its successive terminals.

Write b,b′ for the numbers of these backs on the two arms. Append l ≥ 1 further backs at the root of their common endpoint. The last new child has as original token the one at back b+l on the first arm and b′+l on the second. Indeed on either arm commute all those backs before the root fronts and before work in earlier children. Moving the old tail past a front is substitution at its single occurrence. The back put at its end is unchanged. At the original literal field this gives exactly the initial sequence of root backs, followed by work leaving that last child intact. The exchanges can be done on each arm separately with inherited weights. A choice inside that child made after the join is therefore the corresponding choice on both arms. This proves the claim with c = b′−b. No rⱼ₊꜀ is sⱼ for sufficiently large j, as witnessed in the joint presentation by backs. This proves the failure.

This limitation needs no merger. Under a merger it also gives a computable counterexample with a countable family of **infinite** displayed routes. Extend each choice by any display on its payload and then by the canonical P choices. Such a display is obtainable by proof search since every payload represents S =β P. The first choices still obstruct simultaneous matching.

## 6. What remains

The signed gaps, aligning a finite number of routes, demanding the same frame at every repetition, and increasing a finite agreement length each leave the authorization problem. Using the countable obstruction would require **one** comparison acting on an infinite family with the specified mismatches. Exhausting the fixed classes has yet to force such a comparison.

Can a first proof of a join in (2) depend only on entries whose own comparisons had already supplied such a join at strictly smaller cost? The construction of (2) **from** a merger uses the merger in its root payload. It gives no such decrease.
