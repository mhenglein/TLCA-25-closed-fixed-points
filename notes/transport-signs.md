# Two fixed classes inseparable at every higher power

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841302118) · [Overlap with A014](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841595369) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841758890) · [Same points](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841934356) · [Checks](../reviews/transport-signs.md)

There is one closed injection W, with a computable sequence of distinct closed fixed classes X₀,X₁,…, having both properties below.

* On **all** closed inputs satisfying W x = x it is computable whether x belongs to this sequence and, if so, at which index.
* For **each** m ≥ 2, every partial computable β-invariant classifier defined on all closed inputs satisfying Wᵐ x = x gives the same answer on the entire sequence. Even two of these classes cannot be separated there.

In particular no finite group in place of the group used in [A014](../research/approaches/A014.md) can encode the first test, even for a bit separating X₀ from X₁. This also excludes any computable additive label in an abelian group with decidable equality. The unrestricted group in A014 works. We give a criterion for when a finite group suffices. A variant recognizes the reversed periodic part of any computably presented action inside all periodic classes of one pair constructor.

The second experiment goes in the other direction. A014 and the [singleton test at Ω](rewired-proofs.md) give any prescribed positive finite count on names over the actual β-classes. Even precompleteness can be arranged. A closed λ-projection from an ordinary finite example onto that base is impossible.

Everything uses finite untyped terms and pure β. A classifier takes codes, has discrete outputs with decidable equality and must respect β on its promise. It need only halt there. Equations of terms mean β-conversion, a zero is a term with no abstraction reduct, and ⟨L,R⟩ means λs.s L R with s fresh. These are ordinary proofs. W itself has infinitely many fixed classes. **[TLCA 25](../research/problem.md) remains open.**

## 1. A sequence that is easy to read at period one

Use I = λx.x. Write v Iʲ for j trailing arguments I, including none at j = 0. Set

    A(u) = λz.u(z I),       Dₘ = λd v.d d(v Iᵐ),        m ≥ 2.
    rₙ = λz.n̄,             bₘⱼₑ = λz.Lₑ(Dₘ Dₘ(z Iʲ)),    0 ≤ j < m.

Here n̄ is the Church numeral. Lₑ waits for the partial computation φₑ(e). On a natural answer n it reduces to λh.n̄, and otherwise has no binder reduct. Use the ordinary [waiting program](../research/approaches/A019.md#a-general-waiting-argument), running the step test and exposing the binder only on success. A divergent search has an infinite weak-head run, which excludes a binder by head factorization. The syntax is computable without running the search.

A fixes rₙ and rotates j modulo m. In fact Dₘ Dₘ v = Dₘ Dₘ(v Iᵐ). If the search halts all these states are rₙ. Otherwise their exact period is m. The zero Lₑ cancels in a comparison. In the operand, every reduct has form

    R (z Iʲ⁺ᵠᵐ),       R ::= Dₘ Dₘ  |  λv.R(v Iᵖᵐ),        q ≥ 0, p ≥ 1.

Unfolding adds a binder with p = 1. Opening a binder adds indices, also inside R. No reductions in the final variable spine are possible. Hence a join forces equality of residues, even with unrestricted work under binders.

Let the list of states consist of all rₙ and all bₘⱼₑ. In §3 we choose a normal-generator list J. Its only block of linked inputs, taken up to β, consists of

    ⟨r,B⟩   for the listed states r,    B = λu d s.s (J⟨u,d⟩) (d A(u) d).

The notation J⟨u,d⟩ is ordinary application. Here and below use different fresh names under nested binders. Write K for their common J-value. Put

    W x = ⟨K,x⟩,             Y(r) = B r B,             Xₙ = Y(rₙ).

W is injective by pair cancellation. At every listed r,

    Y(r) = W(Y(A(r))).

Section 2 shows that Y is injective on these states. In particular Xₙ is fixed and Y(bₘ₀ₑ) returns at m. It has exact period m on divergence, and equals Xₙ on answer n.

These statements alone give the second property. Given a classifier separating two X-values at period m, use the recursion theorem to choose e whose program classifies Y(bₘ₀ₑ) and returns an index among the two with a different label. The classifier must halt since the return at m holds unconditionally. The resulting equality contradicts its label. This argument requires no invariance under W itself.

To obtain the first property we must recognize the code on **arbitrary fixed inputs**, including those outside the display and states just described. An enumeration of the Xₙ would only give the positive half.

## 2. Reading one stored argument on a fixed input

Here K can be any closed term. A cell is λs.s C T with C,T arbitrary, possibly using s. Descend into T with s free. For this test the terminal application must have exactly these two shapes

    E = λd s.s C (d U d),          D = λu d s.s H (d V d).

The fields C,U,H,V can use all their surrounding binders. A display of depth j is a reduction to j cells ending in E D. This is the one-slot version of the [arity proof](rewired-proofs.md#2-testing-the-next-call-without-deciding-divergence), using the [cell test](splitting-heads.md#3-a-finite-depth-test). We detail the combination because a loose field may itself contain the entire input.

**Persistence.** E D opens to a cell with last argument D U′ D, where U′ has D installed for d. This pending tail has one preliminary supply, giving a ready application again. All reductions before supply, apart from that supply, affect the copies of D and their fields only, or the supplied operand and earlier fields. Copies can advance independently. A pending application has an application as its immediate operator. A ready application's operator is a binder. Neither is a cell. Each opening adds exactly one cell and retains D up to reduction. In particular a join can be finished to ready on both sides.

**Testing to bounded depth.** If x = W x, it exposes a cell, the first field being K and the tail x up to β even in the open binder context. This repeats at every depth. For a display at depth zero check the naked redexes (λd.M) Q on the deterministic weak-head path up to the first binder. A path to a ready application must pass through one of these stops up to internal reductions, by [exact head factorization](../formal/FrontierResearch/WeakHead.lean). Use these open head tests in order.

1. Require M to expose λs.s C (d U J₁). For the body and the last operand require the indicated head and exact arity.
2. Require Q to expose λu d s.s H (d V J₂).
3. Require J₁ to expose bare d, then J₂ to expose its own bare d.

Each test terminates when reached. If some substitution and supply of extra operands gives a binder or variable head, the original term must reach a binder or variable head, since prior divergent head steps persist. For step 1 use M[Q/d] and its tail. For step 2 that tail puts Q on two operands. Install each consumed operand for the next test, leaving the cell binder fresh. Now J₁[Q/d] must be able to supply a binder as the next operator. After its successful test Q receives its own copy as second operand, so the installed J₂ must likewise supply a binder after one more cell. These are promises for the open tests, with no decision of arbitrary divergence. At a failed stop continue the finite search. At positive depth factor through the first exposed cell, then recurse on its tail. Its bound head keeps both operands separate.

**Unbounded depth.** By confluence find

    x →* U,        x →* ⟨K′,U⟩,        U →* Z ←* W² U

where K →* K′ and use literal cells in W² U. U is fixed. Apply the ordered histories of [Rewired proofs §3](rewired-proofs.md#3-the-depth-bound). Take h at least one and at least the maximum contracted binder word size on U →* Z. A sufficient search bound at U is the largest number of operand edges on a path in any reduct of U in at most 2h ordinary steps. This maximum is finite.

Indeed project the path to Z across a minimum display at depth j, if any. Every display from Z has depth at least j+2 because of the two cells on the other arm. After finishing pending supplies the projection must therefore include two openings with the preliminary supply between them. The first opening uses the first binder history of E, the supply that of D prefixed by substitution at the operator d. Their sizes are bounded by h since projected contractions keep the contracted binder history. The [old operand lemma](splitting-heads.md#getting-an-old-operand-edge) gives at most 2h initial steps to a spelling from which the final operand edge into D survives intact to a display at the same depth. Its hypotheses are the immediate binder operand, persistence until opening and the two bounded histories.

Append this calculation and display to both paths from x. Join with the [noncrossing labels](gate-intervals.md#1-noncrossing-without-a-normal-form) and finish to ready after both terminals have opened. On the path to the right binder count only the operand edge into the tail at each of the first j+1 cells. Opening pulls both a new cell edge and the new final operand edge back to the old final operand edge, via the last d. The intervening supply leaves that last edge alone. No work in the loose fields meets the path. Thus the short arm has one unit on the intact edge, the long arm zero. Above it the common path has total j in intervals shifted by one, just as in the [width argument](splitting-heads.md#4-computing-the-depth-bound). Width greater than one would cross its translate. This proves the bound. Testing at U suffices by persistence and confluence.

**The state.** In an extracted display replace all surrounding cell variables by I. The terminal still represents x since each tail represents x. Read D after these substitutions and put

    R_D(t) = V[t/u,D/d,I/s],          C_D(t) = D t D.

One opening of the terminal now gives x = C_D(t) for t = U[D/d,I/s] in the field notation. From C_D(t), one supply and opening expose one cell. Its first field at s = I is H[t/u,D/d,I/s], and its tail there is C_D(R_D(t)).

In a join of two such codes, finish to ready. The number of openings on each arm agrees, since the cell prefix has a unique length at that stop. The last operands identify D up to β. Install I in all cell variables and put the last operand for d in the visible U field of the left half. This gives equality of the next states after the same number of updates on both sides. The argument specializes ordinary reductions even when loose fields used earlier cell binders. It proves injectivity of Y in §1 since A permutes the listed states, and equal forward powers cancel on periodic points.

For fixed x the comparison of C_D(t) with C_D(R_D(t)) now proves eventual stationarity. Search for the first certified consecutive equality by dovetailing. Its state b satisfies

    b = R_D(b),      H[b/u,D/d,I/s] = K,      x = D b D.                  (1)

Any two such readings agree on D and b by the same join. Conversely a positive result in §3 will force D = B and b = rₙ, which really do give fixed terms. Equations (1) alone need not guarantee fixedness in the presence of free s before specialization.

## 3. Testing the recurrent binder

Use the [normal generators](finite-without-return.md#2-normal-generators) in the [spine-index spelling](closed-images.md#4-what-can-be-damaged-outside-a-packet). With a locally bound a write

    Nᵢ = λh.h Iⁱ⁺¹,            S(t) = λh.t h I
    f₀ = λf g t y v.f f g t (a E(t)) ((f f g S(t) y (g f g S(t))) v)
    g₀ = λf g t.(f f g S(t) (a L(t)) (g f g S(t))) (g f g t)
    Gᵢ = g₀ f₀ g₀ Nᵢ,          Hᵢ(M,T) = f₀ f₀ g₀ Nᵢ (a M) T
    Bᵢ(M) = Hᵢ(M,Gᵢ),           J = λp a.B₀(p).

Bᵢ denotes a stage of the list, separate from the binder B in §1. A finished forest at i is Hᵢ(M,T) with arbitrary payload M. Its tail T is Gᵢ or a forest at i+1 applied to a tail at i. The complete blocks are

    Hᵢ(M,T) →* Hᵢ(E(Nᵢ), Bᵢ₊₁(M) T),       Gᵢ →* Bᵢ₊₁(L(Nᵢ)) Gᵢ.

The prints use substitution for t. Each old wrapper a M is retained exactly once. Completing the blocks at every old stage and terminal, children first, together with full parallel development inside old payloads gives cofinal finished forests. This is the [full development argument](finite-without-return.md#cofinal-finite-forests). Here S(Nᵢ) normalizes to Nᵢ₊₁ by one step.

**The two programs.** At i print one enumerated pair ⟨r,B⟩ and the reference ⟨r₀,B⟩. Each listed state occurs. The block equations give equal list values by expanding once at a root on one arm and at a terminal on the other and transporting back to index zero. Thus take K = J⟨r₀,B⟩. Every payload at every finished advance of this K represents some listed pair.

Uniformly from a program index e build the finite syntax of Jₑ with prints interpreting the closed codes returned by program e on the index and side. The [spine decoder](fixed-endpoint.md#literal-dispatch-and-sparse-addresses) suffices. For instance Nᵢ applied to a counter initially at zero performs i+1 increments by I. Use a state R n = λb.b (λw.R(succ n)) n, with w fresh, and read the counter by λx y.y. Remove the initial increment. Guard applications in the programs by t I, equal to I at every Nᵢ, to make them normal at free t. This uses the [closed term interpreter](../formal/FrontierResearch/Interpret.lean). From e we can also write the syntax of Bₑ using Jₑ. Apply the ordinary recursion theorem to the compiler returning the indicated codes of pairs with Bₑ. It only writes syntax, so at a program fixed point both prints are total on indices. This is [literal self-reference](congruence-feedback.md#3-self-reference-and-exactness) without inspection of arbitrary λ-arguments. We require printed values up to β only.

**The open test.** In (1) keep u,d free in C = H[I/s]. Let θ install b,D. Then Cθ = K. Ask whether C reduces to a finished level-zero forest under λa with at least one payload **literally** ⟨u,d⟩. Allow all other payloads to depend on the local names. The property is invariant under open β. Any further reduct of a witness completes to a forest retaining its distinguished wrapper, since the payload is normal. Apply confluence.

If the test holds, specialize θ and join to K. The surviving wrapper has payload ⟨b,D⟩ up to reduction. This is a listed pair up to β. Indeed complete to a forest using cofinality from K, tracking the old wrapper on the witness side. The [finished comparison](finite-without-return.md#reading-a-finished-forest) places each such wrapper at an actual slot. Here the induction uses normal control terms and a successor normalizing to the next numeral. Both hold for the spine indices above. Thus D = B, b is listed, and R_D(b) = A(b) by the rigid heads in D. Stationarity in (1) leaves only rₙ, with n found by positive search. Conversely at Xₙ the specified B already gives the witness, since its first field is J⟨u,d⟩. Uniqueness in §2 gives the same open test on every reading.

**Deciding absence.** Find a reduction Cθ →* L′ to a finished forest under λa, with L′ obtained by finished advances of K. This exists by confluence and cofinality. Lift this path through simultaneous substitution. In an installed subterm suppress internal steps. When it consumes an argument, enlarge the mark to cover the result and retain the argument on the free head in the lift. Ordinary steps outside the marks replay, also substituting into the retained arguments. Thus C →* R where R is L′ with disjoint subtrees replaced by neutral spines headed by u or d. Under θ each of these masks reduces to the removed subtree, in its full local scope.

Use the [exterior comparison](closed-images.md#reading-blocks-with-holes) on R, **only through its conclusion about control syntax**. Reject a mask outside an old payload or the expression E(t) or L(t) in the first operator of an existing stage or terminal.

* Such a mask cannot supply a binder. Work in its retained arguments can be ignored. At a finished exterior all masks are inside payloads since no other part mentions u,d. Replacing them by inert letters with the needed local arguments preserves this comparison.
* At a stage a head prefix must stop at a block boundary, by the five successive argument counts. The f,g,t arguments pass to the recursive root and must normalize to the literal controls. A cut blocking this passage either persists or prevents a head step. The original supplied generators and index are normal. Successor indices preserve every hole since λh.Nᵢ h I substitutes a fresh variable, erasing nothing. Thus the arguments are intact. With no complete block the first operator must be intact too.
* The old wrapper and suffix pass to the child and tail. A neutral cannot replace the wrapper or its head a. A tail application splits since the stage cannot reach a binder, as one sees by restoring the holes. At a terminal reaching a tail application the three terminal steps are compulsory. Read its smaller right tail first to force the original supplied controls, then its smaller child. A terminal remaining terminal needs intact normal controls. This is the induction on the finished target in the cited comparison. It leaves room for a damaged raw print in the **first** operator only.

In the remaining case take one complete block at every old node of R, children first. The exterior is now literal. Every new slot, even from a damaged print, specializes under θ to a listed pair up to β. Substitute the actual index and the other supplied arguments in the reductions restoring the masks. Old slots have the same guarantee by their origin in L′. There is no requirement that the damaged prints be closed before specialization.

All later prints come from intact controls and are closed. Therefore the test holds exactly when **some slot of this one finite wave** reduces openly to ⟨u,d⟩. For necessity join any witness to the wave, complete on the wave side and use the wrapper comparison again. No closed print can produce that open normal form.

Each remaining slot test terminates. Require a binder, then its bound head with exactly two operands, then the bare free names u and d respectively. After specialization the slot reaches a pair of terms with binder reducts. The first two open tests therefore terminate, and on their success pair cancellation gives the two remaining head promises. A premature free head fails the corresponding open test, even if its installed computation would succeed. This proves the first property on the entire fixed promise.

One can instead enumerate all syntactic choices of H in D with V = A(u) to avoid self-reference. This forces the same update while leaving additional binders in the positive part. The single B above gives the stronger exact membership claim.

### Recognizing a whole periodic action

In fact let σ be **any** computable map on a nonempty space with a numbering and c.e. equality. One can choose a W of this form with a subset of its periodic classes **decidable on the entire periodic promise**, computably conjugate there to the inverse of σ on its periodic part. Neither a bound on return times nor injectivity outside the periodic part is needed.

Use the [representation of a computable action](represented-actions.md#1-the-representation). It supplies a computable embedding a ↦ r(a) by terms with a binder reduct and a closed G with G r(a) = r(σa). Use precisely these r(a) as the state list in §3, and G u in place of A(u) in B. The chart a ↦ Y(r(a)) satisfies

    W Y(r(σa)) = Y(r(a)).

On a σ-cycle this is a reversed W-cycle. Equality between two such codes identifies the states after equal numbers of advances by the ready comparison. Advancing to a common multiple of the two return times identifies their initial states as well.

Given an arbitrary W-periodic x, find a return time m by search. In §2 use m cells in the first comparison, 2m in the second. Every tail remains periodic, with all its first fields equal to K. The shift in the width calculation becomes m, so the bound is m times the old maximum. There are still at least two openings. In detail the short arm counts m units on the intact final edge, versus zero on the long arm. Each common interval above it has width at most m by noncrossing. This is exactly the [m-cell bound](splitting-heads.md#4-computing-the-depth-bound).

After a display at depth j the state after the first opening now represents the tail at j+1. Keep advancing, setting each cell variable to I, up to a multiple of m. This gives a code C_D(t) for x itself. Comparing another m cells gives C_D(t) = C_D(R_Dᵐ(t)), since projection of m tails recovers x. Finishing to ready again gives eventual m-return of the states. Advance by a multiple of m until a certified m-return b. Formula (1) holds with b = R_Dᵐ(b). This reading is unique among m-return states at x by the same comparison and periodic cancellation.

The unchanged open slot test therefore recognizes precisely the periodic codes of the chosen states. On success D = B and b = r(a) with σᵐa = a. The inverse on the positive promise is computable by searching for a matching name. The test is independent of the chosen return time. In particular one can put the [precomplete finite-count action](../research/approaches/A006.md#a-concrete-shift) inside the periodic action of a closed W in this way. This gives a separation from [the other embedding](orbit-returns.md#3-the-entire-periodic-promise-of-the-stream) whose encoded fixed points always receive the same label. It gives no way to eliminate the other fixed points of W.

## 4. What an extension would compute

For the index classifier of §§1–3 the oracles permitting an invariant extension to any specified m-return promise, m ≥ 2, are precisely those computing the halting set. Indeed let e wait for a specified program and report its halting time n. An extension on Y(bₘ₀ₑ) then gives a time bound whenever that program halts. Simulate through the returned bound, interpreting an outside answer as zero. Conversely with the halting set one can decide whether some iterate of x is fixed, then use the first property there, giving an outside answer on all remaining inputs. This extension respects β and W on all closed terms.

For any computable binary recoding nonconstant on the Xₙ, the exact requirement is a binary diagonally noncomputable function, one disagreeing with every defined binary φₑ(e). To see necessity prepare a wait which on diagonal bit i returns an index with that bit. Complement the answer on its m-return. For sufficiency consider binary assignments on all syntax codes respecting β, the W steps and the forced bits at certified fixed inputs. Violations are enumerable and an assignment exists since meeting fixed classes agree. From any extendible finite prefix, failure of either child is enumerable by a finite cover of its cylinder by forbidden prefixes. Give a program the instruction to return the first failing child if found. Evaluating the diagonal function at its index chooses an extendible child. Repeat. This gives the extension even on all syntax.

## 5. Exactly when a finite group suffices

Let T be **any** closed operator and c a computable finite labelling on its fixed promise. A transport w assigns a computable group value to each β contraction between closed terms. On reverse edges invert, and multiply in path order. Require path independence and invariance under placing an edge under T. A transport represents c if w(Tx,x) lies in one specified conjugacy class per label, distinct for different labels. Equivalent endpoints here are joined by closed paths by confluence.

**Criterion.** Such a transport in a finite group exists iff, for some M ≥ 2, c extends to a partial computable β-invariant labelling defined on all x returning at some positive time coprime to M. One algorithm must work for the whole union. It can be required to respect T there.

For necessity let M be a multiple of the finite group exponent. At a return q coprime to M, raise w(Tᑫx,x) to the inverse of q modulo M. The answer up to conjugacy is independent of q by comparison at a common multiple, since each translated path has the same value. It is invariant under T and conjugated on changing representative. Decode the specified classes, giving a default label otherwise.

For sufficiency one can make the extension T-invariant by taking the minimum along a return cycle. Use [A014's finite graph](../research/approaches/A014.md#from-labels-to-words) on literal T-rays, with edge displacement equal to source height minus target height. At each finite stage let g ≥ 0 generate the closed-walk displacement subgroup in a component. If g > 0 is coprime to M, call the extension at a g-return. A walk of displacement g gives one by advancing the finite walk to sufficient height. Such periodic witnesses meeting in a component are on the same cycle, even without injectivity of T. Otherwise take a default label. An already assigned coprime component retains its label since g can only change to a divisor.

Use permutations aᵢ with distinct fixed counts whose pth powers are conjugate for every prime p dividing M. For one pair expand the formal product

    ∏_{p|M prime} (p C₁ − Cₚ)

where Cₖ is one k-cycle, addition is disjoint union and multiplication is simultaneous action on a Cartesian product. Put positive and negative terms on opposite sides with multiplicities. The two sides have equal size and different fixed counts, since only the all-singleton term has fixed points. Raising to any indicated p cancels the two choices in its factor up to permutation isomorphism. For r labels take r−1 copies choosing the positive side i times for 0 ≤ i < r. The one-label case is immediate.

Use A014's rule uₓ⁻¹ aᵢᵈ uᵧ on edges of displacement d. To relabel an old component from i to j one needs only conjugacy of aᵢᵍ and aⱼᵍ. It holds for g = 0, and otherwise a change requires a common prime factor with M. Explicitly with old tree potentials b(x) choose t satisfying t⁻¹ aⱼᵍ t = aᵢᵍ and update uₓ to aⱼ^(−b(x)) t aᵢ^b(x) uₓ. Old values stay unchanged since g divides b(x)+d−b(y). In the combined component assign the new edge by the same rule. Telescoping at a stage containing any finite set of paths proves path independence, invariance under T and the required conjugacy for every displacement-one loop. This proves the criterion.

At W any two Xₙ with different labels rule out this extension by choosing q > 1 coprime to M. For additive transport into **any** abelian group with decidable equality, the sums on q-returns are β-invariant. They give q times the original label on fixed points, so q = 2,3 together force equality of the two labels. A014's general construction remains valid.

These implications concern a given labelling. W has other nonconstant labellings, for example the [width test](splitting-heads.md#2-displays).

## 6. Getting an exact finite count on names

[Earlier test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7841704176). Put Ω = (λx.x x)(λx.x x) and let T x be **literal** Ω x. This is a proper injection by confluence. For any n ≥ 1 use [Rewired proofs](rewired-proofs.md) to label one single T-fixed class P by n and all remaining fixed classes by zero. Take P = D D with D = λd.Ω(d d). By [A014](../research/approaches/A014.md) obtain computable permutation transport on ℕ, acting on the right. At a fixed x the permutation w(Tx,x) has as many fixed elements as its label, and infinitely many cycles of every finite length ≥ 2. All its cycles are finite.

Use raw names (x,k) with x closed and k natural. Over β-equal x,y identify (x,k) with (y,k w(x,y)). The map

    (x,k) ↦ (Tx,k)

is well defined by transport invariance. It maps each fibre bijectively onto the next fibre. Over every fixed base point its fixed elements are exactly the fixed elements of the indicated permutation. Thus the total fixed count is n and proper cycles of every length occur infinitely often. This is a construction on codes. The name equivalence is computably enumerable (c.e.) and cannot be precomplete. The computable raw map (x,k) ↦ (x,k+1) has no fixed point, violating the fixed point theorem for precomplete numberings. That theorem applies even to actions on codes not respecting the equivalence, by instructing a waiting name to denote the action's value at its own name.

### A precomplete version

One can redesign the transport and collapse all sheets over **just** the ray starting at I. This is a whole nonperiodic component since I is missed. The new names are precomplete, meaning every partial computable function can be totalized up to their equivalence. The base is still closed β, with the very same T. Isomorphism of the underlying numberings alone would not preserve the action.

First keep the old base as a core, with its transport, and adjoin disjoint free rays with raw base names tᵢⱼ, j ≥ 0, successor given by increment. Put a full chart of natural sheets at each such name. Arrange for (tᵢ₀,0) to totalize the ith diagonal computation on raw cover names. When a computation halts, trace its output through earlier attachments to a core name or a position of a still free ray. This follows a finite list of literal instructions. Transfer the requested sheet through their chart maps as well. Suppose the resulting name has sheet k.

* If the target is outside the ith free ray, attach that ray by putting tᵢ₀ at the given base name and tᵢⱼ at its jth successor. Map the free chart to the target chart by any computable permutation taking 0 to k. Use the same permutation at every height.
* At position zero of the very same ray, attach to the core I. The two demanded sheets will agree after collapse.
* At position m > 0 of that same ray, attach to P. Choose the chart permutation p so that sheet 0 at the root agrees with sheet k at height m. In right action notation this requires 0 p = k p w(TᵐP,P). For k = 0 choose a fixed element. For k ≠ 0 take k p on a cycle of length m+1 of w(TP,P) and use its mth iterate for 0 p. Extend the assignment to a computable permutation by matching the remaining numbers in order. These choices can be found by search.

Before collapse every chart identifies bijectively with its attachment chart, with equalities and transport propagated up the ray. An unused root can have incoming attachments but is still free. At any finite stage the core and the remaining free rays are disjoint, up to the identifications already described. Thus old transport values are never changed, even at the zero-offset instruction, where the collapse is a separate equivalence. The c.e. union gives computable transport on equal base names by search. Injectivity, inherited transport and absence of new periodic classes follow at finite stages since every equality has a finite witness. This also handles infinite chains of attachments. The old core embeds on points, and its image is closed under predecessors.

After collapse the designated names satisfy all diagonal instructions, which yields precompleteness by compiling any partial computation at each input to a diagonal program. The enlarged base is precomplete too, by lifting a raw output with sheet zero and projecting a totalizer. Both spaces have c.e. equality. The enlarged base successor is proper, still missing core I. Its periodic part and the ray of I coincide with the original ones. Their union is c.e. on either side, with nonempty complement, for instance the core component of λv w.v.

Apply the [equivariant extension theorem](equivariant-numberings.md#2-extension-theorem) to those two unions and the identity of core points there. It gives a computable conjugacy h from closed β to the enlarged base. On names, strip the maximal literal Ω prefix and choose the successor of the previous name at each removed step. That is, with U the enlarged successor, use h′(Tʲx) = Uʲh(x) for stripped x. This gives the same map on classes with literal equivariance. Pull the uncollapsed transport back using h′, then collapse on the original I component. The induced map on sheets is a computable bijection of quotient points, with inverse on names by c.e. search. Thus the desired precompleteness and exact count hold simultaneously.

Changing the transport can matter. As a control, take the original permutations on even sheets, and their action on ordered (n+1)-tuples of distinct elements on odd sheets, with effective bijections to these two sets. The tuple action adds no fixed elements above a fixed base point, and still has infinitely many cycles of each length ≥ 2. Every transition preserves parity. The raw operation (x,k) ↦ (Tx,k+1) has no fixed point even after collapsing arbitrary fibres away from fixed base points.

## 7. Why a closed projection fails

Suppose P,F are closed with

    P(F x) = Ω(P x)      for every closed x.                               (2)

If even one P y lies outside the image of some positive power Ωᵈ, then F has **countably infinitely many fixed classes**. This excludes a closed P onto the base of §6, regardless of the effectiveness of the charts.

Here a prefix of length j means j applications of literal Ω on the rightward path, with any tail. This persists under reduction, and a closed term lies in the jth image exactly when it can expose this prefix. Use this one-successor version of the [delayed seed](orbit-returns.md#4-what-the-fixed-field-must-contain). Choose Q closed normal with Q I →* F by guarding applications of F with a fresh parameter. For h ≥ 1 put

    Dₕ = λa₁…aₕ₋₁ r q.q I (r Iʰ⁻¹ r q),
    R = Dₕ Iʰ⁻¹ Dₕ,         Xₕ = R Q.

Then Xₕ →* F Xₕ. At R, h compulsory head contractions give λq.q I (R q). Mark R **without Q**, also marking its successor as soon as it appears. Each intermediate phase before completion has a single redex and is an application whose immediate operator has a binder reduct. None is a subterm of Ω. At h = 1 this follows from the displayed binder body, which differs from λx.x x.

In p parallel rounds no lineage can complete more than k = ⌊p/h⌋ successions. Copying and erasure preserve this upper bound since only pre-existing redexes contract in a round. Read a phase with i completed successions as Uₖ₋ᵢ with

    U₀ = λq.y,           Uⱼ₊₁ = λq.q I (Uⱼ q).

Phase steps preserve this reading, including the step exposing a new binder. All other steps replay through substitution since pending marks are closed applications. Thus the initial reading in P Xₕ is P(Uₖ Q) = P(Fᵏ y). A displayed Ω prefix persists in the reading. A pending mark can neither sit inside Ω nor cover a whole prefix node, whose immediate operator is a zero. Consequently a prefix of length j reached in p rounds forces j < k+d by (2) and Ω cancellation.

On the other hand each Ω-fixed class V admits a constant b such that its jth prefix costs at most bj parallel rounds at one representative. Take the cost on V's arm of one join to Ω V. Iterate by the [parallel rectangle](join-cost.md#1-what-changes-when-we-apply-f), translating the comparison under successive Ω prefixes. Changing representative adds a constant independent of j. Thus if P Xₕ belongs to that class, h ≤ b. The fixed P Xₕ cannot lie in finitely many classes. Choosing successive h above all previous one-join costs gives an effective sequence of inequivalent solutions.

The same argument works with any zero Z having a representative whose reducts omit at least one literal closed subterm. Use the two-successor seed in the cited delayed argument. Every pending mark can then generate that missing subterm. Use reducts of the chosen representative as prefix operators, still zeros.

### Even discrete fibres cause trouble

There is another obstruction at one fixed base point without any intertwining hypothesis. For **any** nonidentity closed surjection P there is an Ω-fixed t such that equality on P⁻¹(t) contains a computably embedded copy of all closed β. In particular no such projection can present the fibres of §6 via a computable bijection on names, even ignoring the lifted action. In those fibres equality is decidable for each given base class separately, by comparing with a fixed base spelling via transport, or trivially on a collapsed fibre.

Indeed P z on a free variable must expose z A₁(z)…Aₖ(z), k ≥ 1. Its outputs include a binder and a zero, ruling out divergence and an open binder. The bare head would give the identity. Use a normal list J as in §3 but linking **all** closed inputs. Then J⟨z,v⟩ at free z is injective in closed v by the [open list kernel](open-payloads.md#1-applied-labels). No pair with that free first projection can reach a closed endpoint. Put

    D = λu d.Ω(d u d),          E(t) = D t D,
    Y(v) = λz₁…zₖ.E(J⟨z₁,v⟩).

E is injective even on open inputs by [one-slot comparison](rewired-proofs.md#4-all-fixed-classes-within-an-arity), and Ω fixes every E(t). Thus Y is injective by comparing under the binders. Yet P(Y(v)) has the single fixed value E(J I), since the first supplied argument is closed. A decision of equality in this fibre would separate inequivalent closed β-classes by a total computable invariant, impossible by precompleteness.

### Limit of the prefix argument

One cannot simply count reducts of an arbitrary zero Z as prefix operators with the same bound. Fix h and use ternary projections p₀,p₁,p₂. Set

    P x = (x p₀) ((x p₁) (x p₂)),
    F x = λb.b Z (x p₀) ((x p₁) (x p₂)).

P is onto by two ignored binders, and P(F x) = Z(P x) openly. Arrange Z →* Xₕ p₁ literally, using the very code Q for this F. To do so put

    Q(t) = λj x b.b (j (j t I) t) (x p₀) (j (x p₁) (x p₂)).

Take A = λi t.(Dₕ Iʰ⁻¹ Dₕ Q(t) p₁) with each application on that displayed outer spine guarded by i, replacing L M by i L M. The components Dₕ,I,Q(t),p₁ are untouched. A is normal. Put Z = A I A and Q = Q(A), also normal as a code. Then Q I →* F. The initial two steps at Z and removal of the guards give the required expression. Z is a zero. In weak-head order the identity guards let the call run on p₁, which selects Xₕ p₀, and the next call selects I (I A I) A, returning to Z. All these steps retain a pending operand or an active head redex. In particular Xₕ p₀ is also a reduct of Z.

One step at P Xₕ already exhibits two layers with operators Xₕ p₀ and Xₕ p₁, both reducts of Z. At h > 1 this violates j < ⌊p/h⌋+1 with p = 1 and d = 1, using a preimage of I for y. This defeats the prefix estimate. It does not address a test which also constrains the terminal operand of a join.

**Next test.** Can an actual finite exhaustive list force a computable separation on any higher return promise? Sections 1–5 rule out deriving this just from effective recognition, even of two exact singletons on every fixed input. Sections 6–7 rule out a closed surjective projection in that construction. Neither conclusion counts the fixed points of an arbitrary closed operator.
