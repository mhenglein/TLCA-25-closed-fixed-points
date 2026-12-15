# Recursive calls with arguments computed from the whole solution

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719985019) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720036915) · [Stronger form](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720089129) · [Review](../reviews/guarded-arguments.md)

**Ordinary result.** If some iterate forgets its state argument openly, deleting state arguments preserves all periodic classes and their return times. Otherwise a closed injection of the whole β-quotient consists of fixed solutions. With a contractive classifier these cases give exactly one and countably infinite, respectively.

## 1. Equations and count

Use pure β on finite untyped terms. Choose finitely many rows i = 1,…,n with n positive. Row i has an ordered list of edges e to rows j(e), possibly empty and allowing repetitions. Choose arbitrary closed terms hₑ. Write Lᵢ(t) for the **literal abstraction** after supplying t to any [C021 classifier](../research/claims/C021.md), with its own closed list parameters. Write [u₁,…,uₖ] for the Church tuple λp.p u₁ … uₖ with fresh p. A single entry may instead be used bare. Empty tuples give I.

    Fᵢ(X) = λs.Lᵢ([ Xⱼ₍ₑ₎ (hₑ s X₁ … Xₙ) ]ₑ)
    Gᵢ(a) =    Lᵢ([ aⱼ₍ₑ₎                ]ₑ).

X and a are vectors, with ordinary simultaneous substitution. Each Xi takes a state s. In particular hₑ may use Xi unapplied, use it several times, or ignore it. hₑ and the inputs may diverge. F,G can each be made one closed operator by reading the projections of a Church tuple and returning a tuple of the right sides. Every periodic point of this operator is a tuple up to β, since it belongs to the image. Projection and packing therefore preserve the counts.

**The test.** Does some p > 0 make every component of Fᵖ(X) a constant function of s, leaving **X free**? This means equality to λs.uᵢ(X) with s absent from uᵢ. It is a c.e. test for a finite open equation.

* If yes, every periodic point is such a vector of constant functions. The map a ↦ (λs.aᵢ)ᵢ intertwines G and F and gives a bijection on their periodic points, since evaluation at I recovers each aᵢ.
* If no, there is a closed injection t ↦ Y(t) from all closed β-classes into the fixed tuples of F. Every partial computable β-invariant integer label total on the fixed tuples is constant on these solutions by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

For the first assertion apply the test at a multiple of the period at least p, with the earlier iterate substituted for X. The equations on constant functions give the rest. The proof of the second assertion takes §§2–4.

In particular let all rows use the same contractive J of [A149](congruence-feedback.md#1-the-condition). One can choose a literal classifier with this property for **any** prescribed c.e. β-stable kernel equivalence, by [the construction on syntax](congruence-feedback.md#3-self-reference-and-exactness). The tuple operator for G is guarded, as its calls are J applied to closed functions of a tuple. A149 gives exactly one periodic class for G. Success then certifies uniqueness, and failure implies the infinite count. No additional closure assumption under binders or extra links in the list are needed.

## 2. A general erasure lemma

First take any finite row expressions Bᵢ(X) with just the displayed unknowns free. Put cᵢ = λb₁…bₙ.bᵢ, Ω = (λx.x x)(λx.x x), and use simultaneous capture-avoiding substitution.

    Dᵢ(v) = λr.Bᵢ[ v v cⱼ r / Xⱼ ]
    V     = λv k.k D₁(v) … Dₙ(v)
    Yᵢ(t) = V V cᵢ (Ω t).

Then Y(t) is a solution by head steps. Let Q be any expression in a fresh z and finitely many vector parameters. Start with each parameter filled by the same Y(t), for a closed t. If a reduction in r parallel rounds loses z, then

    Q(z, Bᵖ¹(X¹), …, Bᵖᵏ(Xᵏ))

has a reduct without z for **every** independent choice of p₁,…,pₖ ≥ r. The X's are independent vectors of fresh free variables. Parameters can be distinguished occurrence by occurrence before starting. The same statement holds with arbitrary closed payloads in place of Ω t.

**Proof.** Give each supplied Y call a mark with row and parameter number. Maintain marks on calls of the form V′ V″ cᵢ u where V′,V″ are reducts of V and u is closed. In one round perform a full parallel development, including inside marks. Then finish the surviving marked head computations through the selector and payload. Calls newly marked inside the selected arm wait for the next round.

Here is the justification of this instruction even after internal reductions. In a reduct of V the selector head k and the λr of each arm persist. The displayed v v cⱼ r in that arm is normal with variable head. Under reductions it can be copied or erased, and it cannot supply a binder. Replacing its tracked copies by the corresponding Xⱼ projects the arm body to a reduct of Bᵢ. In a full development at a marked call the existing redex V′ V″ contracts. All other existing internal redexes are in the two halves or the payload. No new selector or payload contraction is required in that parallel step. The two applications to cᵢ,u keep the whole developed mark an application. Outer steps merely move, copy or erase it. Finishing the surviving heads inserts the developed **second** half in both v positions. The tracked calls there are again of the required form, with their new row and the same parameter number.

Read each marked call as its component of the free vector for its parameter number. After the completed round this reading is β-equal to the preceding reading with every X replaced by B(X). This follows by the projected arm reductions and substitution in the surrounding steps. All marks are closed and the reading uses fresh names under binders. After r rounds the result reads as Q with the rth iterates.

Each round started with a full development. By the [triangle and diamond argument](regular-separation.md#5-the-proposed-general-separator-is-false), after r rounds the term is a reduct of the endpoint of the specified r-round path. Indeed the first competing step can be completed to the full development, leaving at most r−1 steps after that development to join the competing endpoint. Push this rectangle past the extra head steps without increasing r−1. Thus z has disappeared. The reading cannot reintroduce it. Confluence gives a z-free reduct of the stated expression at exponent r throughout. For larger exponents substitute the surplus iterates independently. No estimate subtracts a delay from the cost of an unrelated reduction.

**A general corollary.** For any B whose rows are literal state abstractions, these are equivalent.

1. Some positive iterate is a vector of constant functions of the state, with the initial tuple free.
2. Every periodic tuple is a vector of constant functions.
3. Y(I) is a vector of constant functions.

The first two implications follow by iteration and fixedness. For the converse take Q(z,X) = Xᵢ z. Under condition 3 it has a closed reduct at Y(I). Use the lemma with one large positive exponent for every i, and start from the state binder already present in the iterate. Its body is β-equal to the result of application to fresh z, so loss holds under the binder. This step works in pure β.

## 3. A path with a surviving state

Return to B = F. At any starting row set the state to z. Along a path replace the current state s by hₑ s Y₁(t) … Yₙ(t) at each edge. Try this first with t = I. Call a state lost if it has a closed reduct. Loss persists along every continuation.

Suppose there is no infinite path avoiding loss. By finite branching there is a common depth d at which all states are lost, allowing branches to end early. The finitely many paths of length d have a common bound r on the parallel rounds of their respective witnesses. Use r = 0 if none exist. Apply §2 independently to the d update positions.

Expand Fᵖ(X) for p = d + r + 1. The first update uses the vector Fᵖ⁻¹(X), the next Fᵖ⁻²(X), and so on down to Fᵖ⁻ᵈ(X). They can differ. Each exponent is at least r, so every state passed at depth d can lose z by open reduction. The calls remaining there have operators independent of z. Above that level the only uses of state were inside child calls. Thus the whole result loses z. Equivalently the test of §1 succeeds. This argument expands the outer state binder with its variable free in the body. No η-conversion is involved.

If the test fails, fix an infinite path with no loss at I. It still has no loss at **any** closed tag t. Loss there would transfer by §2 to large powers, hence to the fixed tuple Y(I) by substitution. Also each suffix restarted with a fresh state has no loss. A closed reduct after a restart could be specialized to the original state at the restart point, giving loss on the original path. The converse test is also exact. By §4 such a path excludes a constant Y(I) at its starting row, hence excludes a successful open test.

## 4. Comparing tags on this path

Use the [open payload comparison of A139](fixed-traces.md#2-two-positions-inside-one-output). From a common reduct of Lᵢ(u) and Lᵢ(v) there is a smaller join of u with v or with a literal end of the list. All literal ends are closed. Also a closed reduct of Lᵢ(u) gives a smaller closed reduct of u. Here and below size counts syntax nodes. A literal Church tuple preserves each entry under reduction at its position, since its head is a variable.

Consider all calls Yᵢ(t) s along the chosen path, including every restart as in §3. Use the following head alternatives, by [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284).

* Before consuming the state a reduct still ends in a reduct of s and its operator is a reduct of Yᵢ(t).
* After consuming it the reduct is from the literal Lᵢ on the tuple of next calls. It is an abstraction.
* For the pure term Yᵢ(t), before consuming the payload a reduct still ends in a reduct of Ω t. After consuming it, the reduct is from the literal λs.Lᵢ on the tuple with the state free under this binder.

All pre-consumption terms here are applications. These alternatives rely on the selectors consuming exactly their n branches and on the two literal binders, one for s and one for the classifier output.

No applied call under consideration has a closed reduct. Otherwise take one of least size. Before state consumption its operand would give a closed reduct of the state. After consumption the payload comparison gives a smaller closed reduct of the tuple, hence of the next call on the path. Both are impossible.

Now fix two inequivalent closed tags. Minimize the size of a common reduct over corresponding applied calls along the path and its restarts, and over pure terms at the rows on the path. Corresponding states may be different. An applied comparison before consumption gives a smaller pure comparison by removing the last argument. A pure comparison before consumption equates the payloads, hence the tags by cancellation at Ω. In the other pure case strip the common state binder, restarting with its fresh variable. This gives a smaller applied comparison by the head reductions. In the other applied case the payload comparison cannot lead to a closed end, since that would give the next call a closed reduct. Its direct join gives a smaller comparison of the next calls. This excludes every case. In particular the two full tuples are inequivalent, proving the claimed injection.

## 5. Falsifiers and limits

**A closed pointwise test misses the infinite case.** Take J identifying all closed inputs and one row with a bare call at s. Then all solutions agree at every closed argument. The path with update s ↦ s never loses the state, so the proof of §4 gives infinitely many distinct abstractions anyway. The same happens for the update s ↦ ⟨s,X⟩ using the entire answer X. Conversely a second row constant in its state can force loss at the update s ↦ X₂ s. This update need not lose s at a free X₂. The surplus iterates in §3 handle this difference.

**No decision procedure in general.** Fix the same J and use s ↦ D s where D is a closed computation returning λu.I if a chosen machine halts and having no abstraction reduct otherwise. The standard waiting construction uses a head recursion through successive bounded simulations. In the first case the state is lost. In the second, each iterated application retains its final operand under all reductions, so loss never occurs. Thus success of the open test, and equivalently uniqueness for these examples, is c.e.-complete.

**What is covered.** [C032](../research/claims/C032.md) already handles a single fixed precomposition and a single postcomposition. Here a state update can depend on the solution itself and the next calls can branch. Section 2 does not require classifiers. Sections 3 and 4 need the indicated literal shape. For instance a further payload field containing the current state can keep an outer state alive after all child states are lost. A general computation combining the children can hide the very coordinate used in the smaller comparison. Arbitrary implementations of the same kernel need not supply that comparison. For unrestricted lists, the count for G itself remains at issue. Can the direct comparison be recovered when a row *computes with* its children before the classifier is applied? The [original problem](../research/problem.md) is open.
