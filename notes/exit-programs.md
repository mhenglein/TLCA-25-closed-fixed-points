# Two equations for a finite exit

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7756262891) · [Checks](../reviews/exit-programs.md)

In the [two-exit approach](two-exits.md#2-one-open-equation) a finite exhaustive fixed set with at least two members would allow us to compute the parity of every finite exit, returning some bit on every infinite run. Could an unbounded computation be hidden from such a procedure? We test this on actual terms. There is a sharp restriction on an attempted queue simulation. Conversely, **arbitrary finite diagrams** of a particular kind can leave parity completely free on an infinite input. These results concern two methods of deciding or encoding exits. The [original fixed count](../research/problem.md) remains open.

Use pure β on finite terms with free names among f,x. Equality means β-convertibility, applications associate to the left, and composition H∘V means H[V/x]. Write C for those T with T[f x/x] = f T. Each T in C either reduces to fⁿ x for some n ≥ 0, or exposes arbitrarily many unary f layers. See [the two paths](delayed-openings.md#1-the-end-of-a-normalizing-computation). The immediate answer x aside, one can find reductions

    p →* f U,                      p →* U[f x/x]                           (1)

with p = T. In this note fⁿ always denotes iteration.

## 1. Keep track of the enclosing copy

If a term normalizes to fⁿ x, it has a selected occurrence of x, the origin of the last variable. Use distinct fresh variables for all free occurrences of x. Reduction respects this change, and confluence gives a unique choice. Use **guard** for a literal subterm f V containing the selected occurrence in V. Count the output layers from 1. Each guard has a well-defined position in the output, even if a reduction duplicates the guard many times. Take only the copy enclosing the last variable. These positions increase strictly from outside to inside.

Here are details of the [binding argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7756586803). Temporarily replace one guard by g (λv.V′) with fresh rigid g and v, binding just the selected occurrence as v. Copies are always renamed apart. A β-step lifts with this change, including under the guard. No redex uses f V as a binder or substitutes for f. Moving an external term into the body leaves v fresh for that term. Moving the guard preserves its scope. Erasing the extra binder and restoring the selected variable projects every subsequent step back. No reduction introduces g by another route. In the decorated normal form the final variable points to a particular enclosing binder. By confluence this is independent of the path. The binder is needed here since an outer and inner copy of the same guard could otherwise carry the same name. Normalizing through an intermediate term proves compatibility with residuals. Nesting is preserved along the ancestry of the selected occurrence.

In a composition of two terms normalizing to unary chains, the lengths add. The selected occurrence is in the inserted term at the selected site of the outer term. Old positions in the outer term are unchanged and those in that inner copy shift by the outer length. To see this, first reduce the outer template with its holes intact and then the remaining filling. In particular left multiplication by f x adds one to every index. Right multiplication preserves the old indices and adds a final guard.

Apply this to (1) when the answer is fⁿ x. Suppose the selected site of U has m guards at positions

    0 = k₀ < k₁ < … < kₘ < kₘ₊₁ = n.

A source guard enclosing the selected occurrence in p must arrive enclosing it on both paths. On the left the position has form 1+kᵢ for 0 ≤ i ≤ m. On the right it has form kⱼ for 1 ≤ j ≤ m+1. Hence j = i+1 and this gap is exactly one. Enumerate candidate sites, check agreement of their origins, and identify the corresponding guards by following their enclosing copies backwards through the paths. In particular if every gap is covered, n = m+1. This conclusion makes no assumption on copying away from the chosen site.

## 2. A queue advance with a guarded parameter

Take finite contexts K,M with one or more holes each, allowing repetitions, and terms L,R. Only f can occur free in these data. Require no literal f application around a hole in K or M, and R syntactically different from f. Test two **reductions**

    L x →* M[R (f x)],              K[L x] →* f (K[M[R x]]).             (2)

They give (1) with U = K[M[R x]]. Suppose L has first weak head abstraction λv.N. In N replace simultaneously all its parameter occurrences outside literal f applications by Ω. Suppose the result is β-equal to N. This permits unused copies there. Then K[L x] either has exit length **one** or runs forever.

If L = R, iterate L x = M[L (f x)] inside K. Every occurrence of x can be placed under arbitrarily many literal f applications. In any finite output some such occurrence must survive with all those guards, a contradiction.

Otherwise both paths out of K[L x] can start instead at K[N[x/v]] and reach the same endpoints. To check this, mark each pending L x and follow copies until erased or contracted at its root. A pending copy stays L′ x with L →* L′. It cannot supply a binder to the outside before activation. No pending copy remains at either endpoint since the immediate operator of every x there is f or R, neither a reduct of L. At activation L′ is a binder. By weak head factorization it is a reduct of the first weak head binder λv.N. Thus we can replay, keeping N[x/v] in each pending place, skipping internal steps and reducing this replacement to the activated body when necessary. No path out of a binder has been reversed.

In a finite output the chosen x in this new source must be guarded. Otherwise making the simultaneous replacement in each N would give a reduction to fⁿ Ω, by doing the same contractions on the surviving branch and erasing the other changes. This contradicts the assumed equality by confluence. In U the selected site has no guard, so §1 forces n = 1.

This [repairs a leading-layer exception](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7756664087). With identity contexts take R = I and L = λv.I(f(I v)). Both reductions hold and the outer f itself is the surviving guard. Even duplicated holes are possible. For any data with K[M[R v]] →* v take L = λv.M[R (f (K[M[R v]]))]. In the first advance reduce inside the guard, in the second reduce the outer K,M,R around it. If only a conversion is required for the second advance, arbitrary n ≥ 1 occur with identity contexts, R = λv.fⁿ⁻¹ v and L = λv.R(f v). The first path is literal, and R (f x) and f(R x) both reduce to fⁿ x.

## 3. An exact test with two equations

For any closed c, even nonnormal, use the following variant of the [A119 example](symmetric-proofs.md#4-an-infinite-case-missed-by-every-directed-proof-on-the-three-variables). The pair P is literal syntax, with fresh s.

    P_c(u) = λs.s c u
    d = λa u.f (a a P_c(u))             D_c = d d
    e = λa u.P_c(a a (f u))             E_c = e e
    B_c,j(u) = D_c (P_c^j(E_c u))       B_c = B_c,0(x).

Regard an unsubscripted argument of B as x when composing. We have

    D_c u →* f (D_c P_c(u)),           E_c u →* P_c(E_c (f u)),
    B_c,j(x) = f (B_c,j+1(x)),         B_c,j(x) = B_c,j+1(f x).

Consequently f commutes with every block. Indeed both f (B_c,j(x)) and B_c,j(f x) equal f (B_c,j+1(f x)). Each block emits forever.

**Reducts.** Every reduct of D_c u has shape fⁿ (D′ P_cⁿ(u′)), with D′ a reduct of D_c, u′ a reduct of u, and each c in the displayed pairs independently reduced. Every reduct of E_c u has shape P_cⁿ(E′ (fⁿ u′)) with the analogous convention. For either driver, before contracting against u one still has the pending application with the two parts separately reduced. If it is contracted, factor through the two displayed head steps. This is weak head factorization up to the first exposed f or abstraction. Equivalently, the binder used at the application reduces from the first weak head binder of the driver, and substitution of a reduct of u preserves the indicated reduction. Under the exposed f or pair the same argument applies recursively, by induction on the size of the final reduct. Pair bodies have rigid head s. This argument permits changes under binders and inside the two halves of a driver.

A pending driver reaches a binder, and cannot itself be the free f. A D driver is distinguished from an E driver by applying to a fresh variable and observing f versus a binder. Also D_c = D_t implies c = t. Apply both to x, expose the first f on each side and join. In the common reduct count the f prefix up to the pending application. There is at least one displayed pair on its argument on each side by the shape just proved, so its first fields give a join of c,t. For E use the first exposed pair directly. Thus the sets of all fⁱ (D_c Z) up to β for different tag classes c are disjoint even with arbitrary Z. A common reduct would have identical pending operators after the initial f prefix.

**Theorem.** For c ≠ t the following are equivalent for arbitrary H on f,x.

1. H = fⁿ x for some n ≥ 0.
2. H commutes under composition with both B_c and B_t.
3. For each a in {c,t} there is a Z such that H∘B_a = D_a Z.

The first implication uses the block equations, and the second is immediate. For the third, mark the inserted copies of B_a on the left of a join with D_a Z. No reduct of B_a is a binder, so a mark can only be copied, reduced inside, or erased. Project it back to x. The join on the right is an f prefix followed by a pending D call. If some mark occupies a suffix of the prefix down to and including that entire call (possibly just the call), it is the only surviving mark. Projection gives H = fⁿ x. Otherwise all surviving marks lie within the operand of the call. Indeed the operator has no x and every reduct of B_a contains x. This also covers no surviving mark. Projection gives H = fⁱ (D_a W) for some W. The latter alternative is impossible at both distinct tags. This proves the [test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7756784475).

There is no promise H ∈ C in this theorem. In particular the two equations detect exactly the finite case on C. Failure of an equation would need to be recognized separately to obtain a decision.

## 4. Every factor inside C

A word consists of r blocks with tags c₁,…,cᵣ and exponents j₁,…,jᵣ, with i₀ layers of f before the first, iₕ after block h, ending in x. All exponents are nonnegative. Put

    b = Σ iₕ − Σ jₕ.

Two words are equal exactly when their tag lists agree in order up to β and their integers b agree. Composition concatenates lists and adds b. For a nonempty list all integers occur. For the empty list precisely the nonnegative ones occur.

For sufficiency raise each j by the block equations until the two words have identical pair counts in every block. Each unit increase adds one f which can be commuted to the front. For necessity read a reduct from outside to the unique free x by §3. At f enter the operand. At a pending D or E application read the driver and enter the last operand. At a pair read the tag and enter the second field. No step can confuse these forms on the path. In particular no pending application has operator f. The D and E advances each add one pair and one f, so b is unchanged and the driver list recovers the ordered tags. Internal reductions of drivers and tags leave these readings unchanged. Apply this to a common reduct.

**Factor closure.** Suppose Q∘R is a word up to β. If R has no abstraction reduct, then both factors are words up to β. Both need x since the result does. Mark the inserted copies of R and join to a reduct of the word. There is a unique free x there. A mark must include it since all free x's on the left descend from the fillings. Other surviving marks might at first seem possible. But an x-free reduct of R would make Q∘R equal to an x-free term, contradicting the shape of word reducts. Thus exactly one mark survives.

It starts at x, at an f layer or at a whole pending D call. It cannot start at a pair or E call since both reach binders. The proper applications on the path within the body of a pair use the locally bound s. A surviving filling moved under that binder cannot have acquired s free. Thus cutting at the mark leaves a word on either side by §3, with the prefix obtained by restoring x. All arguments apply equally when the factors were obtained by β-expansion.

This gives closure under arbitrary factorizations within C, whose members have no abstraction reduct. Even the condition Q[fᵐ x/x] = fⁿ Q for some m > 0 and n ≥ 0 suffices with no assumption on R. Apply the result to Q∘(fᵐ R) = fⁿ (Q∘R). To strip an f from a word equal to f V use its first literal f or expose one by the first block equation, then cancel. The empty word x cannot equal f V.

## 5. A limit on the guard test

Consider a finite diagram with arbitrary spellings of words at the vertices. Include any finite collection of actual reductions, compositions and β-equalities among these terms. Arbitrary changes of presentation and additional factorizations within C are allowed by §4.

Use the following data and constraints of §1.

* Assign equal nonnegative output lengths at β-equal vertices and length zero to x. Assign length one to f x.
* Select an x at every vertex. For its literal guards assign strictly increasing positive indices at most the output length. In a reduction the selected occurrence must descend from the source selection. Each of its source guards must retain its position in the enclosing copy at the target.
* At a literal composition add lengths, compose selected sites and shift the inner guard indices by the outer length, retaining the outer ones. For an equality to a composition include the literal composition as a vertex.

For every such finite diagram and all sufficiently large integers N, there is a solution with length

    b + r N

at every vertex. In particular **no such diagram can force a parity for B_c**, whose actual run is infinite. The same holds modulo any integer larger than one. This is a statement about the displayed constraints, without claiming that any word with r > 0 normalizes.

**Proof.** First use reducts of literal words, with the unique x. Read the path in §4 with weights 1 for f, −1 for a pair, N for a D call and 0 for an E call. The sum is the indicated length. Assign to an enclosing f its partial sum through that layer. In group h of a literal word this is

    h N + Σ_{a<h} iₐ − Σ_{1≤a≤h} jₐ + q

for the q-th f in the group, starting at q = 1. Every D advance adds a new f before the pending D and a pair after it. Every E advance adds a pair before and f after. These preserve all old indices. Reductions inside drivers cannot create a new guard on the path until the application consumes its operand, which is just the advance covered by §3, possibly followed by more advances. Thus reading a further reduct preserves each old index. For a finite collection of such readings the bounds and strict inequalities hold eventually, since successive groups with intervening blocks differ by a positive multiple of N plus a constant.

For an arbitrary spelling reduce to a common reduct with a word. Pull back the chosen occurrence and positions of its guards. The origin and indices are independent of that reduction. To see this, decorate the source as in §1, using occurrence colors first and then a binder for one guard. Join two decorated reducts. Both projections still have the word shapes of §3 and a unique free x when the decorations are removed. The two readings at the join agree by inspection of that one path. In particular the binder enclosing the chosen variable gives exactly the same partial sum there, and old indices persist on each side. Thus the assignments respect every reduction. For composition first reduce the outer template and its fillings to word reducts. In their literal composition path readings concatenate and weights add. This proves the three rules for all vertices at once. Finiteness is used only in choosing a common threshold.

**What the test omits.** An independent check gave a useful control. Track *all* origins of f, even those outside the guard path. In (1) take p = D_c (E_c x) and U = D_c P_c(E_c x). Color every f in the D copies red, and in the E copies blue. Reducing D gives a red f followed by U with the original colors. Reducing E gives the same colored U with a blue f at x. If U normalized to a finite chain, its color word w would therefore have to satisfy red·w = w·blue by confluence. This is impossible by counting. The [head-dependence test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c68aed92082e825337e9e459b0aab56ab3544dc8/notes/overnight-coupled-r2.md#35-recognizing-an-infinite-run-from-two-head-steps) also detects this type of run. Neither test is subsumed by the three rules.

**Next question.** In a general promised computation, can tracking every f origin after suitable reductions always detect failure of one of the equations in §3? A decision on the promise, even if obtained, would leave the unrestricted count open.
