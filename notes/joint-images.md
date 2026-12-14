# What two simultaneous fixed-point equations can express

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7693281838) · [Lean](../formal/FrontierResearch/JointImages/Main.lean) · [Checks](../reviews/A105.md)

## 1. A fixed first equation and a variable second equation

There are closed f, U, k such that f and every U t are injections on closed β-classes and each has countably infinitely many fixed classes. For every computably enumerable β-closed predicate P there is a closed t with

    im f ∩ im (U t) = S(f) ∩ S(U t) = { ⟨v,k⟩ | P(v) }.                    (1)

Here S denotes closed fixed classes. Equality is β alone. Write ⟨v,k⟩ for λs.s v k, and L,R for Church projections. Thus L decodes the answers. All finite common counts, including zero, occur. The [Lean theorem](../formal/FrontierResearch/JointImages/Main.lean) uses [Histories.Search](../formal/FrontierResearch/Histories.lean#L63), an internal finite-certificate presentation. It proves the counts without a hypothesis from an external partition theorem.

Section 4 supplies the two rows from [C027](../research/claims/C027.md) **when both equations are imposed**. In §5 a single operator with a finite fixed set cannot even have two solutions from which the two answers in one example are recoverable. Neither statement settles the single-operator problem.

## 2. One exceptional equivalence class

For an inhabited enumerable β-closed predicate W let C satisfy

    C x = C y    iff    x = y  or  (W(x) and W(y)).

To get C from [C021](../research/claims/C021.md), enumerate all successes, repeating a known member if no answer is ready on a trial. Advance to the next trial at each level, use its output as the first address and always use trial zero's output at the other address. The edges remain inside W and connect every member to the same one. The least equivalence gives exactly the stated kernel. This works for ordinary computably enumerable predicates on closed syntax stable under β.

[Block](../formal/FrontierResearch/JointImages/Block.lean) implements the list for a Search. A trial decodes a tree and a proposed certificate. [Interpret](../formal/FrontierResearch/Interpret.lean) interprets the tree as an application tree over one fixed combinator, covering representatives of every closed β-class. Its syntactic code is available to the checker. A failure returns a known member. Every certified tree occurs by [EnumData](../formal/FrontierResearch/EnumData.lean#L202). β-closure transfers membership across representatives.

An arbitrary P can now be written as a single equation a v = b v. Use

    W(w) iff L w = e₀ or P(R w),

where e₀ = I and e₁ = λx.x x. The dummy d = ⟨e₀,I⟩ always belongs. Compare C ⟨e₁,v⟩ with C d. Their inputs are different by projection, hence equality holds precisely for P(v). This avoids deciding emptiness.

## 3. The self-reference

Use §2 again for one **fixed** predicate independent of P. On input w set

    t = L w,      H = L(R w),      x = R(R w),
    a = L(R t),   b = R(R t).

Accept w iff H x = x and a(L x) = b(L x). Search for two finite conversion proofs. Acceptance is invariant under β. The following w₀ is accepted.

    tag(i,a,b) = ⟨eᵢ,⟨a,b⟩⟩,      t₀ = tag(0,I,I),      w₀ = ⟨t₀,⟨I,I⟩⟩.

Let J be the one-block classifier for acceptance and k = J w₀. Use the identity case of the [C010 lift](../research/claims/C010.md) to define a single closed family U with Hₜ = U t satisfying

    Hₜ x = ⟨L x, J ⟨t,⟨Hₜ,x⟩⟩⟩.                                         (2)

For a fixed point combinator Y take U = λt.Y(λh x.⟨L x,J ⟨t,⟨h,x⟩⟩⟩). The parameter Hₜ is a term passed to J. No quotation or test inside Hₜ reads the syntax of an arbitrary argument.

For every closed v, choose a fixed point r of λu.J ⟨t,⟨Hₜ,⟨v,u⟩⟩⟩. Then x = ⟨v,r⟩ is Hₜ-fixed. This gives infinitely many classes, by taking the distinct normal v of [C001](../research/claims/C001.md). If t = tag(i,a,b) and a v = b v, the very input to J in (2) is now accepted. Thus r = k and ⟨v,k⟩ is fixed. This order of proof matters. Assuming that ⟨v,k⟩ is fixed to justify the label k would be circular.

Each Hₜ is injective. If Hₜ x = Hₜ y, the raw arguments of J either agree, which gives x = y by projection, or are both accepted. In the latter case both x,y are fixed, so again x = y.

Finally take f = Hₜ₀ and the other parameter t = tag(1,a,b). If f x = Hₜ y, the two raw arguments cannot agree by the different tags. Acceptance of both gives

    x = f x = Hₜ y = y,      a(L y) = b(L y),     y = ⟨L y,k⟩.

Conversely each ⟨v,k⟩ with a v = b v is fixed by both by the preceding construction. This proves (1) using §2. The argument includes every closed x and y. [Test](../formal/FrontierResearch/JointImages/Test.lean) constructs the search and [Lift](../formal/FrontierResearch/JointImages/Lift.lean) proves the crossing and the converse. Neither C010's partition hypothesis nor a restriction to canonical fixed points is used.

## 4. Rows

Choose P on Church pairs. Get a,b by §2 and take

    Q y = U (tag(1, λv.a⟨L y,v⟩, λv.b⟨L y,v⟩)).

Thus the common fixed classes of f and Q y are exactly the ⟨v,k⟩ with P(⟨L y,v⟩). This holds for every closed y simultaneously. Given arbitrary closed p ≠ q, make P the union of the classes of ⟨p,p⟩, ⟨p,q⟩ and ⟨q,q⟩. Put A = ⟨p,k⟩ and B = ⟨q,k⟩. Projection separates them and gives

    S(f) ∩ S(Q A) = {A,B},        S(f) ∩ S(Q B) = {B}.                      (3)

[Rows.simultaneous](../formal/FrontierResearch/JointImages/Rows.lean) checks both directions on all inputs. The [C027](../research/claims/C027.md) chain applied twice, once with the constant row λy.f and once with Q, has the same common solutions as the cut words. Indeed for positive length, a solution of both must be a pair. Project its head and tail and apply the two row tests to the head with the same previous letter. Both tails continue at the same head, up to β. Conversely both chains fix each valid pair by the step equation. At length zero both require I. Starting with A, length m therefore gives m+1 common classes. This last induction is ordinary. [Main.every](../formal/FrontierResearch/JointImages/Main.lean) independently gives all common counts directly using finite lists of normal terms, including the empty list. Each Q y separately fixes infinitely many classes, so (3) supplies neither row of C027 in isolation.

## 5. Two obstructions to a single equation

**Preserving the answers.** In (3) use p = Ω, q = Ω Ω. Both diverge. Each only reduces to itself and they are different. If one closed decoder D takes two fixed points of some closed H to A and B respectively, L ∘ D separates them with a recurrent first output Ω. By [C008](../research/claims/C008.md), H has infinitely many fixed classes. This includes the identity decoder. See [noFiniteDecoder](../formal/FrontierResearch/JointImages/Limits.lean).

**Selecting one answer uniformly.** Fix any p ≠ q. By the [guard](../formal/FrontierResearch/AxisWeight/Guard.lean) used in [A100](../research/approaches/A100.md), choose a zero t such that no closed reader takes t p to p and t q to q. Zeros cancel their argument, so t p ≠ t q. Use P consisting of ⟨t p,p⟩ and ⟨t q,q⟩. At y = ⟨t p,k⟩ and y = ⟨t q,k⟩ the common answers are unique. If D y returned one at each input, λr.L(D ⟨r,k⟩) would be the forbidden reader. See [noChoice](../formal/FrontierResearch/JointImages/Limits.lean). In particular no closed map R y can have all its fixed points among the answers at those two inputs. Otherwise use D y = Θ(R y). Independent proof searches on the two written instances are still possible.

These obstructions concern specified answers or one uniform selector. Neither excludes a construction preserving only the **number** of solutions.

## 6. Changing the first component

Here is a further ordinary obstruction for a single map. Keep J from the **literal list** in §§2–3. Allow an arbitrary closed binary term T and suppose H satisfies at all closed v,c

    H ⟨v,c⟩ = ⟨T c v, J ⟨t,⟨H,⟨v,c⟩⟩⟩⟩,           t = tag(1,a,b).

Write P(v) for a v = b v. For every closed selector s with T c (s c) = s c at all closed c, the following alternative holds.

* H fixes ⟨s k,k⟩ and P(s k) holds.
* H has infinitely many distinct fixed classes.

For the proof let J̄(m) be the literal abstraction after the classifier's first contraction. Use infinitely many distinct normal tags eᵢ. With the subexpression u u r substituted twice, set

    D = λu r.J̄(⟨t,⟨H,⟨s(u u r),u u r⟩⟩⟩),
    zᵢ = D D eᵢ,           Xᵢ = ⟨s zᵢ,zᵢ⟩.

Every Xᵢ is H-fixed by the selector equation and the unfolding of zᵢ. If two z's agree choose a smallest common reduct for those two distinct indices. Before exposing the abstraction the final argument remains a reduct of the tag. Thus the same reduct comes from both literal abstractions. Follow the [first join](two-images.md#2-why-a-and-b-differ) from the first payload. The raw terms differ syntactically by the last tags. A join directly to the other payload would project through the nested Church pairs to a strictly smaller common reduct of the same z's. Hence a join with a printed endpoint is required. **Every** endpoint is accepted by construction, including fallback outputs. By saturation the first input is accepted. This says P(s zᵢ), and zᵢ = k by the one-block kernel, proving the first alternative. If there is no collision then projection distinguishes all Xᵢ.

In particular H has infinitely many fixed classes if T k = I. For each i use the closed selector

    sᵢ c = D_c D_c eᵢ,          D_c = λu r.T c (u u r).

At c = k it has the same value as the expression with T c replaced by I. Reducing under binders gives D₀ D₀ eᵢ with D₀ = λu r.u u r. Every head stop in this two-step cycle retains the final tag. Exact head factorization therefore distinguishes all sᵢ k. The alternative forces infinitely many H-fixed classes either way. For finite P, all but finitely many of these selector values fail P. Applying the proof at one failed value gives infinitely many Xᵢ, all with unaccepted inputs, since accepting even one would give that failed value at k.

The argument uses no further hypothesis at c ≠ k. More generally a finite S(H) would require that **all** selector values s k lie in P and form a finite set. This includes all values Y(T k) for fixed point combinators Y. The argument does not show that every fixed point of T k arises from a selector. [C022](../research/claims/C022.md) shows that values from fixed point combinators alone can miss infinitely many fixed classes. The first-join argument uses more than the abstract kernel equation. Can a family with only finitely many selector values at k realize another fixed class there without introducing infinitely many classes elsewhere?
