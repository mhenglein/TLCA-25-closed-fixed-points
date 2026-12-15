# A periodic map into zeros with two answers on a large family

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748162627) · [Initial test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748263181) · [Updates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748308475) · [Arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748406591) · [Removing the bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748422976) · [Two answers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748486177) · [Checks](../reviews/periodic-codes.md)

**Result.** There is a closed F with F³ z = F z at a free z and with every output a zero (no binder reduct). Consider the following closed terms, with equality by β alone.

    P = λr x₁…xₙ.F(r r U₁ … Uₙ)         P P a₁ … aₙ                      (1)
    R = λr s x.F(s r s x)                 R R R t                          (2)
    Q = λr s x.F(s s r x)                 Q Q Q t                          (3)

Allow all n ≥ 0, arbitrary updates Uᵢ depending on any of r and the x's, and arbitrary closed aᵢ and t. Then

* Exactly **one** fixed class has a presentation (1), counting even programs whose fixedness is only discovered by conversion. For n=0 the displayed term is always fixed.
* All of (2) are fixed and represent a **second** class.
* All of (3) are fixed, disjoint from both classes, and equality there is exactly equality of t. Thus the **full count is countably infinite**. A single closed term injects all closed β-classes into fixed classes missed by (1) and (2).

The construction gives a retraction F² onto the periodic part automatically, without assuming the [C016](../research/claims/C016.md) return laws. The two-class result counts specified presentations only, despite the absence of any bound on the state size, the updates, or fixedness proofs in (1). No normalization hypotheses are used. The injection gives two solutions inseparable by every partial computable β-invariant classifier total on fixed inputs by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). [Q001](../research/questions/Q001.md) remains open.

## 1. The code and the two comparisons used

Use the literal list abstraction J(M) of [C021](../research/claims/C021.md) with four closed parameters. This notation means the abstraction **after** inserting M. All macros insert syntax capture-free. Define

    D = λd u.d d (J(d d (J(d d u))))
    H = D D                 F(x) = H J(x)                  K(y) = J(H y).

Use λx.F(x) as closed operator. In (1)–(3) inlining or leaving the application of this abstraction gives β-equal terms. Use the inlined syntax in comparisons. The open calculation

    H y →² H(K² y) = F²(H y)

gives F³ = F and K³ = K on open inputs. Every F output is a zero by the infinite weak head calculation. The two special families unfold by ordinary head steps to F applied to the same term. This uses the three equal copies even though the variables in the two bodies differ.

**Stages of H.** In every reduction of H y the endpoint is an application with operator convertible to H and last operand a reduct of K^(2i) y for some i ≥ 0. Use [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). The two head stops per iteration both have this last operand and their operators are H and its one-step abstraction. The remaining path reduces the two children separately. In particular for F^p A with p ≥ 1 the last operand is a reduct of

    J(F^(p−1+2i) A).

Conversely K^(2i) y can be reached as state by unfolding. Thus H u = H v exactly when K^(2i) u = K^(2j) v for some i,j ≥ 0. This is K² u = K² v since K³ = K.

**Stages of J.** Use the [path property of A027](../research/approaches/A027.md#1-the-ordered-certificate). In a common reduct of J(M) and J(N), the inputs are connected by a path through literal list ends. Each step is a printed pair or a join at a strictly smaller term. Printed pairs give equal outputs. We also need two open versions with x any fresh name.

1. Every reduct of J(M) contains a reduct of M strictly inside it.
2. If M needs x (no reduct omits x), a common reduct of J(M),J(N) contains a strictly smaller join of M,N.

Follow just the original payload as in [the two open comparisons](inner-delay.md#2-the-open-argument). The stage moves it unchanged under its protecting variable to the next item. At a visible stop read it under that variable, at a pending stop open the binder, and in a tail use that the item has no binder reduct. Descent is in a proper subterm and all opened names are fresh. At a common endpoint its opposite source is either N or a literal list end. An end is closed, excluding the latter when M needs x. One can retain other free names throughout.

## 2. Partial applications

We prove a separation statement for **any** choice of list parameters. With j ≥ 1 arguments still missing, call the following the operators of rank j.

* In (1) take P P a₁ … aₙ₋ⱼ for 1 ≤ j ≤ n and take P itself for j=n+1. Permit arbitrary open arguments and auxiliary parameters in the updates for this comparison.
* In (2) take R R R, R R, R at ranks 1,2,3 respectively. Use Q in the same way in (3).

An operator of rank j reduces to j binders with a divergent body. **Rank-one operators of different rows are inequivalent, and each is different from H.** This concerns equality as terms, without η.

A fully supplied call has all state arguments and the indicated copies of the half. Its head steps before consuming the last argument keep an operator equivalent to its rank-one operator. On consuming that argument it reaches F of a new fully supplied call of the same row. For n=0 the one pending stop is P P and the next call is P P again. For (2),(3) the state is unchanged. These claims follow by applying the binders without reducing any arguments.

In a reduction of an operator to a binder the head prefix must have reached its first binder. That binder already begins the entire block of j binders by the literal syntax. The suffix reduces inside them. Opening a common binder endpoint at j fresh names therefore gives a strictly smaller join of the bodies. The following are the terms **inside the one F** in those bodies.

| row | rank 1 | rank 2 | rank 3 |
| --- | --- | --- | --- |
| R | R R R x | s R s x | s r s x |
| Q | Q Q Q x | s s Q x | s s r x |

For P the inner term is another fully supplied call for j ≤ n. At j = n+1 it is d d U₁ … Uₙ where d is the first of the fresh names. This includes d d at n=0.

**Need.** H x, R R R x and Q Q Q x all retain x. So do their F iterates. Otherwise take a smallest x-free endpoint over those expressions. Before the last head contraction of a call its final argument is x. At any exposed F the last operand gives a strictly smaller x-free endpoint of the same kind by §1. For H x its state is x or J(F^(2i−1)(H x)) for i positive. Thus here too the name cannot disappear. The identical proof works for the variable heads in columns 2 and 3 with last argument x, including any number of surrounding F layers.

**Comparison to H.** Suppose one rank-one operator is equal to H. Minimize the size of the join over all such operator comparisons. An application endpoint requires an application on the other side as well. Its left child then witnesses equality of D with the rank-two operator. But after two binders D has a variable head, whereas the rank-two body starts with F and diverges at weak head. At a binder endpoint we get a smaller join of F²(H x) and F applied to a fully supplied call or to x x.

Continue comparing these last terms, allowing any nonnegative number of F layers on either side. Every endpoint on the H side has operator equivalent to H. If the other side reaches a pending call, its operator gives a smaller forbidden join. Here both operators at the stops are actual reducts of H and of the literal rank-one prefix respectively. The prefix preceding a still pending operand has only reduced forward. A naked variable head cannot meet a divergent term. Otherwise the other side has exposed F with last argument a J abstraction up to reduction. The H side cannot have last operand x at this join. Thus both last operands are reduced J's. By need and §1, peel them to a strictly smaller join of terms of the same compared kinds, allowing the changed layer counts and successor calls. Descent cannot continue forever. This excludes equality with H.

**Different rows.** Suppose two rank-one operators from different rows agree. Minimize now over comparisons of the same rank between those two rows at any common rank, allowing arbitrary arguments and updates in (1). At an application endpoint the two left children give a smaller join at the next rank, since neither initial expression was a bare abstraction. At a binder endpoint use the table.

Peel exposed F layers as above, using the R or Q side for need. At a pending call on just one side facing an exposed F, the operators would identify a rank-one operator with H. At two pending calls they give a smaller comparison at rank one. A variable head can meet only another variable head. Thus the only remaining possibility is agreement of two of the variable heads in the table, including the bare P case. At rank 2 a bare P has two arguments after the head, the other rows three. At rank 3 a bare P has head r, the other rows s. Between R and Q, rank 2 would identify R with s and rank 3 would identify r with s. All are impossible. This proves the separation statement.

## 3. What to print

Use index terms t₀ for Church zero and tᵢ₊₁ = s tᵢ, with s the double successor and d the single successor. Thus the literal pairs are E tᵢ and E (d tᵢ), at addresses reducing to the numerals for 2i and 2i+1. The following is a computable prescription.

* In the first row enumerate the syntax of (1) and a finite certificate that F applied to the displayed term equals it. Check the syntax and certificate. For each success print the call against the n=0 call. For failure use the n=0 call on both sides.
* In the second row enumerate every closed t and print R R R t against R R R I, where I = λu.u. Use I for invalid syntax.

Interleave the two supplies. This positive proof check includes all accidental fixed points in (1). We have no algorithm deciding fixedness. For every correctly decoded expression it suffices that the printed term be convertible to that expression. For **separation** we also control how the printer reaches each call. The need for this extra work is that the joins of §1 must decrease on the actual literal endpoints, including before their computations finish.

## 4. A finite printer with controlled head steps

Write π = λa b.b. Use two distinct closed normal tags, one for each row. Here and below instructions written with a state and a continuation are ordinary λ-terms. We give the implementation details that affect weak head stops.

A computation assembling a term V of color c can return the literal pair λu.u c V with u fresh. Apply the computation to π **from the outset**. Until π is consumed the last argument is π and the operator converts to λu.u c V. On consuming it the term is π c V. Until V is consumed the operator converts to I. Then the result is V. In particular the rank of the fresh variable head on applying the respective operators to a free name is two and zero. To arrange the first literal pair, perform case decisions by head steps using selectors on the left, with the two return instructions as arguments. Run the selected instruction by head steps. A tail recursion can pass the unevaluated V as syntax in an accumulator. Its final branch is λu.u c V with that accumulator inserted. No weak head evaluation is needed inside V.

Take E = B B where

    B = λb n.n I I I (Build(n) π).

Inside the whole program insert the literal H, J and F templates using printer parameter b b. On substituting B for b these templates are literally the ones above with E = B B. In particular no evaluation of the code of F in function position is required. Before the address is consumed the operator is equivalent to E, whose action on a free index has that index as head with **four** arguments. After consumption the operator before Build(n) π is equivalent to I, since n I I I = I at the supplied numeral. Its head reduction reaches I. The head steps thus deliver the indicated guarded computation.

Build selects the row by its address, performs the bounded checks of §3 and assembles the actual call. These tests concern finite data only. The second row can insert the literal R R R with an unevaluated interpreter on the code of t as final argument. The interpreter gives t by β, for instance by bracket abstraction with an ordinary interpreter of S,K,I application trees. Decoding a term to its class requires no normalization of that term.

For clarity the following instructions implement the first row at unbounded n. Store the tuple of updates as codes of closed functions abstracted over r and all the state variables. Use an ordinary finite stack to remember supplied terms, projecting them when needed. Code evaluation, the projections and the applications constructing any new argument are confined inside that argument. The program never has to decide conversion of computed states.

* The half P* is λr.Bind(n,r,empty) π, with the update table implicit. A positive remaining count j gives the guarded pair returning λx.Bind(j−1,r,append(stack,x)) π. At zero the guarded return is the literal F(Apply(r,stack) π).
* Apply builds the application spine from left to right with initial accumulator r r. For each of the n updates append one operand, the unevaluated decoded update on r and the saved arguments, by passing the new application as next accumulator. At the end return the guarded pair with this syntactic spine. Build uses exactly this loop with initial accumulator P* P* and the n decoded initial arguments. For zero operands the accumulator itself is returned.

Here every guarded pair in the first row uses its first-row tag. More explicitly one can implement the spine loop as the ordinary self-application recursion with state (remaining length, index, accumulator), a zero branch λu.u c accumulator and a successor branch recursing with accumulator applied to the operand at the current index. Pass the accumulator as a separate argument, with no tuple projection on the spine. Use the same zero/successor branching for Bind. The index operations and the branch selection terminate for all these finite states. These recipes use a fixed number of binders in the implementing program regardless of n. Under the successive binders the finite computation shows that P* = P openly, since Apply ends with the required n operands of r r. This proof of conversion does not replace the actual printer by an equal one in the endpoint argument.

The ordinary certificate search can use the final syntax of F as in [A149 §3](congruence-feedback.md#3-self-reference-and-exactness). For example parameterize the finite program template by the numeral of a code builder b₀. Given that numeral, compute the code of the template instantiated at that very numeral. Take b₀ to be the program building this syntax from the parameter, including E and the literal list macros. This is the elementary program diagonal on finite strings. The computation builds syntax and checks a supplied finite proof, without running any printed argument or searching for its value. The object-language variable b in B separately provides the literal self-reference needed on the head path.

**Stops during a compiled call.** With n outer arguments and r=P*, all steps before the last argument is consumed retain a rank-one operator up to β, because the whole prefix is convertible to its ordinary P prefix. This includes the intermediate Bind steps while further arguments are pending. At n=0 the last argument is P* itself. Once the last argument is consumed the remaining Bind at zero returns the guarded F of the guarded next spine. Apply always delivers a new compiled call. The weak head steps of the second row give the original call after one F, and likewise for the third row used for comparison. All assertions concern the deterministic head prefix. By factorization, arbitrary reductions can further reduce the two children separately at these stops.


## 5. The full descent

Assign colors to **presentations**. Use one for every call in (1), even if nonfixed, one for all of (2), and a new one for each β-class of t in (3). Include the following sources with their indicated colors.

* Include all ordinary calls, and the compiled first-row calls with any closed actual arguments. Use just the valid finite programs produced by Build. Include the zero-count Bind with π and the initial Apply with π that follow such calls. Include all Build computations with π at printed addresses, and the literal ends at those addresses. These have the color of the row delivered.
* Include the actual second arguments V of the pairs returned when these guards are run. Thus we have the assembled calls and the literal F around an Apply with π. Intermediate positive-count Bind returns occur with further arguments pending. They do not need separate vertex status.
* Surround any such source by any number of literal F layers, including zero. All sources are closed. Successor calls are included with their actual unevaluated arguments.

Suppose two presentations with different colors have a common reduct. Take one with fewest nodes. Split each path at a weak head stop as in §1. Every such stop is an application, since after finitely many head steps a call reaches an F, whose computation continues forever. A common endpoint has common left children and common right children by the two internal suffixes. We can therefore compare the operators and arguments **at the stops**.

1. At a printing stop before the address is consumed, agreement of operators requires another printing stop. There are four arguments on the fresh head. The last children give agreement of numerals and hence the same color. At a guard before π is consumed the arity is two, and the first of those two operands identifies the tag by confluence. At the identity stops the arity is zero. There the right children give a smaller join of the actual sources of the original colors, either Build with π or V. These three arities cannot meet one another or the divergent actions below.
2. At a pending call, the operator comparisons from §2 and §4 force the same row, since H and the three types are disjoint. For (3) the last operand at each pending stop is still t, so a common reduct even forces agreement of its β-class.
3. Only two exposed H stages remain. Their right children give a join of J(M),J(N), where M,N are sources of the original colors. Indeed all the intervening head steps just described produce actual sources, and exposing H can add an even number of F layers when the outer F has been removed. Apply the path property of §1. Give each literal end on the path the color of its address. Every printed edge has matching colors. Each join along the path is strictly smaller, so its colors agree by minimality. This contradicts the different colors at the endpoints.

The [ordered certificate](../research/approaches/A027.md#1-the-ordered-certificate) matters here. We assign colors to occurrences in a proof without requiring a function of syntax. Each leaf gives a smaller join even if its inputs have identical syntax. A link combines two certificates by putting the two literal ends between them. Therefore colors propagate from the leaves to the root without counting reflexivity on an arbitrary long term as a small join.

For equality **within** the two promised fixed classes, take an actual fixed (1) or any (2). It occurs up to β in a printed pair with the corresponding default. Its J-image agrees with that of the default by realization of the pair. Apply H and use fixedness of both terms. Together with separation and congruence for equal t in (3), this proves all the assertions.

A [Lean stdin check](../reviews/periodic-codes.md) tested exactly this last inference on an abstract certificate type indexed by presentations. No end-to-end formal proof is claimed.

## 6. Controls and limits

**Other identifications.** On (2) alone, one can prescribe *any* computably enumerable equivalence containing β on closed terms t. At the two addresses for an index print R R R t and R R R u for a certified pair t,u, using I,I on failure. Use the address itself as tag for Build and decode t,u only in argument slots. Assign (2) the colors of the prescribed classes, and (3) separate colors as before. Equal address tags force the same color without computing it. At two pending (2) stops the last children now force t =β u. All other comparisons and the proof of equality via realization still apply. In particular a **single** such parametrization on all closed terms cannot give exactly two classes. A computable assignment of closed terms to fixed answers with finite range modulo β gives a total invariant classifier by search against the finitely many representatives. Such a classifier is constant by precompleteness. Separating the *forms* of the two parametrizations in §3 matters.

**Simpler J.** Taking J(x) literally x gives a λI operator and infinitely many fixed classes by [C017](../research/claims/C017.md). At the other extreme take constant J. Then F is constant and has a unique fixed class. More generally if a fixed choice of J gives uniqueness for all equations x = L(J x) with L closed, take L = H. This is only a control under that hypothesis. The construction of §§1–5 uses the list in an essential way.

**Next question.** Can a program assign every certified fixed point to one of the two defaults, including fixed points presented by different orders and repetitions of the recursive arguments, without a conflicting join? The bounded certificate test in §3 gives no such assignment. A classifier on the promised union can simply search against the two defaults. On the unrestricted fixed inputs of the operator constructed here the injected family already prevents a classifier separating every class. The open cubic identity alone does not settle Q001.
