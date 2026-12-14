# Where a fixed point choice must occur

14 December 2026 · [A139](../research/approaches/A139.md) · [Review](../reviews/A139.md) · [Lean statements](../formal/FrontierResearch/FixedTraces/Result.lean)

## 1. The result

Take the literal [C021](../research/claims/C021.md) classifier C with any four closed parameters E, s, d, t₀. Put

    tₖ₊₁ = s tₖ,      Pₖ = E tₖ,      Qₖ = E (d tₖ).

Call X **listed** if X =β Pₖ or X =β Qₖ for some k. Both kinds of end count, including repeated and trivial pairs. All terms are finite. Unless marked open, terms are closed. Every equality of classes uses only β.

**Theorem.** Suppose Y is closed and F (Y F) =β Y F for every closed F. If Y C is unlisted, C has infinitely many pairwise inequivalent closed fixed points.

For example, take Y returning (λx.F(x x))(λx.F(x x)). Missing just that one answer forces infinitude. The test applies equally to every open M(f) =β f M(f) by taking Y = λf.M(f). It requires no algorithm to recognize M, no prescribed syntax for recursion and no finite presentation of a sequence of reductions. The hypothesis on Y itself tests only closed F.

The proof compares two different implementations with the same action on all closed arguments. Consider the equation for a single X. Two closed implementations agreeing there need not be interchangeable as arguments to Y. We instead arrange a family parametrized by **all** closed terms. A finite set of fixed classes makes the answer constant along the family. At a proposed equality the second implementation tests whether an open parameter was needed. The first implementation then supplies a smaller equality.

Sections 2 to 6 are checked in Lean. Sections 7 and 8 give ordinary extensions to a second position for recursion, disjoint components and choices with delays. No statement assumes that every fixed point is a choice.

## 2. Two positions inside one output

Write C = λx.L(x), where L(x) = λa.J₀(x). The binder a is fresh for x. With F and G now denoting the specific auxiliary terms from [Stages](../formal/FrontierResearch/Stages.lean), use the following notation inside this binder.

    Sₖ(x,R) = F tₖ (a x) R,      Gₖ = G tₖ,      Jₖ(x) = Sₖ(x,Gₖ).

The two calculations are

    Sₖ(x,R) →* Sₖ(Pₖ,Jₖ₊₁(x) R),      Gₖ →* Jₖ₊₁(Qₖ) Gₖ.          (1)

Fix an actual end M at k. Follow the occurrence of y in L(y) down k levels by the first calculation. In place of the resulting Jₖ(y), insert the indicated expression.

| Chosen end | Expression |
| --- | --- |
| Pₖ | Sₖ(z,Jₖ₊₁(y) Gₖ) |
| Qₖ | Sₖ(y,Jₖ₊₁(z) Gₖ) |

Keep the entire surrounding term, including the outside λa. Call the result K(y,z). For k = 0 there is no preceding expansion. In the first row expand the stage once more. In the second expand its tail once. This proves

    L(y) →* K(y,M).                                               (2)

The same syntax works with any number of free parameters in y,z. Substitutions for these parameters commute with K by capture avoidance. See [Shell.supply and subK](../formal/FrontierResearch/FixedTraces/Shell.lean).

**Comparison.** Suppose K(y,z) and L(x) both reduce to r. For each of y and z separately there is a join with x or a literal end, at a common reduct of strictly fewer nodes than r. Also a join of two ordinary L outputs allows the same test on the first input. No uniqueness of residuals is used.

Here are details of the induction in [Stage](../formal/FrontierResearch/FixedTraces/Stage.lean), [Track](../formal/FrontierResearch/FixedTraces/Track.lean) and [Select](../formal/FrontierResearch/FixedTraces/Select.lean). A tail is a Gₖ, a free name used for a pending argument, or a level k+1 stage applied to a further level k tail. That stage can itself have an expanded tail. Select a current argument or an argument in a tail on the first side. On the second side require every argument to be x or an end. Each complete stage block moves the current argument to the first new item and preserves the previous tail. This preserves both conditions. [Positions.mark](../formal/FrontierResearch/FixedTraces/Positions.lean) checks the initial positions for both orders in the table.

Factor a reduction into weak head steps and a suffix reducing only below the resulting head. After the complete blocks the endpoint is an application with the reduced current tail on the right. On the left there are two possible shapes.

* Before consuming the payload, the operator ends in a reduct of a w for the current w. Against another such operator, strip the free a and read the two reductions of arguments.
* After consuming the payload but before consuming the tail, the operator is a binder. The body contains the next stage with the old payload in its first tail item and the bound name as final tail. Open both binders together and continue in the smaller body. In Lean the pending name can be renamed to a on both sides. This fixes every ordinary free parameter, and the proof needs only forward renaming of reductions.

An application and a binder cannot be the same operator. If the selected argument was already in the tail after these blocks, continue on the right. No stage can reduce to a binder, by the same head analysis. Thus a tail with a first item reduces in its two children independently. Against it a bare name is impossible. A Gₖ before its expansion has an operator that can still reach a binder and cannot match the item. After expansion its new item carries Qₖ. Continue in the corresponding first item or remainder. Each recursive comparison uses a proper part of the common endpoint. Renaming preserves size. The outside binder gives a strict bound even when projecting the final argument. This describes arbitrary reductions, including reductions under a pending binder.

One consequence will also be used for open u. If L(u) reduces to a closed r, then u reduces to a closed v smaller than r. Compare the given path with its instance sending every free parameter to I. The second side is unchanged at r, and all possible matches on that side are closed. See [Positions.keep](../formal/FrontierResearch/FixedTraces/Positions.lean).

## 3. A parameter that tests closure

Assume from now on that there is no infinite sequence of pairwise distinct fixed classes for C. Use the [finite range consequence](../formal/FrontierResearch/DeedBox/Missed.lean) twice. If H is a closed term and H u is fixed by C for every closed u, all the H u are β-equal. Both times the range is taken over **every closed term**, including terms without a normal form.

First put

    R = λr u.C(r r u),      Z(u) = R R u.

Two head steps give C(Z(u)). Consequently all Z(u) for closed u are in one fixed class. This class is listed. Here is the [A024](../research/approaches/A024.md) argument in this notation. Reduce C(r r u) under the two binders of R to L(r r u). For this version with different normal tags as u, a common reduct has to pass both head substitutions. Before doing so it is an application ending in its unchanged tag, afterwards a binder. The two resulting L outputs therefore meet at that reduct. Unless the class is listed, §2 gives a smaller common reduct of the same two tagged terms. Infinite descent is impossible. The [formal argument](../formal/FrontierResearch/FixedTraces/Listed.lean) uses tags 0 and 1 of [Shorten](../formal/FrontierResearch/Shorten.lean). Fix **one** index and side of the table with

    Z(u) =β M    for every closed u.                              (3)

For an open argument we need a different assertion.

    If Z(u) =β W with W closed, then u is β-equal to a closed term. (4)

Join to a closed reduct and induct on its node count. For the original R, either of the first two pending applications still has a reduct of u as its final argument. Next, a pending C(Z(u)) still has a reduct of Z(u) there. This gives a strictly smaller closed reduct for induction. Beyond that stop the endpoint is a reduct of L(Z(u)). Apply the last assertion of §2 and again use induction. This is [Tag.zPayload](../formal/FrontierResearch/FixedTraces/Tag.lean). Replacing a particular reduct by an arbitrary later join in this induction would lose the size estimate.

With the K selected by M, form

    Dₜ = λx.K(x,Z(t x)),         D = λx.K(x,Z(x)).

For each closed t,u we have Dₜ u =β C u by (2) and (3). With t = λw.I, even Dₜ =β C since the argument of Z reduces to I under the binder. With t = I we get Dₜ =β D. These are the two endpoints of [Variation.traces](../formal/FrontierResearch/FixedTraces/Variation.lean). We have used no rule inferring equality of operators from equality on closed arguments.

Now let X be an unlisted fixed point. If C y =β X then C y =β C X so y =β X, by the [kernel](../research/claims/C021.md) or the comparison with the selected X. The same holds with D in place of C.

**Open comparison at X.** Let u and v each have some closing substitution giving X up to β. The substitutions may differ. Suppose L(u) and K(v,Z(v)) reduce to the same r.

1. Select v. A meeting with a literal end would list X after closing v. Thus v and u have a common reduct strictly smaller than r.
2. Select Z(v). A meeting with u would list X by (3) after closing u and filling any other names arbitrarily. Thus Z(v) meets a closed end and (4) makes v convertible to a closed term. So is u by step 1.
3. Each resulting closed term equals X up to β, by applying its closing substitution. Since X =β L(X), both u and v already reduce to abstractions **before closing**.

The smaller common reduct in step 1 need not be closed. [Bridge.split](../formal/FrontierResearch/FixedTraces/Bridge.lean) retains this very reduct for the next comparison.

## 4. Retaining a comparison through substitution

Call a term p with just f allowed free **productive** if it belongs to a set of such terms in which each m satisfies m =β f n for some n in the same set. The definition is stable under β-conversion by adding another representative. By confluence and head factorization each such m reaches f n′ by weak head steps with n′ productive. The head f is free. The paths in this section do not reduce the operation represented by f.

For the more general comparison let U and V each have the literal form λx.B(x) with B(x) an abstraction. Use B for the template of U and B′ for V. For a raw term m with f and possibly other free names write m* for the term obtained by replacing f by U, or by V on the other side. Always choose fresh bound names.

We first explain how to record a path m* →* r while retaining a raw explanation of r. Initially replace every free f in the raw term by λx.f x. This preserves productivity when the term is productive. Indeed it sends one equation m =β f n to the same form after a further root step. After installing U the inserted λx.U x reduces under its binder to U. This uses the actual outer abstraction of U. No η-conversion is used.

The following [records](../formal/FrontierResearch/FixedTraces/Record.lean) relate a raw term to an actual reduct.

* A name other than f reads as itself. Application and abstraction act componentwise.
* A unary call f p can read as any abstraction reached from B(p*).
* An f with two or more arguments can read as any reduct of its installed term.

The wrapped raw term has such a record at m* itself. At a replaced f, record the binder and inside it the unary call with the bound variable as argument. A record remains valid after substituting recorded arguments for ordinary free names, on the respective sides. This follows by induction. For a call, substitute into the path from B(p*), first reducing the installed raw arguments to their recorded readings. For the last clause use the same substitution into the whole reduction. The head f stays free in the raw substitutions.

Given a further parallel contraction on the reading, we can advance the raw term by zero or more β-steps and obtain a record at the new reading. For a root contraction, first advance the records for the operator body and the operand. An ordinary binder uses the substitution just proved. If a recorded unary output is consumed, its raw term now has two arguments, covered by the last clause. That clause is also preserved by more applications. Inside any unary output the outer binder persists. All remaining cases use the componentwise rules. Iteration gives a record on r for some raw reduct of the wrapped term.

**Pairing.** Given two records on that very r, compare the two raw terms. Use the following [relation](../formal/FrontierResearch/FixedTraces/Pairing.lean) with bound b = size(r).

* Match identical ordinary variables, applications in both children and binders in their bodies.
* Allow a unary call on one side against an ordinary binder on the other, in either order. Allow an overapplied f on either side against anything.
* For two unary calls f m and f n retain witnesses p,q and z with B(p*) →* z ←* B′(q*) and size(z) ≤ b. Allow m and n to be separate substitution instances of p and q. Each substitution preserves f and may use the current free names.

Inducting over the two readings proves the relation, initially with identity substitutions in the last clause. It is preserved by substituting related terms for ordinary variables. At a pair of calls compose the two stored substitutions, **leaving z unchanged**. In particular arbitrary duplication or erasure of an argument never needs a bound on the size of a substituted copy of z.

If both related raw terms have weak head paths to unary f, they finish with a pair of calls of the last kind. To check this, follow the left path. An ordinary head contraction on a matched application contracts the corresponding binder on the right. The relation is preserved by substitution. A mismatch of a binder with a unary call at this redex would give an overapplied f on one side. Such a term, with any further arguments, has no path to unary f. At a final unary call an ordinary binder on the other side cannot advance either. A componentwise application cannot account for its bare operator f, since f is excluded from the ordinary variable clause. This proves [Sync.sync](../formal/FrontierResearch/FixedTraces/Sync.lean). The synchronization is on the two readings after reaching r. We never require the original paths to r to take matching steps.

## 5. Restarting with free names

Suppose X reduces to an abstraction and the only preimage of its class under either U or V is X. Require the open comparison in §3 for B and B′. We show that **no** two productive p(f),q(f) have p[U/f] =β X =β q[V/f]. They can be different programs.

For descent use raw terms m with two properties on their own side.

1. A substitution of the extra parameters by terms open in f makes m productive, with installed value X up to β. This substitution keeps f free.
2. The installed m* already has an abstraction reduct with the parameters still free.

Property 1 is preserved by raw reduction and pulled back along substitutions fixing f by composition. For property 2, use confluence for raw reduction after installation. Both properties persist on wrapping f as in §4. For property 1 wrap f in the substituted arguments as well. For property 2 use the path back to m*.

The raw m must reach a unary f by weak head steps. Indeed follow the path to such a call given by property 1. Each step lifts until a free parameter is demanded as head. But with the parameter unfilled, that variable head would persist after installing the operation. This contradicts property 2 by confluence. The same check applies at the last head, so the free f exposed really is f and has exactly one argument. The raw argument again has property 1. Its instance is productive by peeling the given path, and its installed value maps to X, hence equals X by the preimage assumption. This is [Demand.present](../formal/FrontierResearch/FixedTraces/Demand.lean).

Now take a common reduct r of two installed terms with these properties. Wrap, read both paths, and use the preceding paragraph on the resulting raw reducts. Section 4 gives p₀,q₀ and z at the pair of calls. Their instances have property 1, so p₀,q₀ do too. In particular the installed arguments have closing substitutions giving X. The comparison of B(p₀*) with B′(q₀*) at z supplies property 2 for the arguments and a common reduct of size **strictly below** size(z) ≤ size(r). Start again with p₀,q₀ over their own free names, using the composed substitutions only for property 1. This contradicts induction on the number of nodes of r.

At the initial test there are no extra parameters and property 2 follows by confluence from the hypothesis on X. This proves [Descent.separate](../formal/FrontierResearch/FixedTraces/Descent.lean). In particular the same D from §3 works simultaneously for all unlisted fixed X and all productive pairs. See [Result.separateAll](../formal/FrontierResearch/FixedTraces/Result.lean).

## 6. From closed choices to the theorem

The raw program Y f is productive. We use the [two tests](../formal/FrontierResearch/ClosedChoices/Peel.lean) at Ω = (λx.x x)(λx.x x) and Ω Ω. The hypothesis on Y gives a fixed answer at each. The set of terms open in f whose instances are periodic at both tests is closed under peeling a unary f call. In detail, the inert Ω test forces an application with operator Ω after substitution. A literal copy of Ω would also be unchanged at the other test, since its halves are normal. The two different inert heads cannot then agree at the second test. Thus the operator comes from f and the argument again passes both tests. This is the use of the proved peeling theorem, without inferring an open fixed equation from closed instances.

Only productivity of Y f and the following local choice condition are needed from here on. Whenever F agrees with C on every closed argument, require F (Y F) =β Y F. Every Y Dₜ is then fixed by C. The second use of the range consequence in §3, on the closed term λt.Y Dₜ, gives Y D =β Y C. If this class were unlisted, §5 would rule out this equality with the productive program Y f on both sides. This proves the theorem, including the stated weakening. In Lean see [Family.across](../formal/FrontierResearch/FixedTraces/Family.lean) and [Result.necessary, pointwise, infinite and ofOpen](../formal/FrontierResearch/FixedTraces/Result.lean).

## 7. Recursion through the argument of a continuation

Here is an ordinary extension. It concerns the different recursive position used in [A133 §7](bare-seed.md#7-the-fixed-classes-missed-by-the-enumeration). Write J(p) for the initial stage with the whole occurrence a x replaced by p. Thus L(x) = λa.J(a x). Define

    A(x) = λv.v x,       H(p) = λa.J(p a),       B = λp.A(H(p)).

All inserted arguments avoid capture. The a in p a is bound by design. We have H(A(x)) →* L(x) even for open x.

**Claim.** If there are only finitely many fixed classes of C, then H(Y B) is listed for every closed Y with F (Y F) =β Y F for all closed F.

If p is fixed by B then p =β A(H(p)) and H(p) is fixed by C. If X is fixed by C then A(X) is fixed by B and H(A(X)) =β X. This proves a bijection on the two fixed sets. Equality A(x) =β A(y) implies x =β y by stripping a binder and a free head in a common reduct.

Use the two positions of §2 again. This time replace the **whole** original a y by p a and the whole extra a z by a Z(t p). Call the resulting abstraction Hₜ(p). The same calculation (1) gives H(p) with the extra position a M by expansion, for arbitrary p. There is a term family Bₜ = λp.A(Hₜ(p)). It agrees with B on every closed p by (3), and B with subscript λw.I equals B up to β even under its binder. Use H′(p) for the literal second template with extra payload a Z(p), and B′ = λp.A(H′(p)). At t = I, contracting I p under the binders gives this template and hence Bᵢ =β B′ for i = I. Thus Y B′ =β Y B by finite range for B.

**Whole payload comparison.** In §2 allow the current payload to be a term w open in a and other free parameters. The block now takes F tₖ w R to the next stage with first payload a Pₖ and new item F tₖ₊₁ w Gₖ₊₁. Its head contractions operate on the auxiliary definitions, the index and the two binders accepting w and R. They never operate on w. Before consumption the head spine ends in w,R. At the pending binder the first new item has w under a fresh weakening. Substituting the tail for its binder leaves this w unchanged. These facts follow by replacing the formal argument in the head path to the row in [Stages](../formal/FrontierResearch/Stages.lean) before supplying it. In a restricted suffix before consumption the operator now ends in an arbitrary reduct of w. It is still an application. The pending operator is still a binder. The tail argument and the G calculation are unchanged. In particular an entire stage still cannot reach a binder. This proves the same simultaneous induction as in §2, comparing the whole w at a visible position. In a pending body use the same fresh name on both sides, distinct from a and from every free parameter. Previously existing payloads do not contain it and reduction cannot introduce it there. Continue to allow this name as a bare tail. At exposure the projected reductions therefore use only the original free names. The whole payload endpoint lies inside the body of an outer abstraction.

Suppose X = H(Y B) up to β is unlisted. Then B (Y B) =β Y B and Y B =β A(X). The sole preimage of A(X) under B is A(X) up to β. Indeed, if B p =β A(X), then H(p) =β X =β L(X). Compare at a common reduct of these last outputs, following a X. It cannot meet a literal a M. Thus p a =β a X. For p closed, a fresh, a head path reaching a X up to reduction has to consume a. This gives p →* λa.b with b =β a X, by using the same name a for the opened body. Hence p =β A(X). Agreement on closed inputs gives the same preimage property for B′.

Apply the argument of §§4 and 5 with U = B, V = B′ and target A(X). Only the comparison at the paired calls needs a change. At that point there are raw terms m,n having property 1. Write u,v for their respective installations and z for the common reduct of A(H(u)), A(H′(v)). Strip the outer binder and its variable head. In the resulting join of H(u),H′(v) select a Z(v). It cannot meet u a. Use a single substitution closing u to A(X) up to β and sending any remaining free parameters to I. Keep a free. This also gives some closed v₀ for v. The equality would read a Z(v₀) =β a X, contradicting (3) after cancellation of the free head. It does not matter what that substitution does to v. It therefore meets a literal a M, so v is convertible to a closed term by (4) and hence to A(X). Select v a next. It cannot meet a literal a M either, since v a =β a X. Thus we obtain

    u a →* w ←* v a,                 size(λa.w) < size(z).       (5)

Indeed w lies inside the H output, which itself is under the binder and variable head of A. We have u a =β a X. Since a is fresh for u, even with the other parameters free a head path reaching that head must consume a. This gives u =β A(X) as before. So both installed arguments have property 2.

We still need a **small** join before the application to a. Merely knowing these β-equalities would not suffice. By the raw head argument of §5 on m,n, their first unary calls are reached by head steps before filling parameters. Install B and B′ along these paths. Each step is still a head contraction. The first abstraction of u therefore has the exact form λb.b H(u₁), and that of v has the form λb.b H′(v₁), for the respective installed call arguments. Use exact head factorization on the two paths in (5).

* If neither consumes a, strip the last argument a. The operators give the desired common reduct.
* If just one consumes a, its result has head a with one argument. On the other side w has the form q a with q a reduct of u or v. This would force q to be the free a, impossible by freshness.
* If both consume a, the results reduce from a H(u₁) and a H′(v₁). Bind a again in both paths to obtain a common reduct λa.w of u and v.

In every case that can occur, (5) gives a smaller join and both properties for restarting. The descent contradicts Y B′ =β Y B as claimed.

For instance take the choice with an extra tag e, given by Y f = (λr t.f(r r t))(λr t.f(r r t)) e for fixed closed e. Substitution of B and a contraction inside each half give the continuation recursion of A133. This calculation explains why the second position matters even though the counting argument is the same.

## 8. Disjoint orbits with the same program

This ordinary strengthening also treats unknown initial delays. Say x and y are in the same **component** for C if Cⁱ x =β Cʲ y for some i,j ≥ 0. This is an equivalence relation. For transitivity, advance both meetings to a common time on the middle orbit. It is computably enumerable by searching the two times and a conversion. A component is unlisted if it contains no end.

**Unique predecessor at a moving target.** For arbitrary closed T, y and X,

    T unlisted,      C T =β X =β C y      imply      y =β T.

Join L(T) and L(y) by confluence. Select T in §2. It cannot meet a literal end, so it meets y. See [Payload.shorten](../formal/FrontierResearch/Payload.lean) and the [standalone Lean check](../reviews/A139.md#moving-target). Neither T nor X has to be fixed. In particular a cycle with every member unlisted has an unlisted component. Induct backwards from any meeting with the cycle, each time using its previous cycle member as T. Thus every class in the component already lies on the cycle.

Here is the result in two versions. Keep the assumption of finite fixed count for C and take one productive p(f). Use one row of this table, with all terms as in §§3 and 7.

| Initial value | Varied value W(t) |
| --- | --- |
| p[C/f] | p[Dₜ/f] |
| H(p[B/f]) | H(p[Bₜ/f]) |

**If the initial value has an unlisted component, a computable sequence of closed t gives W(t) in pairwise different unlisted components.** In particular the program p stays fixed. In either row every member of the sequence has a full backward history under C, obtained by peeling p. In the second row use H(Bₜ r) =β C(H(r)) on closed r. The sequence can avoid any additional computably enumerable set of terms disjoint from the initial component, in the sense of avoiding their entire components. Computability here is for fixed data, including the selected k and side in §3. No oracle for deciding which components have the required property is used.

**Separation at I.** Put t₀′ = λw.I, so W(t₀′) gives the initial class. First consider the top row. If W(I) belongs to that same component, take a meeting of forward iterates. Prefixing p with the corresponding numbers of f calls gives two productive programs at C and D with a common value X there. Agreement of C and D on closed arguments suffices for these prefixes.

**Descent with a moving target.** Here is the induction replacing the fixed-target use of §5. Fix the unlisted component O. In the first row set Φ(X) = X and use U = C, V = D. In the second set Φ(X) = A(X) and use U = B, V = B′. In either case U and V agree on every closed input, and for every closed T,

    U(Φ(T)) =β Φ(C T) =β V(Φ(T)).

For the second row a meeting after i and j forward steps gives a meeting of the two productive programs prefixed with i+1 and j+1 calls, at B and B′. The extra initial call on each side sends r to A(H(r)) up to β. The next calls use the displayed equation. Thus in both rows the installed terms now meet at Φ(X) for some X in O.

For a raw term m on the U side, write Test(X,m) when some substitution σ of all other parameters by terms open in f, fixing f, gives a productive σm with (σm)[U/f] =β Φ(X). Use V on the other side with its own substitution. The independent root requirement is that m[U/f] reduce to a binder with the extra parameters still free. Induct on the size of an actual common reduct r of the two installations, quantifying at each size over **all** X in O, all parameter sets and both raw terms with these tests and root requirements. Such a state exists at the initial meeting. In the first row the common value has a binder reduct by peeling a productive program and installing C. In the second it is already equal up to β to an A output.

At any such state wrap and follow both paths to r as in §4. The raw readings still satisfy Test(X,·) and the root requirements, by §5 before using any preimage assertion. On each side follow the path to a unary f using only productivity and the root requirement. If f m₁ is the result on the first side, σm₁ is productive. Its installed value b satisfies U b =β Φ(X) by substituting along the head path. In the first row put T = b. In the second row peel σm₁ one further time. This gives b =β B b′ = A(H(b′)), so put T = H(b′). Thus b =β Φ(T). In both cases X =β C T by cancellation of Φ. The right path similarly gives S with X =β C S and a productive instance of the right unary argument having value Φ(S). In the second row this uses B′ b′ =β B b′ for closed b′. Now T belongs to O, so the moving-target uniqueness above gives S =β T. We have obtained Test(T,·) for the two new arguments. This replaces the last inference of Demand.present. There is no requirement that T =β X.

Apply §4 to those two unary paths. At the stored pair of calls, pull Test(T,·) back through each of the two stored substitutions by composition. In the first row the open arguments u,v therefore close to T. The two selections in §3 give a smaller join and convert both open arguments to closed representatives of T. This T has a binder reduct, since the productive instance giving b can itself be peeled once and C returns a binder. Hence u,v have binder reducts before closing. This is the needed replacement for the fixed-point premise of Listed.restore.

In the second row u,v close to A(T). Select a Z(v) against u a or a literal payload as in §7, with T unlisted. It forces v =β A(T). Selecting v a then gives (5) and u =β A(T). Thus the two open roots exist. To recover the small join it suffices to lift the productive unary paths of the raw arguments using these roots. This uses only the head-path part of §5. The exact first binders and the three cases after (5) apply verbatim. In particular this use of the roots does not need to know a further predecessor.

In each row we now have a state for T in O at a strictly smaller common reduct. This contradicts the induction hypothesis. The argument gives separation at I even when the component has no periodic class.

**Effective separation.** We have now separated W(I) from W(t₀′). Keep W(t₀′) as the first output. Given the finite sequence so far, run the following two searches on the syntax of a new closed term t.

1. Test whether W(t) meets W(t₀′).
2. Test whether W(t) meets a previous output other than the first, any Pₖ or Qₖ, or a term in the extra enumerable set.

The searches are disjoint by induction. Construct t so the first success gives t =β I, and the second gives t =β t₀′. For clarity, encode syntax by natural numbers using bound indices. On input n compute the code of the application of the term coded by n to the Church numeral for n, with any fixed default for invalid codes. Use that code in place of t in both searches. Represent this partial computation in the lambda calculus, making the returned bit select the corresponding literal I or t₀′. Let R be the resulting closed program, e its code and t the application of R to the Church numeral for e. This is the usual self-application on a code. Only finite syntax, proof enumeration and the representation of partial computable functions on numerals are needed. The term t can be printed without running the searches.

Success in the first search contradicts separation at I. Success in the second places the initial component in one of the excluded components. Thus neither search succeeds. Append t and repeat. If desired, omit the initial output from the sequence. This proof uses the syntax of a term as input to a computation on numbers. It does not require a lambda term quoting an arbitrary argument.

**Delayed periodic choices.** Fix d ≥ 1. Suppose Y is closed and for every closed F, some forward iterate of Y F is fixed by Fᵈ. Neither a uniform delay nor a given delay function is required. If the eventual cycle at C misses the list, Cᵈ has infinitely many distinct fixed classes. The same conclusion holds if the eventual C-cycle of H(Y B) misses the list.

Indeed, assume Cᵈ has only finitely many fixed classes. C then has finite fixed count too. Set p(f) = Y f. At each of Ω and Ω Ω the initial delay cancels by injectivity of application with that zero as operator. Thus p is productive by [A108](closed-choices.md#2-why-the-tests-can-be-repeated). In the first row every W(t) reaches a class fixed by Cᵈ, by closed agreement. In the second row H sends a Bₜ step to a C step, so the same holds there. The initial component is unlisted by the cycle observation. The sequence just constructed would give infinitely many different components, each containing a Cᵈ-fixed class. This is impossible. For d = 1 this gives the fixed point conclusion with arbitrary delays.

## 9. Boundary

The argument requires an unlisted component. It does not control how many listed answers may coexist. In particular, unrelated list links may cover all the tests. A general closed proof X =β C X supplies neither of the two productive programs required by the comparison. No assignment of a unique origin to each node of an unmarked reduct has been proved. The next question is whether every unlisted fixed class admits a choice through some factorization for which the comparison still works. Even a positive answer would leave the all-listed case and the passage to arbitrary closed operators in [Q001](../research/questions/Q001.md).
