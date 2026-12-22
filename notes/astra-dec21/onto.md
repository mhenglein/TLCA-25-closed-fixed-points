# Onto common-time shift with sparse finite pasts

22 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) and [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152). Ordinary proof, with separate reviews of the realizer argument and the finite-join descent. The [checks](onto-checks.md) cover selected steps. This note does not assume or establish a finite count greater than one.

## Question and route

For a single closed F with at least two fixed classes sending every closed input to a zero, can the common-time shift be onto under (736)? If it is onto, is there a closed inverse on that quotient or a coherent infinite past for each point? Does onto itself imply infinitely many solutions?

Use only finite untyped terms up to pure beta. Zero means no abstraction reduct. A clean zero has cofinal reducts with no proper closed zero. F^0 x = x. Write x ~ y if F^k x = F^k y for a common k >= 0. The shift [x] -> [F x] is always injective. For onto, every x must admit a w with F^k x = F^(k+1) w for some k. This asks for neither a bounded k nor an inverse implemented by a closed term.

Two conditions from [U] §268 appear below.

    (735)  F(H(z)) = F z openly and H(z) a zero  imply  H(z) = z openly.
    (736)  For every closed zero v, F v = F Omega  implies  v = Omega.

The deduction of (735) from (736) for nonconstant F is in [the local fibre argument](fibre.md). Width one here means one persistent input site in the sense of [U] §264 and [L], not one textual occurrence in an arbitrary reduct.

**Route.** Look for a single list operator with a protected chain of length h_i for every written x_i, and link its last node to F^(h_i-1) x_i inside the kernel. Use an ordered projection of a least-cost finite beta join to rule out unintended equalities, including ones involving the operator's own text. Check the collision at Omega, actual fixed points, closed inverse and past lengths separately. The independent clean-zero test below also applies before making any list construction.

**Results.** Onto is compatible with (736) on *all* closed inputs, width one, collapse of every closed instance of (571), and actual disjoint two-input changes with (739). One such F has no closed inverse even with variable common time. For each fixed r, even allowing arbitrary closed w, the excess n in F^r x = F^(r+n) w is bounded by max(0,r-1) on an infinite collection of genuine mixed changes and on every clean zero. Yet for each such x and each n some later r works. No point of these quotient orbits has a representative with a complete past or even with arbitrarily long finite pasts. Minimal one-step delays are unbounded already on clean zeros. The giving-up of a preassigned uniform bound can be separated from the lack of a closed realizer.

The control has infinitely many genuine fixed classes, in fact a closed injection into them. It refutes exclusion of onto under (736), hence also exclusion under a weaker condition implied by (736), with the other common hypotheses as above. It does NOT refute or prove the implication from onto and two fixed classes to infinitely many fixed classes. Exact finite exhaustion would be a further hypothesis.

## 1. Simultaneous clean tests for a realizer

Suppose F has two distinct fixed classes and maps all closed inputs to zeros. F z on a fresh variable has divergent weak head computation. A head binder persists, and for head z with m arguments one can install the m-argument constant returning I. In particular every open F H is a zero, even for H with binders. Assume here width one of F z as in [U] §264. Fix any finite list of distinct fixed classes including at least two. For each a choose a different b=b(a) on the list. Choose a closed p_a for which no closed D has

    D(b,p_a) = b,                 D(p_a,a) = a.

These exist by [R] §1. The choices are finite constants, not extracted effectively from an arbitrary F.

Make a computable sequence T_0,T_1,... of clean zeros with one common first-event search on the actual finite texts as in [R] §2, [W]. Any finite tuple T of distinct indices is allowed below. Let i denote one of its positions and write T_i for the corresponding term. Repeated uses are allowed within a program. Dovetail these positive tests, with fixed tie breaking and the indicated replies.

* A proof T_i = F v for **any closed v** elicits I at i. A meeting F^r T_i = F^s T_j for different indices at arbitrary r,s >= 0 elicits two distinct fixed values. A meeting F^r T_i = a with any listed fixed class a at any time r >= 0 elicits a different fixed value. Unmentioned replies may be I.
* For every a,b as above, any closed tuple v with v_i = a, and any program C in one argument followed by the tuple, test

      C(b,T) = b,                 C(T_i,v) = a.                          (A)

  Reply p_a at i and v_j at all the other tuple positions. Substituting into these same proofs gives the forbidden D by filling the other positions with v_j.
* For a listed a at v_i and any different listed c, test H(T) ~ T_i and H(v) ~ c simultaneously. Reply v at the tuple. Congruence and the actual beta proofs now imply a ~ c, impossible.

All these searches enumerate finite certificates only. The recursion theorem on codes supplies the texts by index before running the search. In particular a program in a certificate may contain copies of any of the original closed texts. The replies use congruence, not an open version of a closed equality. There can be no first success.

### One test implies open uniformization

Let H be any program such that H(T) is a zero, H(T) ~ T_i and H(v) ~ a with v_i = a. Use a witness k for the first equivalence. There is an expression L(z) on one fresh variable with

    L(T_i) = H(T),       L(z) a zero,        F^k L(z) = F^k z openly.     (B)

Take a join of F^k T_i and F^k H(T), tracking whole supplied inputs on each side. The copies are closed zeros, so the two exterior paths project independently. Continue every left mark to a clean stage, still tracking both histories. Each projected exterior has a unique individually persistent site by [L] §2 and [U] §264.1 (including at k=0). Indeed F^k has width one by multiplication and distinguishes the two fixed values. All separately named dispensable sites can be erased together by confluence. Changing just the persistent site thus reads F^k of its new filling openly.

Let the two selected occurrences be t and h on the left and right respectively. The right occurrence cannot be strictly inside t by cleanliness. If disjoint, cut both to get P with

    P(x,H(T)) = F^k x,             P(T_i,y) = F^k y

openly. Restoration to the actual stages before replay is allowed. Then C(x,s) = F^d P(x,H(s)) satisfies (A) for large enough d, impossible. This leaves t within h, including equality. Replace t by z inside h. Neither depends on an enclosing binder, and restoring t gives h, so the result L(z) is a zero. The two readings give (B).

More generally, if G(T) is a zero and

    F^k T_i = F^(k+1) G(T),         G(v) ~ a,              v_i = a,        (C)

the identical argument, using k+1 on the right, gives F^k z = F^(k+1) L(z) openly, L(T_i) = G(T). This specialized conclusion does not need (735).

Consequently the following are equivalent for this width-one F.

1. Some closed G satisfies F(G x) ~ x for all closed x.
2. Some closed G with G(T) a zero passes (C) for even one of the indicated tuples and anchors.
3. For some k and a zero expression L on z, F^k z = F^(k+1) L(z) openly.

To pass from 1 to 2, replace G by G0 x = F(G(G x)). The hypothesis at G x gives G0 x ~ G x. At a fixed a, F(G a) ~ a = F a implies G a ~ a by shift injectivity. G0 is zero-valued. Use a one-element tuple with v_i=a. The other directions are (C) and substitution.

Even a G satisfying 1 on all clean zeros suffices. For a fixed G its success predicate is c.e. and beta-saturated. If a counterexample x existed, run a clean wait searching for success at its own text, replying x on success. A success is impossible and a failure makes the test input clean. This last argument works without the width restriction.

Under (735) there is no such G. By [U] §268.1, F^k L(z) = F^k z for a zero L forces L(z)=z, by successive cancellation at a necessary free occurrence. In 3 apply this to F(L(z)), impossible by weak head divergence. In (B) we obtain H(T)=T_i. The clean-output reading [R] §2 gives H(X)=X_i openly, since the constant alternative H(X)=T_i would give T_i ~ a, and the inputs are pairwise distinct. More generally the final simultaneous search shows that if H(v) reaches *any* listed value, the value must be a. Thus with (735) even an arbitrary G with G(v) ~ a cannot witness F^k T_i = F^(k+n) G(T) for any n>0. Apply (B) to H=F^n G and use the impossible open projection. In particular no T_i ever repeats.

An unstructured witness w to F^k T_i = F^(k+n) w, n>0, gives disjoint sites in the comparison with F^k V for V=F^n w. Indeed nesting would give (B) and V=T_i, contrary to exclusion from im F. Thus P(x,V)=F^k x, P(T_i,y)=F^k y openly. This explains what a witness outside the tested fibre can do. There is no contradiction from disjointness without an anchored program.

## 2. A single operator

Take I = λu.u, delta = λu.u u, Omega = delta delta. Use literal pairs <a,b>=λs.s a b, alpha x = <0bar,x>, with Church numerals ibar in these fields. Inlined forms are written with square brackets. Let

    F[x] = Omega (L[alpha x]),       F = λx.F[x],          W_i = Omega ibar.

L is the normal-generator list [A] §2 with the spine numerals and exact dispatch of [D] §3. Here are specifications to remove any dependence on an oracle. With a fresh bound letter a, put

    N_j = λh.h I ... I   (j+1 arguments),      u_0=N_0,    s(t)=λh.t h I,   u_(j+1)=s(u_j),
    f = λr g t y z.r r g t (a E(t)) ((r r g s(t) y (g r g s(t))) z),
    g = λr g t.(r r g s(t) (a D(t)) (g r g s(t))) (g r g t),
    G_j = g f g u_j,       H_j(M,T) = f f g u_j (a M) T,
    B_j(M) = H_j(M,G_j),   L[M] = λa.B_0(M).

Use fresh binder names and literally expand expressions. The generators f and g are beta-normal. At each address j we have

    H_j(M,T) ->* H_j(E(u_j),B_(j+1)(M) T),
    G_j      ->* B_(j+1)(D(u_j)) G_j.

These are five and three head steps, respectively. E(u_j),D(u_j) are raw arms of the j-th link. Use three facts from [A] §2, [O] §2, [M] §2 and [D] §3.

* L[M]=L[N] iff M,N are connected on beta classes by the printed pairs as undirected links. For weights invariant under beta and these links, the score of H is the weight of the payload plus the tail score, that of G is zero and that of a child V applied to a tail T at j is score(V)+score(T)-weight(E(u_j)). These scores agree at convertible finished forests under the letter binder. Equivalently one can normalize the finitely many indices in finished forests. Both expansions preserve this score. The old payload persists once at cofinal finished stages, including with a free parameter.
* A join of L[M],L[N] in k,l parallel beta rounds, with idling, gives a finite walk

      M J r_1 --j1-- s_1 J r_2 --j2-- s_2 J ... J N.

  Each dash uses both raw arms at that address in either order. Each J is its own join with these same budgets or less. The empty walk is a direct join. Two consecutive dash addresses are distinct. In fact each nonempty interval has a unique minimum by the front-count recursion of [M]. Projection handles unfinished head blocks as in [O], without charging for moving to a finished forest. We do not add costs across the walk.
* In such a J with old literal pair packets or distinct raw origins at the two ends, replace each raw arm by its intended literal pair packet. The resulting total budget is at most k+l minus the sum of the booked savings on the raw arms. With both old, simply retain k+l. Project a join of two alpha packets to their fields with no increase.

For precision about the third fact, a raw arm has form t I C_side t <t,side> at t=u_j, normal when t is free. Normalize each u_j to N_j in one parallel round charging one to the opposite side by the rectangle. An old pair is a binder. Differently indexed or sided normalized arms cannot meet before a binder by the untouched last tag and weak-head factorization. The forced prefix before C_side N_j <N_j,side> costs at least j+3 rounds on the respective arm. Take the remaining head path to first binder for free by factorization, deducting both prefix costs before advancing either binder. From that binder the literal packet costs a computable b independent of padding, charged to the opposite side. This gives j+2-b per arm. See [D] for the normal guarded interpreter, Scott accumulator and literal self-reference. The first binder after discarding the tag has a literal number for the packet in a fixed continuation, so b requires no estimate for computing that number. The last decoding step at λs.M s is a beta contraction because M is a literal pair. No eta rule is used.

Give each candidate its own computable increasing sequence of padded addresses (a pairing with the padding). Use only its FIRST address meeting the required savings on both arms. Testing this is total by a finite prefix search at a given address. All unused addresses print the reflexive filler <1bar,I> on both sides. A filler cannot be the first filler in a walk starting from an alpha packet by the first-field comparison. Savings are never needed for matching identical raw origins. Candidate texts below are computed from the index and the installed template number alone. They require only finite syntax substitution, not evaluation of F or of the terms enumerated. The literal self-reference in [D] and [C] §1 therefore applies without modification except for the first-address rule.

### The prints

Use h_i=2i+2 throughout the main example. Let x_0=Omega, x_(2j+1)=W_(2j+1), and x_(2j+2) enumerate all closed syntax, with repetitions harmless. Define literal nested terms

    R_(i,p) = F^p[W_i]          (0 <= p <= h_i),
    B_i* = R_(i,h_i),          A_i = F^(h_i-1)[x_i].

B_i* is an input vertex, distinct in notation from the list constructor B_j(M). Print one link for each i

    alpha A_i   --   alpha B_i*                                  (chain)

with booked saving 20 h_i + 20 per arm.

Use exactly the call of [U] (571) for THIS F. Let J' = λa b.a b, Q' = λj.(guard_j F) with each application M N replaced recursively by j M' N', R' = λs q.q J' s and

    V(t) = λv p f.f (v v t R' Q'),       S(t) = V(t) V(t) t R' Q',          U=S(I).

Print also, for each written closed t, a link

    alpha S(t)   --   alpha U                                    (call)

with booked saving 20 per arm. One S(t) unfolds to F[S(t)] in at most 10 parallel rounds. Three head steps give R' S(t) Q', two more give Q' J' S(t), one releases the guard, two selective parallel rounds remove the guards (first J' M, then its pending application, recursively, without contracting M applied to the new bound name), one applies the binder of F. In particular every S(t) is fixed. The call links therefore give S(t)=U on all closed t.

For all closed inputs the kernel of F is exactly the least equivalence of the unwrapped links A_i -- B_i* and S(t) -- U on beta classes. Indeed Omega stutters and alpha is a literal cancellable pair whose first field excludes filler. The outer Omega also gives divergence, and the finished forms with one old payload give width at most one. A width of zero would make F constant. The singleton fibre below rules that out. Each W_i is outside im F since a Church numeral cannot equal a forest binder with divergent body. Omega has no last operand there, so also lies outside im F. Every link vertex lies in im F, using h_i>=2 and fixedness of S(t). Hence

    F v = F Omega       implies       v = Omega                   (all closed v).

In particular (736) and (735) hold. One can also prove (735) by the open packet comparison. A walk from alpha z cannot use a first dash, since all its raw vertices are closed and alpha z retains the free z. Projecting the empty walk gives H(z)=z. The chain links give

    F^h_i x_i = F^(h_i+1) W_i                                    (onto)

where the exponents are h_i and h_i+1. Thus the quotient shift is onto with actual zero witnesses W_i. At Omega the first k is precisely 2, by the index 0 link and the singleton fibre just proved. In particular (729) fails at n=2. This also diagnoses why the single diagonal at Omega does not iterate.

## 3. Separation, including genuine solutions

Here is a version that also gives an injection using a different driver. The X part may simply be omitted for the claim of infinitely many solutions. The odd chain endpoints below already suffice for that claim.

Let d=50, and let I^[d+1] mean d+1 separate arguments. Expand the two f,g under their own fresh a as in §2. Use the normal closed term

    N = λw_1 ... w_(d+1) v e t.
        (e delta delta)
        (λa.e f f g u_0 (a (alpha (v I^[d+1] v e t))) (e g f g u_0)),
    X(t) = N I^[d+1] N I t.

All displayed template syntax is expanded. In particular alpha is inlined in N. The e's guard the three would-be redexes, and v heads the recursive call. After the head prefix supplying all parameters and consuming I delta, X(t) is Omega applied to the list with two identity guards left, old field alpha X(t). One selective parallel round removes just I f and I g, leaving the new recursive call untouched and giving F[X(t)]. Thus X is fixed pointwise.

Use separate colours for every R_(i,p), one colour for all S(t), and separate additional colours for X(t) indexed by the beta class of t. Assign height p to R_(i,p) and zero height to the other descriptors. Suppose two different colours join in k,l parallel rounds. Minimize

    k+l + 20(p+q)

over such joins of literal descriptors, p,q their heights. A base W_i cannot meet any other colour by the outer form, using unfolding of S and X when needed. For the other comparisons we claim that we obtain a join F[x],F[y] of literal shells with total budget at most k+l+10 and, if X is involved, at most k+l-1. The inner descriptors x,y have different colours. Each R height has dropped by one. S stays S, and an X tag can advance within its beta class.

For R this just reads its literal shell. With one S (there can be at most one), advance it to F[S(t)] by the parallel rectangle, costing at most 10 on the opposite arm. Here and below a source advanced c rounds in a join costs at most c on the opposite side by the parallel diamond rectangle.

For X first deduct d rounds from at least one X arm as follows, BEFORE changing S. Until d initial dummy binders are consumed, only the head contraction among those binders and steps in the last tag are available. Each round can consume at most one binder. Prior to d the arity is at least five. All reducts of R or S have head-spine arity at most four. For R this is immediate. For S use weak-head factorization with its restricted suffix preserving arity. The head stops through V V t R' Q', R' S Q', Q' J' S and the guarded F applied to S have at most four operands. After substitution the head is J' (J' delta' delta') M with delta'=λu.J' u u and M the guarded list. The recurring stops through J' delta' delta' M and delta' delta' M have at most three. No head computation enters a tag. Against another X, if neither has spent d rounds then the displayed last operands in the common endpoint give convertible tags. Thus at least one X arm spends d rounds. Remove those rounds and retain the advanced tag t' on that arm, which changes no colour.

Push the remaining rounds past the deterministic head prefixes to the Omega shells still with their two guards, at no increase. To spell this out, a weak-head prefix followed in parallel from its source can be replayed after one parallel round to a parallel reduct of its endpoint, by the contracted-or-retained head-redex argument of [P] §8. Iterate through the remaining rounds. From the common join target both new endpoints are on the same deterministic head computation, and at Omega with a list operand every further head step stutters. Hence the endpoints agree. This works also after advancing an opposing S as above. Bypassing the removed initial X prefix leaves a shell with the old call X(t') using the new tag, since the initial removed binders are unused. Clear the two guards simultaneously per X side, charging at most two total to the opposite arms. The resulting total budget is at most k+l-d+10+2, as claimed.

Strip Omega (only stuttering) and project the shell join to a walk of §2 on alpha x and alpha y. If empty, projecting the old fields gives a cheaper different-colour join. Indeed a positive R height dropped, or X saved at least one. Otherwise start at a child which is not S. This is a strictly subterminal R_(i,p) with p<h_i or an X. When a J compares two descriptors among these children, terminal B_j* and S, a different-colour comparison is impossible by minimality. Here is the full cost check. Each raw B_j* adds only 20 h_j to the potential and saves 20 h_j+20. A raw S adds zero and saves 20. Any old child has potential no larger than the corresponding original descriptor. With at least one raw end this beats even the surcharge 10. Adjacent dashes have distinct addresses, so the raw ends in such a comparison have distinct origins. No estimate on the colour or height of an A_j is needed. There is no disjointness assumption on the A_j. An A_j may coincide with an R descriptor, U or any other fixed class.

The first dash cannot be entered at B_j* or S. It must enter at A_j and exit at B_j*. The next dash cannot start at S, or at B_m* since the adjacent addresses are different and there is only one chain address per index. It must also enter at an A and leave at a B*. Induct along the walk. The final B* cannot meet either possible old child, including S. This is the contradiction.

All the stated colours separate. In particular X(t)=X(u) iff t=u in beta, and every odd index i has

    F B_i* = F^(h_i+1) W_i = F^h_i W_i = B_i*

by x_i=W_i. These solutions are distinguished as whole closed beta classes even though the outer head computation gives no binder. In the rest of the proof only separation of the R's and U is used.

## 4. Roots, delayed predecessors and actual changes

Write D0 for the complement on beta classes of all R_(i,p), 0<=p<=h_i. This is independent of the dispatcher D. The kernel graph in §2 has oriented edges B_i* -> A_i from pairwise distinct sources. Call links are loops at U. Each weak component has at most one nonsource. Indeed a finite simple path joining two nonsources would have its first edge pointing to the first vertex and its last edge pointing to the last vertex, forcing two outgoing edges at some vertex. Loops do not bridge different vertices. Therefore F is injective on the complement of the B_i*. Moreover D0 is forward invariant. If F z=R_(i,p+1) then z is in the component of the nonsource R_(i,p), p<h_i. Thus z is that input or a B_j*, and no W_i has a predecessor.

A root here means x in D0 outside im F. Every clean zero is such a root. Every reduct of an F output has a cofinal continuation retaining the proper closed zero Omega (in the literal shell it is always present). The same is true of W_i. To see the cleanliness exclusion take a join first, then a clean stage, still on the literal shell side whose Omega cannot disappear. Two roots' forward paths can meet only at equal times from the same root. Cancel in D0 until the shorter time is zero and use absence from im F. In particular none repeats. For n>0,

    F^r x = F^(r+n) w                                                 (E)

forces w=R_(i,p) for some i,p. Otherwise cancel r times inside D0. In particular every such w is a zero regardless of presentation. Conversely onto gives (E) for some r,w at every n, by iterating the inverse on quotient classes. This needs no syntax-to-closed-program principle.

### The least one-step delay

For a root x, the least k in F^k x = F^(k+1) w is precisely

    min { h_i + d : d>=0, F^d x = x_i }.                              (F)

The right side is nonempty and gives valid witnesses by the chain links. In the other direction, k>0. If all the inputs x,...,F^(k-1) x had singleton fibres for their images, cancel to put x in im F. Let r<=k-1 be the first failing index. Then F^r x is a vertex of a nontrivial link, necessarily A_i=F^(h_i-1) x_i, since the path avoids B_i* and the call links are trivial. If h_i-1>r, the first r singleton fibres again put x in im F. Otherwise cancel h_i-1 of them to get F^(r+1-h_i) x=x_i, as required.

In particular for h_i=2i+2 at each K only finitely many root classes have a witness by K, since for each i,d there is at most one root by injectivity on D0. There are infinitely many clean zeros, e.g. §1. Thus there is no uniform delay even on the clean promise. There is also no beta-invariant computable numerical upper bound total on that promise. Any such numerical function must be constant there. If two clean inputs had different outputs, run a clean wait searching for the function to return on its text, replying with one of those two inputs whose value differs from the answer. Failure to halt leaves a clean input and success contradicts invariance and correctness on the promise. Forward witnesses may still be found by a noninvariant search on texts.

If instead one constructs the example with h_i=2 for every i, all preceding arguments through (F) remain valid, except for the conclusion of unboundedness. Every input has delay <=2 in that version. It still has (736) and no closed inverse by §1. This is a separate control, never a change of operator inside a proof.

### A genuine mixed change

Take the actual call instruction at address l with E(u_l)=alpha S(t), D(u_l)=alpha U, where t can be a missed label of [U] (713). Front-expand the old path from level zero down to B_l. At this occurrence use instead

    H_l(alpha y, B_(l+1)(alpha x) G_l)

and keep the same outer Omega and binder. Denote the resulting program by P(x,y). The front expansion on x and back expansion on y show

    P(x,U) = F x = P(U,x)       openly.

At x=y=U this is an actual joint expansion of the two calls, using S(t) on the front and U on the back. More explicitly start F[U] and F[S(t)], forward their old paths to level l, use front on the first and back on the second, and reduce the two printed arms to their intended packets. The old U is at the child and the old S(t) at the root. Replacing just these disjoint old call positions gives the displayed expression. This is a whole-call claim, not a claim about a specific bare seed path in every join.

Use the weight which is 1 on the packet component of alpha U and 0 elsewhere. The score from §2 for this mixed forest is

    [F x = U] + [F y = U] - 1.

Earlier fronts add zero net score. A direct old forest has score 0 or 1. Thus if neither input maps to U the mixed value is outside im F. It is not a W_i by the divergent forest body, so is a root. This includes P(Y,Y) for every genuine fixed Y other than U. It also includes all P(T_i,T_j) of §1. These give infinitely many distinct roots, for example along i=j by using the indicator weight for alpha T_i. Indeed F T_i are pairwise distinct and differ from U, so the corresponding scores are 2 at i and 0 at the other diagonal entries.

One can also take a *single* clean operator T with P(T u,T v) a root for every closed u,v, as in [the mixed test](mixed.md). Include the positive search for any F(T u)=U, replying K Y for Y fixed different from U. This is incompatible with a hit. For infinitely many distinguishable such changes, include [L] §1's first-event test (2) with a=U,b=Y. Then F(T u)=F(T v) implies u=v by [L] §1 at unary F. Weighting by alpha(T u) separates the diagonal pairs and, fixing a distinct v, separates off-diagonal pairs with different u. Thus distinct separable labels are allowed. The same wait can include the other compatible first-event tests in [mixed.md](mixed.md). The proof of (E) and the bounds below never require a particular spelling of w.

## 5. No arbitrarily long past at any fixed stage

This requires more than the kernel graph. An argument just following dependencies between clauses risks an infinite regress when a written x_i is itself an arbitrarily complicated class. The next descent uses the actual finite join instead.

Fix a root x, r>=0 and t=F^r x in D0. For every i for which F^b W_i=t at some b>=0, write b_i for that unique b. There cannot be two times because that would make t periodic. Necessarily b_i>h_i by separation from D0. If (E) holds, w=R_(j,p) by §4, so b_j=r+n+p.

**No missing level.** For every integer l>=1, if t=F^q y at any q>=r+l, there is some i with b_i=r+l.

Suppose this level is absent. Put C=r+l. Call the following literal starting paths low:

* F^p[x], 0<=p<=r, with remaining distance d=r-p to t.
* R_(i,p), 0<=p<=h_i, whenever b_i exists and b_i<C, with remaining distance d=b_i-p.

Thus each has p+d<C. A high path for this comparison is any F^q[y] with q+d>=C, y an arbitrary closed text and the same remaining distance d to t. These high labels concern written lengths, not a purported invariant on beta classes. The assumed long past gives a low/high equality at d=0. Minimize

    k+l' + p

among joins of low and high paths at any common remaining distance d, using total parallel budget k+l'. Necessarily q>p. For p=0 the low start is x or W_i, outside im F, impossible.

Peel the two literal F shells and project to the §2 walk. The left child is low with remaining distance d+1, the right child is high there. Every unwrapped vertex v in the walk satisfies F^(d+1) v=t because each comparison is an equality and each dash is in the kernel of F. The empty walk contradicts minimality by the drop in p. In a nonempty walk there is no filler and no call dash. The latter would make t=U. A chain dash i implies

    b_i = h_i + d + 1.

When b_i<C its B_i* is low with remaining distance d+1. When b_i>C, its A_i=F^(h_i-1)[x_i] is high there, since (h_i-1)+(d+1)=b_i-1>=C. The equality case is precisely the assumed missing level.

The old left child cannot encounter a B* first. It is in D0 or is a strictly subterminal R. The walk must enter at A_i. If b_i>C, this first J gives a cheaper low/high comparison using the old left child, by the pair projection and the booked saving. Otherwise leave at the low B_i*. The next dash must again be entered at A_j. Its B_j* would differ by separation, since adjacent addresses differ. If b_j>C use this J between the previous low B_i* and the high A_j. The saving on the B_i* arm alone pays strictly more than its entire new p=h_i. Otherwise continue with a low B_j*. Finally the last low B* must meet the old high child, giving the same cheaper comparison. Every comparison uses a single projected J with the previous total budget as an upper bound before deducting the raw savings. This contradiction proves the assertion. It uses no test of whether an arbitrary x_i has a preferred beta representative.

For (E) with n>0 this yields n distinct indices realizing b_i=r+1,...,r+n. For each of them h_i<=r+n-1. Thus for h_i=2i+2,

    2n <= r+n-1,       so       n <= r-1.                              (G)

There is no positive excess at r=0 or r=1. For a strictly increasing computable schedule h_i>=2 the same proof gives h_(n-1)<=r+n-1. In particular one may prescribe arbitrarily large computable lower bounds on the earliest time needed for each excess by choosing a sparse enough schedule before constructing F.

In the main example the entire past of t, even counting t itself, is finite. The past here is the set of all beta classes w with F^s w=t for some s>=0. For w in D0 cancel inside D0 to get exactly x,...,F^r x. For other w the list is exactly all R_(i,p) with b_i defined, 0<=p<=h_i. Indeed b_i>h_i. For r>=1 every such b_i<=2r-1 by (G) applied to W_i when b_i>r. Therefore h_i<=2r-2, so the count is

    r+1 + sum over defined b_i of (h_i+1)   <=   r(r+1)       (r>=1).

For r=0 it is 1. This includes witnesses with binders, without a prior zero requirement. The summands are disjoint by separation. A complete backward history would imply arbitrarily large finite past lengths, impossible by (G) and nonrepetition. Any representative of any phase of the quotient orbit of [x] has a forward iterate equal to a forward iterate of x, by the definition of the common-time quotient and translation by a sufficiently large positive time. Its past therefore embeds in that finite past as a subset. This proves the claimed absence of coherent lifts, even after changing representatives. Meanwhile for every n the surjective shift supplies some r and w as in (E).

## 6. Status and remaining implication

The one-operator example refutes a proposed exclusion, including at a singleton one-step Omega fibre, and separates arbitrary closed preimages after a wait from both a closed inverse and unbounded depth at a fixed forward stage. Even the whole past may be finite at every stage along a mixed root orbit. The finite-past claims are about root orbits and their phases only. In particular D0 also contains U and the fixed X(t), where arbitrarily long pasts exist. The example is not a finite-count candidate. No claim is made about exhausting all its fixed points. The true infinite family here comes from the chosen literal control and says nothing by itself about all operators with onto common-time shift.

The precise still-missing question is whether, under finite nontrivial exhaustion, mere positive certificates at the simultaneous clean tests must produce a return to a listed basin through a program that preserves an anchor, or yield an additional fixed solution some other way. Under width one and (735), §1 excludes such an anchored witness unconditionally. An extraction of such an anchored witness using only the two known fixed classes, their common S collapse, the (739) fork, the one-step Omega test and bare onto would also have to work on this control, where §1 rules it out. The control already has infinitely many fixed classes. It refutes no argument whose conclusion is a further fixed class or whose proof makes essential use of finite exhaustion. The diagonal at Omega excludes only delay 0 and 1 here. Searching for witnesses on codes cannot remedy the missing closed realization.

## References and provenance

All source references below are at git 9080c1098a6fda54fb3b8ee77c96bab4b57fadb0 in mhenglein/TLCA-25-closed-fixed-points. Current main supplied b93cc680c04d4a13bb734b0ee6239fb62a97c00c. For the mixed test see [mixed.md](mixed.md) at e014e6a202ad867d8a163fd202ab6d2856fb37c8.

* [U] notes/universal-dec20.md §§205, 264-270, especially (571), (735)-(742).
* [R] notes/return-obstruction.md §§1-2, [W] notes/binder-return.md, clean waiting program.
* [L] notes/linear-images.md §§1-2, simultaneous operators, projection and multiplication.
* [A] notes/finite-without-return.md §2, normal generators, cofinality and score.
* [O] notes/ordered-links.md §2, token projection through unfinished heads.
* [M] notes/marker-pairs.md §2, ordered walk and nonrepetition of adjacent addresses.
* [D] notes/fixed-endpoint.md §3, protected spine numeral, literal dispatch, sparse costs.
* [C] notes/contractive-tails.md §1, literal self-reference.
* [P] notes/recursive-receivers.md §8, projecting through weak-head steps.
* notes/equivariant-numberings.md §4, common-time shift and actual periodic classes.

## Additional conclusions in the companion notes

* menu.md proves a general timing dichotomy, finite-menu obstruction, and unbounded variation of the actual predecessor beta class on spellings of each clean input for these controls.
* fibre.md gives a strictly weaker sufficient local test for (735) and its scope.
* branching.md gives one F with all finite excesses at time 2 on Omega but no infinite history there, retaining the sparse finite-past result on every other root, including the actual whole-call mixed changes.
* [A separate one-class installation](certified.md) retains the onto property and the singleton fibre. Its proof uses only the kernel argument, and does not transfer the separation result.
* [Verification scope](onto-checks.md) records the temporary Lean and finite beta tests.
