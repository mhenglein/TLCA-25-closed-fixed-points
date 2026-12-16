# Two classes of printed answers and an unprinted injection

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784676129) · [Initial proposal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784738159) · [Comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784800780) · [Two menus](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784843946) · [Repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784955842) · [Escape](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7785072414) · [Checks](../reviews/printed-answers.md)

**Question.** Can one list print actual fixed points in two different classes and link every member of each of two large families to its own representative? Yes. Can those classes exhaust the fixed points in this construction? No. Even the simultaneous identifications below leave a copy of all closed β-classes. The unrestricted problem is open.

## 1. Statement

Use finite terms modulo pure β, writing = for conversion and →* for reduction. For any computably enumerable equivalence D of closed terms containing β there are closed F, X and Y with these properties.

* F is injective modulo β. All X(t) and Y(t) are F-fixed, for **every closed t**.
* X(t) = X(u) iff t D u. Also Y(t) = Y(u) iff t = u.
* Every closed W giving an eventually repeating orbit of W g under g for both g = Ω and g = Ω Ω gives W F = Θ F. This includes every pointwise fixed-point choice. Here Θ is Turing's fixed-point combinator and Ω = (λx.x x)(λx.x x).
* The X and Y images are disjoint from each other and from the specializations p(F) of **all** productive open p(h), including ones without these tests. Productive means that for every i there is a reduction exposing i successive unary h heads. Here h is the only possible free variable.

Take D universal. X is constant on *all* closed inputs and all pointwise choices give one other value. Both values actually occur among the prints, and these are the only two values printed. Yet F has countably infinitely many fixed classes by Y. Distinct closed normal numerals suffice for the lower bound.

The new issue compared with [the two tests](closed-choices.md) and [the earlier changes of decoder](fixed-changes.md) is that even the X family we must **separate** from the productive choices now appears among the raw prints. An argument that simply follows a single old input can hit a print of its own kind. We compare the entire list including pending reductions.

## 2. Syntax and realization

Follow the [normal generators](finite-without-return.md#2-normal-generators) with two kinds of prints. Write d for five **separate** variables f₀ f₁ g₀ g₁ n and d* for the corresponding closed arguments f₀* f₁* g₀* g₁* N. Each occurrence of d or d* in an argument list expands to those five arguments. Use I = λx.x, K = λx y.x, the Church numeral 0 and s(k) = λu v.u (k u v). With d free put

    C(d) = λx a.f₀ d a 0 (a x) (g₀ d a 0).

Choose the following menus, normal when k,d are free.

    P₀(k,d) = n E(k) d I,       Q₀(k,d) = n E′(k) d I
    P₁(k,d) = U(k) C(d),        Q₁(k,d) = V(k) C(d).

At even levels k, E,E′ enumerate pairs in D, covering D up to β. At odd levels U enumerates the W of §1 and V gives Θ. These are equalities of program outputs modulo β at numeral indices. The orbit tests are positive searches in finite proofs. Use a total schedule of finite trials with default I,I or Θ,Θ respectively. To realize any of the four programs use representability on numerals and a term interpreter as in the normal generators. Guard each application in its syntax recursively by replacing M T with k I I M′ T′, avoiding capture. One further k I I in front of the result ensures variable head even at U,V. The guard disappears at every numeral.

For r in {0,1} let b = 1−r. Set

    fᵣ* = λd a k y z.fᵣ d a k (a Pᵣ(k,d)) ((f_b d a s(k) y (g_b d a s(k))) z)
    gᵣ* = λd a k.(f_b d a s(k) (a Qᵣ(k,d)) (g_b d a s(k))) (gᵣ d a k)
    N   = λt d z a.f₀ d a 0 (a (n t d I)) (g₀ d a 0)
    R   = λt v d z a.f₀ d a 0 (a (v t v d K)) (g₀ d a 0)
    F   = C(d*),            X(t) = N t d* I,           Y(t) = R t R d* K.

Here X and Y as closed operators abstract t. In reductions X(t),Y(t) mean the displayed applications with t inserted. All five members of d* and R are closed **normal** terms. C(d) in a print is open syntax, so no self-referential text is required.

Use a free observation variable a. At level i of parity r, k can be any closed index convertible to the numeral for i. Write

    Hᵢ(M,T) = fᵣ* d* a k (a M) T,         Gᵢ = gᵣ* d* a k,
    Bᵢ(M) = Hᵢ(M,Gᵢ),                     L(M) = λa.B₀(M).

Take literal 0 in L. Then F t → L(t), X(t) →* L(X(t)), Y(t) →* L(Y(t)). The latter two weak head paths take seven and eight contractions, respectively, before their first binder. For the two list blocks use unnormalized successor in the new indices and keep the old k at the parent. Writing P,Q for Pᵣ(k,d*),Qᵣ(k,d*), we have

    Hᵢ(M,T) →* Hᵢ(P, Bᵢ₊₁(M) T),         Gᵢ →* Bᵢ₊₁(Q) Gᵢ.             (1)

The blocks take nine and seven contractions. Bᵢ(Q) and Bᵢ(P) join by one front and one tail expansion, respectively. Equality ascends one level by expanding both fronts, using numeral indices up to conversion. Thus F P = F Q for every link.

The even links prove X(t) = X(u) for t D u by fixedness. The odd ones give F(W F) = F(Θ F) for each passing W. By [A108 §2](closed-choices.md#2-why-the-tests-can-be-repeated), W h has a weak head path to h q(h) with λh.q(h) also passing. Indeed eventual repetition cancels to a positive period since neither test operator has a binder reduct. Consequently

    W F = F(q(F)) = F(Θ F) = Θ F.

Thus every printed pair already agrees and consists of fixed points. We deduced this without assuming injectivity. For any productive p(h), exact weak head factorization gives a path to h q(h) with q productive. To see this use each finite display in turn. At the first variable head there must be exactly one argument and the remaining display reduces inside it. The deterministic first path is independent of depth. At F this gives a weak head path to the first binder L(q(F)).

## 3. Balancing an unfinished comparison

We will need the scoring argument of A123 at an **arbitrary common reduct**, with weights assigned to source descriptions. A term might have several descriptions. We do not assume their weights agree in advance.

Measure a term by counting one per variable, binder and application, except that each literal closed occurrence of a member of d*, R, I or K counts just one for the whole subtree. Use the outermost such occurrences. All these atoms are normal. Substitution of one atom for a free variable never increases size. Existing atoms are closed and each variable replaced costs one. In particular contracting an application of a nonatom abstraction to an atom strictly decreases size.

A forest at level i is Hᵢ(M,T) with T a tail at i. A tail consists of zero or more forests at level i+1 applied right-associatively to Gᵢ or to a fresh variable. Allow independent closed indices convertible to the required numeral. All payloads are closed, and the observation and tail variables are distinct. Give integer weights w to the allowed payload descriptions. Include all raw prints for the allowed indices and require both prints at i to have a common weight cᵢ independent of index spelling. Put

    score(Hᵢ(M,T)) = w(M) + score(T)
    score(V T) = score(V) + score(T) − cᵢ           in a tail at i
    score(Gᵢ) = score(tail variable) = 0.

Both blocks (1) preserve score. Suppose any two allowed payloads reaching a common term of size less than m have equal weights. Then any two forests at the same level reaching a common term of size less than m have equal scores. Likewise for two tails at the same level.

Use simultaneous induction on that common size and [exact weak head factorization](../research/claims/C019.md). After an initial segment of deterministic weak head steps, the remaining reductions keep the outer head and spine, allowing internal reductions of a head abstraction and separate reductions of the operands.

* At H the head steps repeat arities 9 through 1 forever. After any number of whole blocks (1), both stops have the same arity as the endpoint. With at least two operands left the last two are a M and T for the current node. Compare these separately. The wrapper head a stays free, so the payloads have a smaller common reduct. Apply induction to T.
* With just T left, compare T as before. Open the two head abstractions at the **same fresh z**. Their bodies are precisely the first expansion in (1) with z in place of T. They have a smaller common reduct. This comparison recovers the weights of the two current M, since those expanded forests with a variable end have score w(M). There is no need to contract the final redex at the common term. The common head abstraction is uncompressed since its body, like every reduct of H, has no abstraction reduct and has a perpetual head computation. In particular the body cannot be normal, by confluence and the perpetual head computation at each stop.
* A tail variable can only meet itself. Two G sources already have equal score. In V T the operator V cannot expose a binder, so reductions split. Against such an application G must take at least one full block. Before the seventh step its immediate operator has an abstraction reduct, a property inherited by all its reducts by confluence. After the block the comparison splits. Apply induction to the two parts and subtract the common offset.

The enclosing applications in these comparisons cannot be atoms. This proves the assertion. Taking weights to be the indicator of any β-class, §2 ensures the hypothesis about prints, now for every m. Comparing L(x) and L(y) under their binder proves injectivity of F.

## 4. Keeping the answers apart

Give each X(t) the colour of its D-class of tags, each Y(t) the colour of its β-class of tags in a disjoint copy, and every productive p(F) one further colour. The two raw prints at every level have the same colour by their literal syntax in §2. In particular U(k) h and V(k) h are productive at the odd indices even with the guards still present. Productivity is invariant under β by confluence at every finite display.

Suppose differently coloured descriptions reach a common reduct of least size m. If this is a binder, factor to the first binder on both sides as in §2. Each is L of a payload of the original colour. The common binder is uncompressed since its body has the perpetual head computation of §3. Apply §3 to the bodies, using weight one for the first colour and zero for every other colour. The payload hypothesis holds by minimality. The scores should agree, impossible.

### Application stops

At least one source is X(t) or Y(t). Factor its reduction at a stop before the first binder. If at least one argument has been consumed, all remaining operands are normal atoms, even after the internal suffix. The head abstraction is **not** an atom.

Indeed if p arguments remain, the head has exactly p+1 binders, with unused penultimate z. The indicated binders persist. An extra binder would persist on supplying the remaining arguments, contradicting the perpetual head computation of the supplied body.

This excludes I,K and the stage and tail generators by arity or the used penultimate parameter. N has eight binders and R nine. Only Y just after t could still have eight. At that stop the recursive call in the payload is headed by the first binder v where N has the tuple's n. Only the inserted tag can reduce there. Thus contraction at the common endpoint with the next atom strictly lowers size by §3, contradicting minimality.

At the initial stop we see literal N t′ d* I or R t′ R d* K, with t →* t′. Against another initial stop the last argument distinguishes the two kinds and a common tag reduct equates colours. It remains to exclude such an initial stop against a productive specialization.

### Restoring the free head

Mark the copies of literal F substituted for h in p(h). A bare mark whose content reduces internally still represents h. If the marked abstraction supplies a binder at a boundary redex, mark the whole contractum, recording the application of the open reading to the restored argument. Do the same once more for the second binder. At each step, ignoring internal reductions of marked regions gives an open reduct of p(h) after reading back. At a boundary contraction the reading is unchanged. At an external contraction copy, erase and substitute also in the readings, using fresh names. Inner marks absorbed at a boundary are accounted for in the recorded argument.

The three possible whole marks contain reducts of F, F u after the first contraction, or F u v after both, allowing arbitrary substitutions in u,v. They have respectively two, one or zero available binders. The first two are actual abstractions. After supplying the binders the head cycles forever even with the observation variable replaced by any term. In fact no step of the head cycle calls the observation argument. Thus none of these regions can be in a normal term.

In the literal initial stop every position outside the tag is either in a normal constituent or on the application spine. Every proper application prefix can expose at least two binders. A whole application there cannot be a mark. The full application reaches one binder and is also ineligible. Hence all surviving marks lie inside t′. Reading them back leaves an application that can still expose its binder with h free, impossible for productive p(h) by confluence. This proves §1. Neither the comparison nor its termination uses normalization of the tag.

## 5. Boundary of the result

The earlier tentative argument from the ignored final parameter alone fails. For example a productive open term (λz.h q(h)) I can have a pending binder ignoring z. The changed order puts t first and §3 charges literal closed atoms. Also, mere conversion of a print to a desired fixed point does not put its literal spelling into the smaller comparisons. The U,V menus work because the **unsimplified** print has the form p(F) with p productive.

The proof shows why adding more links between the X inputs cannot rescue this candidate. The Y calls use the same installed generators but keep the recursive argument outside the tuple. They remain distinct for every D. The next question is whether an additional menu of certified closed fixed points can absorb such calls while retaining the separation argument on the raw prints. In particular, can one use actual proofs of x = F x that need not have a literal successor of the kind in §2?
