# Recursion in the argument that consumes a list

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796597244) · [Comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796666230) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796764107) · [Powers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796795437) · [Two images](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796861497) · [First image](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797125534) · [Projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7797299534) · [Review and checks](../reviews/recursive-receivers.md)

Use closed untyped terms modulo pure β unless free names are shown. Every count is on the whole closed quotient, including terms without normal forms. A **zero** has no abstraction reduct. An application with a zero operator keeps its outer application forever. A term is **root-active** if every reduct can still reach a redex at the root. In particular such a term is a zero.

In [Separate inputs](separate-inputs.md) some calls keep their leading lambda. Here the next solution can **consume** that lambda. For the literal lists J below consider

    X = (J p) X.

Call X a self-receiver. This equation always has a closed injection W(t) of solutions, even when J itself has only one output class. The same multiplicity holds for recursive systems with changing state. Thus even two distinct observations of this form at fixed points are easy to arrange, given two fixed points. What matters is how they arise.

* At **one periodic point** W(t) of an arbitrary F we get infinitely many F-fixed classes, or a restriction on the whole image of one power. Following sufficiently many equations of the displayed kind, even changing lists and payloads, must lead to a stationary value W(B z) with a uniform closed B on the original input z. In particular two different tag formats at periodic points force infinitely many fixed classes.
* With a suitable injection L, one periodic W(L t) suffices for **one periodic class or infinitely many fixed classes**. Here J and L must meet the joint hypothesis in §6.
* A zero different from W(t) sent to W(t) gives the stationary conclusion without any return hypothesis. For F taking a zero value, §8 gives the strongest version. If one observer on the first image of F meets two different formats, F has infinitely many fixed classes. The two source terms need not be zeros or have any periodicity.

These are ordinary proofs. No argument here forces the requisite hit in every prospective finite example. [TLCA 25](../research/problem.md) remains open.

## 1. Follow any one receiver

Use the [literal A123 lists](open-payloads.md#1-applied-labels). At a free index i, E(i),D(i) are normal with head i and give the prescribed endpoints at Church numerals. Write s(i) = λu v.u (i u v). With fresh binders put

    f_A = λf g i y w.f f g i (A E(i)) ((f f g s(i) y (g f g s(i))) w)
    g_A = λf g i.(f f g s(i) (A D(i)) (g f g s(i))) (g f g i).

In a **stage** or a **tail** the designated receivers A,B,C,R,U,V,W are zeros. Distinguish occurrences even when their values coincide. The schema is finite.

    stage      f_A f_B g_C i (R M) T
    tail T     g_U f_V g_W i       or       (stage) T

Allow arbitrary terms for M and i and different endpoint programs at different generators. Allow a leading I = λx.x applied to the first f_A or g_U. The standard stage at numeral k̄ with receiver a and payload p uses a everywhere, M = p and the base tail at k̄, without the extra identities. Write Jₖ(p) for its abstraction over a, fresh for p, using a single list, and J for J₀ or a specified Jₖ. This notation is supplied by a closed map on p. Stages are root-active by the repeating five head steps and [weak head factorization](../research/claims/C019.md). Base tails expose a permanent application after three steps. All tails are zeros.

**Strict comparison.** Given two stages reducing to a common term N, each designated receiver in the first has a common reduct with some designated receiver in the second of size strictly less than |N|. Size counts syntax nodes. The assertion holds for two tails too. It concerns only the printed receiver positions, never arbitrary subterms of i or M. It requires neither distinctness nor a bijection of occurrences.

For the proof also admit a fresh variable γ in the g slot and the neutral tail γ f_V γ i. Permit a fresh variable as whole field or whole tail. Variables introduced by opening binders are fresh for the compared receivers. Use simultaneous induction on |N|. Factor both reductions into weak head steps followed by a restricted suffix. At a binder with pending arguments that suffix acts separately in its body and the arguments.

The complete blocks with original field L have the forms

    f_A f_B g_C i L T  →*  f_B f_B g_C i (A E(i))
                                ((f_B f_B g_C s(i) L (g_C f_B g_C s(i))) T)
    g_U f_V g_W i      →*  (f_V f_V g_W s(i) (U D(i)) (g_W f_V g_W s(i)))
                                (g_W f_V g_W i).

Use γ throughout for an unfilled g slot. Each old designated occurrence has at least one descendant and every new one has such an origin. Track the chosen occurrence through all complete blocks. Dropping an initial I also preserves it.

At stage stops the pending arities are 5,4,3,2,1 and possibly an initial 6. They have to match. At 5 or 6 compare generators, fields and tails separately. In a generator the position A E(i) or A D(i) stays under variable heads, with its own outer application intact since A is a zero. Strip down to A on both sides. Similarly strip a whole field R M. A bare field variable cannot match such an application. For a tail use induction. At 4 through 1 open **all** remaining binders of the head abstraction using the same fresh names on each side. The smaller bodies compared there come from the displayed expanded stages with the unfilled positions still variables. Compare the pending actual arguments separately too. Between the body and those arguments every old occurrence is covered.

For tails a permanent stage applied to a tail can only match another such application after head steps, since all earlier base stops have an immediate operator reaching a binder. Compare the children separately by induction. At matching base stops 3 or initial 4 compare generators directly. At 2 and 1 the opened bodies are applications of stages to tails as in the second expansion, so use the same split and again compare the pending arguments separately. Neutral tails match only like heads and retain their first operand f_V. A bare tail variable can match only itself. All recursive uses compare strict subterms of N, also when opening a body. This proves the assertion.

Write Y ↝ R when Y = Jₖ(p) R for some literal list, starting level and closed p, with R a closed zero. By strict comparison ↝ is a partial **function** on classes, across all the lists. Every source is root-active. Any solution of X = Jₖ(p) X is automatically a zero, since the head steps at a standard stage work for arbitrary receivers.

## 2. A solution carrying any closed parameter

Put [t] = λh.h t. A second available format is λh.h t I. A **format** here chooses one of these spellings, fixed throughout one definition of W. Distinct formats cannot agree. Let J and p be fixed and closed.

    D₀ = λv q.q I v q
    Q  = λe v q r.stage(v v q r, p; e)
    W(t) = D₀ D₀ Q [t].

The body of Q is the literal standard stage with the indicated receiver everywhere. Prefix the first f and the first g of the base by e, as in (e f_A) f_B …, and recursively write each application L M in p as e L′ M′. No other occurrences change. Thus D₀,Q are closed normal forms. At e = I the payload reduces back to p. In particular Q does not contain W as a constant.

After the first two head steps we have Q I D₀ Q [t]. After four more we have the stage with a leading identity on both generators as above, and **every** receiver exactly W(t). So W(t) = J(p) W(t). Call the last step exposure. Up to exposure every stop retains the final operand [t]. Afterwards the final operand at every weak head stop is a tail, hence a zero. These alternatives cannot match even after the restricted suffix. If both sides are pending, equality of the final operands recovers t and the format. If both are exposed, §1 gives a smaller common reduct of the two W calls themselves. Minimize common size to conclude

    W(t) = W′(u)  implies  same format and t = u.                      (1)

The other data may differ. Free names in t,u are allowed. In particular this is an injection on the entire quotient. If two different fixed classes of F are given, even the **same observer** λz.W(z) takes them to different self-receivers. Consequently the mere existence of two different such observations adds nothing to the hypothesis of two fixed classes.

### Changing the state

Consider any finite nonempty system of these rows, one per variable, with arbitrary expressions pᵢ,Uᵢ in s and X₁,…,Xₙ and any choice of successor j = j(i).

    Xᵢ = λs.(Jᵢ(pᵢ)) (Xⱼ Uᵢ).

There is a closed injection into the simultaneous solutions, injective even at any row applied to any fixed closed state. Use Church pairs ⟨s,t⟩ with projections π₁,π₂. Use row selectors cᵢ = λx₁…xₙ.xᵢ. Form

    V = λv k.k A₁(v) … Aₙ(v),       Zᵢ(P) = V V cᵢ [P].

Use the first tag format. The arm Aᵢ(v) abstracts r over the literal standard stage of Jᵢ with payload pᵢ and receiver

    v v cⱼ [⟨Uᵢ,b⟩],       b = π₂(r I).

In pᵢ,Uᵢ replace s by π₁(r I) and each Xₗ by λs′.v v cₗ [⟨s′,b⟩]. The arm is written directly, without an outer application of Jᵢ. This is a finite term. Unfolding shows Xᵢ(t) = λs.Zᵢ(⟨s,t⟩) solves the system.

Every Zᵢ(P) is a zero even for arbitrary closed P. Its weak head reduction through selection retains [P] until the step exposing a stage. If calls agree with different second projections, take a least common size over all such comparisons, allowing arbitrary closed packets and rows. Two pending stops give P = P′, and a mixed stop is impossible by the final operand. Two exposed stages give a smaller join by §1 between calls whose packets still have those different second projections. Indeed [P] I = P, and the new second component b is unchanged by projecting the new pair. The contradiction proves the injection. No assumption on the behavior at other states entered the argument.

## 3. An open return with an occurrence in a receiver

The following larger class is used to analyze operators that were given without any designated list syntax. Take a finite expression formed from

1. the name z,
2. terminals W(b(z)) using the format of §2 under study,
3. stages with any such expressions as their designated receivers, recursively.

Allow arbitrary z dependence in operand positions. All terms in receiver positions have at most z free and are independent of the fresh generator binders. At an open stage the receiver z is a zero. Call a path **active** if it starts at the expression and reaches z by following only designated receivers. A terminal ends the path even if b contains z. A stage has an active path if any one of its designated receivers does.

Suppose F z equals such an expression openly and it has an active path. If it is z then every term is fixed. Otherwise let C(z) be the literal expression and put

    σ(t) = λa b.t,        V = λv r.C(v v r),        P(t) = V V σ(t).

The head steps expose C(P(t)) and P(t) is a root-active fixed point of F. A common reduct at distinct parameters is impossible. Minimize its size allowing on the left P(t) or any stage on the chosen active path filled with P(t). On the right allow P(u), any stage reached by receiver steps in C(P(u)), or any terminal reached that way. A terminal exposes a stage with itself everywhere. A pending P(t) retains a tag with two binders, incompatible both with a stage tail and with the one-binder tag of either W format. Two pending P calls recover the parameters. In every exposed comparison, §1 follows the chosen left occurrence to a strictly smaller comparison, with the right side still in the allowed set. Thus t ↦ P(t) is injective.

## 4. Opening a return at W

The stages in a **finished** reading of W(t) use the one original list with normalized indices. Each base is at its tail's index. In a tail at i a stage applied to a tail has level i+1 on the left and another tail at i on the right. At each receiver position put either the original call W(b) with b a reduct of t, or another such finished reading starting at the original level. Payloads may be arbitrary reducts of old payloads or of printed endpoints. Each receiver so inserted equals W(t). Keep the trees finite.

These readings, including the pending call itself, are cofinal among reducts of W(t). Start at the call. In a wave develop all old redexes inside out. Finish the started front and base blocks, finish every old pending call through exposure, remove the two initial identities and restore the spelling of p in the new field. Normalize indices. Continue each new print to a common reduct with its prescribed endpoint by confluence. New pending calls can wait for the next wave. These extra steps extend a full parallel development. Indeed D₀,Q are normal, so at an old pending call only D₀ D₀ and redexes inside its parameter require development. The old receivers inside generators and fields are zeros and cannot interact across those boundaries. They are developed before copying, as are the older fields and tails in the two blocks of §1. Finishing a block inserts the index in the indicated print program, with no change to a closed receiver. This returns to the stated grammar. As in [the parallel erasure argument](guarded-arguments.md#2-a-general-erasure-lemma), r waves extend every endpoint of a reduction of r parallel rounds, by triangle and diamond. Additional finite finishing steps may be included in each wave. In particular one may require an exposed root.

These facts also apply with z a free variable at designated positions, and with arbitrary payloads and tag contents in z. In that case keep z inert, allow the different old readings to persist independently, and expand only already present stages and pending calls. Every old active path has an active descendant because each complete block retains all its old receiver positions. No new z in a field operand or tag is needed for this assertion.

Suppose H X = X, where X = W(t). Join and continue to an exposed finished reading. Mark the input X in H X. The exterior steps replay with the mark replaced by z, since X cannot supply a binder. At the output, marks can cover entire inserted receivers, the whole reading, or positions in payloads or in pending tag contents. To see this, consider the other possibilities.

* A proper stage or base prefix reaching a binder, a generator or a normal piece is excluded. So are the proper call prefixes D₀ D₀ and D₀ D₀ Q which reach binders. A piece containing an unbound local name is excluded by closedness.
* Whole fields and tails have or reach permanent applications. X is root-active. This also excludes the whole protected application to an open printing program.
* A higher-level stage cannot agree with X. Reduce X to its initial stage without the leading identities, then advance a join to a finished root at the higher level. A stage reaching such a root must stop at arity five, retaining the original index as third operand. Distinct Church numerals cannot agree. At the original level the stage can only be a whole reading or an inserted receiver.

Consequently **H z** has the open presentation of §3. Unmarked pending calls can use t itself up to β, and marked tag contents give expressions b(z). With X substituted all receivers and parameters return to their prescribed classes.

### Passing from a power to F

Suppose Fⁿ X = X for n positive. Then F z is z or is root-active. A binder would persist in the last step of the power. A head z with operands would take a zero to a permanent application, also impossible on iteration from X. If F z is neither a variable spine nor reaches a binder, it takes zeros to zeros by inert substitution. In this case any permanent application reached openly persists on zero fillings. To see that these alternatives suffice, a term which can never reach a root redex is either a binder, a variable or an application whose operator cannot reach a binder.

If F z is z, every term is fixed. Otherwise, whenever an open presentation for H z = K(F z) from §4 has an active path, F itself admits the injection of §3. This applies in particular to H = Fⁿ. Mark F z, join to the open presentation and continue by the waves above. Every free z in the result is inside some surviving mark since K is closed and F z is a zero. Pick a surviving active z. A mark covering it cannot cover a generator, prefix reaching a binder or permanent application. Along this path the only remaining choices are z itself or a whole stage, possibly at a higher level. Both give an active presentation of F z by replay inside the mark. Here marks are open in z alone and exterior substitutions cannot change their contents. This proves the assertion for F, even when n > 1.

## 5. A uniform restriction without an active path

Say that H has the following property at W for some closed B and natural d, allowing d = 0.

    For all closed z, if H z = Y₀ ↝ Y₁ ↝ … ↝ Y_d, then Y_d = W(B z).    (2)

Every continuation must then stay at this class by functionality and the defining equation of W. In particular every self-receiver equal to H z must equal W(B z). The closed program B gives the parameter of that output in the specified family by (1).

If a presentation in §4 has no active path, follow one fixed sequence of designated positions to a terminal W(b(z)). Set B = λz.b(z) and let d count the stages on the path. Every designated receiver at those stages is a zero for **all** closed fillings. At each of the d comparisons with Jₖ(p) Yᵢ₊₁ the chosen receiver agrees with Yᵢ₊₁ by §1. This gives (2). Precomposition by any closed map preserves (2) with B precomposed too.

Thus if X = W(t) is periodic and F has finite fixed count, (2) holds for **every positive power returning X**. Given any other periodic self-receiver take a common multiple of the periods. This second point must belong to the same W family, hence cannot have the other format. In fact on any finite set of such periodic points a single closed B recovers all their parameters at once. Nothing here excludes two points of the same format with a common decoder.

## 6. One guarded periodic point suffices

Take the list for J and one for L with the [joint contraction property for all tails](contractive-tails.md#1-contracting-all-the-lists-together). L is a classifier of the same syntax. It can be injective, and no injectivity of J is needed. Let X = W(L t) be periodic for F. If F has no injection of the kind proved above, for any periodic Y use a common returning power H. We prove X = Y.

Write D(X,Y) for the theory on closed terms generated by β and all

    Jₖ(h X) = Jₖ(h Y),        Lₖ(h X) = Lₖ(h Y)

for closed h and all starting indices k. It respects application in both positions, hence all closed contexts by abstraction. Joint contraction says that X = Y in this theory implies X =β Y.

Take the open expression for H from §4. It has no active path. In finishing the join at X, also finish each copy of the L t inside pending calls to a literal abstraction over a finished L forest. At this abstraction an input mark is a closed zero. It cannot include the binder. Inside the forest every receiver is the local name, and the fields, tails and stages outside payloads refer to it. Generators and normalized pieces offer no other closed zero positions. Thus only payloads can change here. They remain independent of the bound name. By [one expansion](contractive-tails.md#what-one-expansion-does) these changed abstractions at Y agree with the originals at X in D(X,Y). Indeed each old operand M can be placed in Lₖ₊₁(M) a by expanding its stage once, first doing the descendants. Abstract the changed closed classifier calls, leaving a under its binder.

Each terminal W with such a parameter is consequently restored to X in D(X,Y). Work from the innermost inserted readings back to the root. Each designated receiver in a reading now agrees with X in the theory, including the copies in the generators. Replace them **before** comparing the other operands. A single expansion at each original stage now puts each changing operand M into Jₖ₊₁(M) X with receiver X throughout. Again M has only the input as a possible free name. These replacements give agreement of that whole reading at Y with its original at X, as required for the next enclosing reading. We conclude H Y = H X in D(X,Y). Both are returns, so contraction gives the result.

Since F X is periodic, uniqueness among periodic points gives fixedness. The guarded family therefore has the stated one-or-infinite property. It contains an injection by (1) for any injective L.

## 7. Reaching a prescribed class from a different zero

Suppose H Z = W(t) with Z a closed zero **different** from W(t). Then (2) holds without any periodicity or finiteness assumption.

Mark Z and finish the join to W(t) as before. Here Z might cover a field, a tail or even a higher-level stage. Follow only the first operand f_B at the root of each reading. It is protected in the following sense.

* A mark cannot cover a whole reading since its class would be W(t). Neither can it cover a prefix reaching a binder, a generator, a normalized piece or the application B E(i) with i locally free. Inside the generators it can affect the designated receiver. That receiver is again a reading of W(t), possibly a pending call.
* After restoring the marks by z, pending calls on this path have form W(b(z)). The normal programs and the outer tag format persist. The restored stages on the path still have the generator syntax with arbitrary field and tail operands. All these stages are root-active under every filling, since those operands do not govern the five head steps.

If such a restored stage equals Jₖ(p) Y with Y a closed zero, advance a join to a finished standard stage on the latter side. Here Y is treated as an arbitrary zero, developing its copies without requiring them to have any special form. At arity five the first operand on the changed side always comes from exactly f_B, copied at each complete block. Its counterpart comes from f_Y. Stripping the protected application gives B = Y since both are zeros. No comparison of the changed field or tail is necessary. Iteration down this finite path to a pending call proves (2).

As a consequence let F take a zero value and have finite fixed count. Then **all** its values are zeros by [C002](../research/claims/C002.md) and weak head reduction. In fact F z can neither expose a binder nor have head z. For every closed H,

    H(F² a) = W(t)   implies   z ↦ H(F z) satisfies (2) at W.           (3)

If F² a differs from W(t), apply this section to H and precompose. If F a differs, apply it directly to H after F. Otherwise F fixes W(t). In this case the open presentation of H after F at that return has no active path by the power argument of §4, so §5 applies. Thus hits in different formats at H(F² a) and H(F b) are incompatible with finite count.

These restrictions concern images of F itself or composites with it. A hit at one arbitrary fixed point after an arbitrary encoding by itself does not imply uniqueness. The unrestricted count still requires an argument for operators for which no such presentations are available.

## 8. Removing one full iterate

There is a stronger conclusion. Suppose F has finite fixed count and takes a zero value. For **every** closed H and a,

    H(F a) = W(t)   implies   z ↦ H(F z) satisfies (2) at W.            (4)

The program B in (2) can even be taken with B z eligible in the sense below. Thus H after **one** F cannot meet two different formats on any inputs. The proof has to allow an arbitrary a to consume arguments in an alleged presentation of W. It does not assert a λ-definable projection on all terms.

Use [directed cost and eligibility](one-zero-anchor.md#3-which-operations-preserve-the-comparison-bound). If F acts as a constant on closed classes the result is immediate with B constant. Otherwise write d(U,V) for the least number of parallel rounds on the U side of a join, allowing infinity. A template C(z) is eligible if for some fixed c and all β-equal closed F-fixed X,Y,

    d(C(X),C(Y)) ≤ d(F X,F Y) + c.

Allow other free names. Only X and Y need be closed. F z is eligible. By the cited proof, eligibility is invariant under open β, passes through ordinary syntax construction, opening binders and splitting applications with zero operator, and **no eligible term can reach head z**. In particular if C(a) has a normal form, C(z) equals that normal form openly. Indeed read the finite normal form by head computation, opening binders and variable-headed applications. The same computations hold openly since they cannot demand z. Also if C(a) is a zero then C(z) stays a zero on every filling, by the same weak head argument.

### Projecting to the copied front

A front is any

    A = λf g i y w.f f M N L T,

allowing the four expressions to depend arbitrarily on the binders. For two fronts A,B and four arbitrary arguments, use the stage A B P₁ P₂ P₃ P₄. Any directed comparison of two such stages gives a comparison of their B operands with **no increase in price**. This works even if their fronts disagree.

In fact the projection holds if the terms merely **reach** such stages by weak head steps. To see this, push one parallel round through a finite deterministic weak head prefix. Each head redex either contracts in that round or can be taken as the next head step afterwards. In either case there is one parallel round from its original contractum to the resulting term by parallel substitution. No redex strictly above the head redex can contract in the same round. Induction on the prefix therefore gives a weak head prefix after the round to a parallel reduct of the original stage.

A parallel reduct of that stage either remains a stage with first operand B′, a parallel reduct of B, or contracts A B. In the latter case four further head steps give B′ B′ with four arguments. Thus after k rounds we can still reach a stage with first operand reached from B in at most k rounds. At a common endpoint both witnesses are on its **same deterministic head computation**. From either witness every subsequent arity-five stop has literally the same first operand. Hence the two readings agree, giving the price claim. This argument needs no estimate on the lengths of the head prefixes and no advance of an uncharged target.

In particular at an eligible stage the copied front B is eligible. At equality with Jₖ(p) Y, Y a zero, it agrees with f_Y. If its third expression L in the displayed front is C U with C a zero, then C equals Y after opening the front binders. This uses the protected application, with no condition on U.

### Which parts of the syntax are forced?

Join H(F a) to an exposed finished reading of W(t). By [exact projection through substitution](driven-returns.md#1-exact-projection-through-a-substitution) there is a reduct of H(F z) with this syntax except that some disjoint subterms are replaced by **masks** z A₁ … Aₘ, m ≥ 0. At a each mask reduces to the part it replaced. This includes subterms under binders, so arguments of a mask can use local names.

Start at the root and follow the copied front as in §7. At each eligible stage no mask can occupy a head position reached in the deterministic calculation. Use head steps alone, leaving arguments alone. The leading spine, the five binders and the head f of the first front are forced. The forwarded copy of f must be literal too, as it supplies the next first operand, used as head one block later. The same tests then apply to the copied front, so both fronts have the required shape. This only forces the two f positions and the spine up to them, leaving all four other arguments unrestricted. Project to the copied front. Open its five binders and take L. A mask at that whole field would reach z. It has form C U where C specializes to a receiver W(t) up to β at a, so C cannot supply a binder openly. Therefore C is eligible by splitting, stays a zero on every filling, and gives the next reading. Keep the local names fresh. For **every** filling with a receiver edge, C agrees with its destination by the preceding projection. This takes us through a finite number of stages to an eligible call template.

Write Δ for D₀ in §2. We have reached the masked version of Δ Δ Q [b] for some b =β t. We claim it necessarily has shape

    Δ Δ Q_z R_z,       Q_z = λe v q r.e A B M N L T,                   (5)

with A,B fronts. In the copied front B, its L position has form

    (v v q r′) U,

where r′ may be a mask involving even the local front binders.

To check (5), start with possibly changed Δ₁,Δ₂. The head calculation forces the binders and q head of Δ₁ and the four binders and e head of Q_z. The I supplied to e must be literal, since changing either its binder or its body to a mask reaches z when used. After I, use the same front argument as before, so both A and B are fronts. Strip the field of the copied B. At a the operator there specializes to W(t), so as before that operator is eligible.

Now follow this operator as the next call. The leading v and all its spine must be literal in B, and the argument v supplied by Δ₁ must be literal, since a mask at either site would be demanded now. This executes Δ₂, forcing its two binders and its q head. Its q input in turn forces both the q in v v q r′ and the last q supplied by Δ₁. Again I must be literal. Project from this stage once more. The forwarded second v in v v q r′ is now demanded through the v supplied by Δ₂, forcing both. The same demand for q forces the final q of Δ₂. This proves (5). No claim yet about R_z or the other uses of e is needed.

### Recovering the hidden program at exact cost

Take any two codes P,P′ of shape (5) retaining the indicated v v q r′. Allow arbitrary other expressions and arbitrary r′ under the binders. The codes can be independent. Put C(P,R) = Δ Δ P R. Then

    d(P,P′) ≤ d(C(P,R), C(P′,S)).                                      (6)

If r′ is literally the parameter r in both codes, the same upper bound holds for d(R,S). In that case the right side is exactly the maximum of the two costs by simultaneous application.

Prove both assertions by strong induction on the number k of charged rounds to a common endpoint. The code shape persists under reduction, because the fixed parts under the binders have only variable heads. If the charged side never contracts Δ Δ, the other side must retain its initial head too. Indeed the endpoint has arity three with head Δ having just two binders. After the first step the only arity-three possibilities have at least three leading binders, at the partially applied code or during a stage. This follows by [weak head factorization](../research/claims/C019.md) including the restricted suffix. Thus direct projection to the last two operands suffices.

Otherwise let m include the first charged contraction of Δ Δ, counting from the beginning. At that point we have

    (λq.q I Δ q) P₁ R₁,

where P and R have changed by at most m rounds. Compare this with the original uncharged call at remaining price k−m. Both terms reach stages by head steps, with e = I. Apply the strengthened front projection. Open the two copied fronts, split at L and strip the application with operator v v q r′ after substitution. Both operators are zeros, since these are again calls reaching stages. We obtain at that remaining price a comparison of

    C(P₁,R₂)   and   C(P′,S₂)

with possibly changed packets and additional fresh names. Induct and add back m for the reduction from P to P₁, proving (6). When the indicated variables are literal, R₂ = R₁ and S₂ = S, which proves the second assertion too. This argument never deducts a delay from a comparison on a different branch.

### Finishing the test

In (5), (6) makes Q_z eligible. At a the masks restore the literal **normal** Q. Hence Q_z = Q openly. Change to that presentation and apply the packet part of (6). Now R_z too is eligible. At a it has the chosen tag format, so opening the binder, reading the head letter and splitting its spine gives openly the same format with some eligible content b(z), including the unchanged I in the second format. This uses no normality of b(a). Thus the terminal is W(b(z)) openly.

The path to this terminal provides the same d as in (2), counting only stages before the terminal. The extra local names used to open the copied fronts can be specialized to I throughout. Each comparison along the path recovered the next receiver at fresh names, so it still does after these substitutions. Abstracting z in the resulting b gives the required closed program. This proves (4).

**Limits.** The argument gives a way of recovering additional eligible templates, even inside the generally invisible recursive computation. It need not give an inverse in the λ-calculus on arbitrary inputs. In particular b(z) can itself equal F z, by choosing H to install W. The result does not distinguish two members of a single family with parameters agreeing on all these tests. Can an observer expose a distinction between two fixed classes when there is no supplied presentation of either one?
