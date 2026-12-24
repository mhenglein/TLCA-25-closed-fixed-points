# Late collisions and linear open powers

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827352283) · [Collision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830632288) · [Separate arms](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830697005) · [Recoloring](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830724565) · [Different operators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830847633) · [Register](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827261364) · [Unbounded delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7827327728) · [Common fixed point](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830472419) · [Review](../reviews/late-arguments.md)

If the first twelve open powers are normalizable, each using the free input exactly once, what would a join of two differently labelled fixed-point computations have to do? Unless the operator eventually acts as the identity on a power image **openly**, each path to the join must reach at least generation thirteen. The labels can themselves contain active copies of the opposite computation. The proof identifies the source of the one surviving input in a normal form. It also works between different operators.

There is **no total computable bound** on how long this obstruction can last before the labels genuinely collapse. This holds even among β-normal operators using their input once and admitting a closed injection of all closed β-classes into their fixed sets. A different construction preserves the exact same supplied fixed value at every index while making the delay to an open form unbounded on the unique-count cases.

Use pure β throughout. All terms are finite and substitutions avoid capture. Write x,y for distinct fresh free variables. An open power is Fⁿ x, with F⁰ x=x. Equality is conversion and →* denotes a forward reduction. A closed injection here is one closed λ-term respecting and reflecting β on closed terms. These arguments do not decide [TLCA 25](../research/problem.md).

## 1. What a single path to a join implies

Take any closed normal Q with Q I →* F, where I=λx.x. For example in the body of F replace every application M N recursively by i M′ N′ at a fresh i, and abstract over i. For a label t write

    P = λs v h.h Q I (h s s v h),       R_F(t) = I P P t I.

Keep the chosen code as part of the definition. There are four pending phases as in [A live universal argument §3](primitive-arguments.md#3-the-driver-and-its-marked-paths). On release one obtains I Q I (R_F(t)), hence F(R_F(t)). Thus this term is F-fixed even at free labels. Carry every marked call through a path, advancing its pending phase, reducing its label, or copying or erasing the whole. On release mark the renewed call at the next generation. The first generation is zero. The maximum includes calls later erased.

Consider arbitrary closed F,G,H,K. Suppose the following two closed expressions have a join, with possibly distinct normal codes for the drivers.

    H(R_F(t)) →* V ←* K(R_G(u)).

Assume the two codes differ literally or the two closed labels are inequivalent. Let p and p′ bound the maximum generations on the respective paths. They can be enlarged independently. A single initial call in H or K suffices even if the observer subsequently copies its input.

**One normal answer.** Suppose H(Fᵖ x) has normal form L(x). Then for some d≥p′ the expression K(Gᵈ y) openly equals a copy of L in which each free occurrence of x is filled by an F-fixed raw driver R_F(b(y)). Different occurrences can have different labels. There is a finite grouping of the occurrences by their original left sites. Within a group all fillings are the same.

Consequences include the following.

* If K(Gᵖ′ y) also normalizes, positive or zero powers on the two sides give the same constant openly. In particular H(Fⁱ x) and K(Gʲ y) cannot both depend on their respective free inputs at all powers.
* With H=K=I, if L contains the input just once, then F(Gᵈ y)=Gᵈ y openly. Every periodic point of G is fixed by F. The same conclusion holds for several occurrences with just one surviving source. If there are no occurrences, G has a constant power and its value is fixed by F as well, since L is the constant value of Fᵖ.
* With F=G, H=K=I, if the powers never satisfy Fⁿ⁺¹ x=Fⁿ x then neither arm can stop at a depth with a linear normal form. In particular this applies to any operator having a nontrivial cycle. If instead **all** powers normalize and need x, the **two-sided** test gives an injection t ↦ R_F(t) on arbitrary closed tags. Both answers then normalize at their respective path bounds. The first bullet would make a power constant, regardless of the number of occurrences of x. This last implication does not use the one-source test.
* If R_F is constant on closed tags at A, then K(Gᵈ b)=H(A) at **every closed** b. This applies to F of finite fixed count by the [finite range theorem](../formal/FrontierResearch/Flexible.lean). It can also happen at infinite count. For F=G with two fixed classes and H=K the identity, each arm then has to pass **every** initial normalizable power, without a linearity premise.

### Two cuts on the actual paths

At V the pendings within each list are disjoint. Opposite pendings cannot be at the same position. A phase identifies its code and its actual label, now a reduct of the original. Proper nesting can occur only inside a label. Indeed the four phases are

    I P P t I,
    P P t I,
    (λv h.h Q I (h P P v h)) t I,
    (λh.h Q I (h P P t h)) I.

Their head abstractions have respectively one, three, two and one binders, the last one different from I. For each such head the spine length is prescribed. The displayed code and P have no internal redex. The h-headed application under the last binder cannot be another phase. Thus these tests work also with two different normal codes. Changing a label can create arbitrarily many *unmarked* calls. Only the two designated groups are used.

Keep the outermost pendings of the union. Replace them by independent holes in M. At a left site of generation g write P_L(x) for the list with entry F^(p−g) x. Use G and p′ similarly on the right. Cutting every pending from **one** path at the endpoint gives that path's open power in its observer, up to β. To see this, read a pending of generation i as F^(p−i) x or its right analogue. Internal steps preserve the reading. Release uses I Q I z = F z, and ordinary exterior steps act by substitution. A step erasing a call is allowed.

At a kept site from the opposite arm, any cuts from this arm can only change the label. Even if this happens under the last h binder, each inserted expression has no free local names. A phase with the changed label is still a reduct of the corresponding raw driver at that new label. Denote those lists by W_R(x) and W_L(y). Each entry of W_L is F-fixed openly, and each entry of W_R is G-fixed. We have

    M(P_L(x),W_R(x)) = H(Fᵖ x),      M(W_L(y),P_R(y)) = K(Gᵖ′ y).         (1)

The dependence of W_R on x and W_L on y is real. No joint disjointness of the original two lists, or backwards matching of their reductions, is used.

### Erasing one direction and keeping the sources

From the first left side in (1) reduce to L(x) by confluence. Start fresh tracking of the displayed W_R calls. No pending can remain, since every phase contains a redex. Fix a bound k on these new generations. Cutting at the end, using private yⱼ, gives

    M(P_L(x),(Gᵏ yⱼ)ⱼ) = L(x).                                         (2)

This is an equality of open terms, hence the left side reduces to L(x) itself. Use just this **forward** path and distinguish the x's by left site, writing xᵢ in that site's F^(p−g) x. Any reduction after a renaming of free variables lifts to one before that renaming. Redexes use only application and abstraction nodes. Thus we obtain exactly L with its x's recolored according to their sources. There are no remaining yⱼ.

At site i put xᵢ=W_{L,i}(Gᵏ y), and put the respective entries of P_R(y) at yⱼ. The left list becomes W_L(Gᵏ y) by fixedness, the right list P_R(Gᵏ y) by composition. The second equation of (1) now gives K(G^(p′+k) y). The recolored right side gives precisely the promised presentation with d=p′+k. In the single-source case with H=K=I this is L(X)=Fᵖ X=X at an F-fixed X. The [Lean test](../experiments/captured-arguments/late_lean.py) verifies that one source can be chosen before all fillings in the linear case, given the path in (2), and checks stabilization in the equal-operator case.

If both answers normalize, apply (2) on both sides with a common k. Increasing k is just substitution. Consider

    M(P_L(Fᵏ x),P_R(Gᵏ y)).

By the left calculation it equals H(F^(p+k) x). By the right it equals K(G^(p′+k) y). Independence of the free names gives a single constant, by closing each one in turn. The argument also works if, instead of a normal form on each side, each has a representative with no opposite pending syntax anywhere in its entire reduction cone. Take joins with those representatives. This suffices for loss of all new marks and equality (2) with the original H(Fᵖ x) on the right. The particular normal-form recoloring statement uses normality.

For the last consequence only the left loss (2) is needed. At closed b the whole W_L(Gᵏ b) list then has class A at every entry. Put x=A and yⱼ=P_{R,j}(b) in (2) and use (1). If the left sites initially contained no opposite marks, W_L is already the original class on the **free** variable and the conclusion is open without any range hypothesis. No ω-rule is used in the general case.

## 2. An arbitrarily long normal prefix at any attainable count

For any closed G let Q be a closed normal program with Q I →* G as above. Start with a requested integer m≥1 and use

    N x = λa₁…aₘ.a₁ I (x a₂ … aₘ Q),
    B x = x Q … Q,                        with m arguments,
    A t = λa₁…aₘ.a₁ I (a₂ I (… (aₘ I t)…)).

N denotes the literal abstraction over x. It is normal and uses its input exactly once. Direct β-reduction gives

    B N = G B,         N A = A G,         Nᵐ = A B,         B A = Gᵐ.        (3)

Juxtaposition between maps in (3) denotes composition. In the n-th open power, 1≤n≤m, there are n successive aᵢ I layers, with last argument x aₙ₊₁ … aₘ Q … Q having n copies of Q. These are actual normal forms linear in x. No Q has fired yet.

Equations (3) preserve the exact fixed count, with A,B inverse on fixed classes. All periods and complete histories correspond, using the shift by m as in [Applied zeros §1](zero-heads.md#1-the-test). Thus a proof checking any prescribed initial number of these normal powers alone cannot limit the spectrum. The operator can be chosen with just one formal after x as follows.

## 3. One register with a time determined by a program

Take a computation e starting at time zero. Count halting times m≥1, adding a first tick if necessary. We give an effective construction, without knowing whether or when e halts. Write

    0=λs z.z,       S q=λs z.s q,       yes=λp b.p I,       no=λp b.b.

Use S q as inserted syntax. At a Scott constructor q the expression g(q)=q (λu.I) I reduces to I. We need literal templates Tⱼ(q) normal at a free q with head q, including the following forward reductions up to the first success.

    Tⱼ(0) →* no,
    Tⱼ(S q) →* Tⱼ₊₁(q)     if e has not halted by j+1,
    Tⱼ(S q) →* yes         at j+1=m.                                     (4)

For clarity take a closed program testing whether e halts by a given positive time and returning one of the two ordinary Boolean selectors. Use Church numerals internally for the elapsed time. In the expression

    (test (succ n)) yes (l l r (succ n))

replace each application M N recursively by g(q) M′ N′, using the **unguarded** g(q) in this instruction. Call the resulting expression E. Set

    L=λl q n.q (λr.E) no.

Define Tⱼ(q) by supplying L, q and the j-th Church numeral to L and performing just those three contractions. These templates are normal at a variable q. Every former application in E uses a guard with free head q. L and the inserted numeral are themselves normal. At a successor restore the applications throughout E including under binders, compute the test and, on failure, normalize the next numeral and perform the three contractions on the selected recursive call. This gives (4) with the **literal** next template. The bound on a finite computation means the test always terminates. No recursion on the halting predicate is involved.

Write the following normal expressions with Q as in §2.

    D a = λq.T₀(q) Q (a (S q)),            N x = λa.a 0 (x (D a)).        (5)

Again the right sides are expanded, including D a, before abstracting the variable. If e halts at m, write

    C(b) = λq.T₀(q) Q (T₁(q) Q (… Tₘ₋₁(q) Q b …)),
    C = C(Q I).

For 1≤n≤m the normal form of Dⁿ a at free a has the first n tests in C, ending instead at a(Sⁿ q). Indeed D(Dⁿ a) at q puts a fresh T₀(q) Q outside, then runs the previous expression at S q. All earlier tests shift by (4). At the first overflow the last test succeeds. More explicitly,

    D^(m+1) a →* C,           D(C(b)) →* C,           C(b) 0 →* b.          (6)

For the middle formula **any** b independent of the local q works. The new last test uses yes Q old →* Q I, so b disappears entirely. The occurrence Q I is fresh. In particular advancing the old suffix does not change this new literal spelling. If e never halts the finite normal-form calculation holds at every n and no last test fires.

At the zero argument, (4) gives Dⁱ a 0 →* a ī for i≤m, now with Scott numerals. For 1≤n≤m+1 this yields

    Nⁿ x →* λa.a 0 (a 1̄ (… (a (n−1)̄ (x (Dⁿ a)))…)).

Up to m these terms normalize with exactly one x. On nonhalting this works through all powers. At halting put

    A t = λa.a 0 (a 1̄ (… (a m̄ t)…)),                  B x = x C.

Using (6), the composition equations (3) hold with exponent m+1. For N A the m+1 arguments are shifted by D, with the final one giving G because D a m̄ = G. For B N use C 0 →* Q I →* G and D C →* C. For B A all C ī for 0≤i≤m give G. Each Tⱼ in C starts with the **same** ī. It returns no if j+i<m, otherwise yes, by (4). So one gets Q I either from the first success or from the final suffix at zero. The single test T₀ in D a similarly returns yes at m̄.


## 4. The first live zero

Let δ=λu.u u and Ω=δ δ. Use G=λz.Ω z. This has a closed injection into its fixed classes. For instance apply the [two-input test](last-arguments.md). Its two inputs Ω and Δ have opposite membership in the inductive set defined there, preserved by the outer Ω application. Therefore the N of (5) has a closed injection on halting, by A. It has a closed injection on divergence by §1.

On halting the **first** n at which Nⁿ x has a reduct with a live Ω is m+1. At that depth use the nested a spine with x C, advancing just Q I in C to λz.Ω z. The answer now has only self-steps. Replacing the displayed Ω by a fresh letter gives a normal form needing that letter. At earlier depths no live closed zero can occur even up to reduction. A zero is a term having no abstraction reduct. A live closed zero persists up to reduction along every path, including at least one live residual after copying, by [zero projection](primitive-arguments.md#2-zero-projection-and-two-streams). A closed normal form cannot be a zero. Confluence with the normal endpoint excludes the position in question.

A total computable upper bound for this first n whenever it exists, even on the above promise of normal operators using x once and admitting an injection, would decide halting. Apply it to the effectively constructed text and run e through the indicated time. The same applies to a bound by text size. This reasoning leaves room for a partial search terminating only in the positive cases.

There is a conditional strengthening. If some finite count above one occurs, fix a G with that count. For every halting e, N has **that exact count**. By [the live universal argument](primitive-arguments.md#1-statement) with free input and identity observer, some open power must then have a live Ω up to reduction. It is again later than m. Thus there could be no total computable function on operator texts bounding this depth even just when that count and the normal single-use conditions hold. The availability of G in this last paragraph is hypothetical.

## 5. When the actual raw labels collapse

Now take the particular G of [Normal programs §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/normal-programs.md#1-which-systems-are-printed). We use its ordinary proof, specifically its acceptance of certified rows and [an injection by a different construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/normal-programs.md#3-calls-outside-the-entire-enumeration). Write G=λz.L(z) with the literal initial forest there. In (5) take Q to be its application-guarded code. In §1 take the code for N to be λi.N with i unused. Write R(v)=R_N(v).

At halting use the single open row X(v)=R(v) C. Its only free variable is v, once, off the operator side. The only redexes are I P and Q I, with closed normal abstractions. The row is G-fixed openly by B N=G B. Write ∇ for full development of the pre-existing redexes. The P P redex it creates first fires on the next path. Then

    ∇ X(v) = (P P v I) C′,                 C′ = C(∇(Q I)),
    (P P v I) C′ →* C′ 0 (R(v) (D C′)) →* G (X(v)) → L(X(v)).

For the first path finish release and decode λi.N. For the second use C′ 0 →* ∇(Q I) →* G and (6) to recover the **original** spelling of C. Indeed after the contraction of Q I, contracting all prefix identities inside out gives G literally. Nothing is required of the reducts of v. Thus use the same row and the unchanged hole in that certification, with comparison to L(z) of length zero. Every closed instance of X belongs to the one default class there. Apply A to that equality. By (3), A(X(v))=A(B(R(v)))=N^(m+1)(R(v))=R(v) by fixedness. Thus every closed R(v) has the same class. We do not cancel C. This check also works for the register of §2 with B's m copies of Q and no Q I redex at the start.

Consequently for any fixed inequivalent closed t,u, the question R_N(t)=R_N(u) is computably enumerable complete under many-one reductions, even with this promise on N. The problem is enumerable by reduction search. All the N are normal with one x and admit an injection. Divergence gives raw injectivity by §1. Halting gives raw constancy. Moreover **each** path to every join in the positive instances goes beyond generation m by §1. A total computable bound on the least depth of either arm in these positive instances would decide halting. The same obstruction applies to bounds on ordinary single-step lengths, since each renewal on a line of descent takes a contraction.

This separates three questions. The operator may have infinitely many fixed classes. One chosen family may have a single class. A finite join exhibiting that failure need not have any total computably bounded depth. None of these constructions produces a finite count above one.

## 6. Even with a known fixed value in common

Here we separate a one-input layout test from the delay to its open consequence. Take J from [Retaining patterns §6](retained-arguments.md#6-all-closed-answers-and-all-erasure-tests-agree). It identifies all closed inputs. Its literal forest retains a reduct of the input in **every** reduct under its own unconsumed outer binder. For each e take h to be D of (5) with Q I →* I. Use

    Bₑ X = λs.Ω (J(X(h s))),       U = λs.Ω (J I).

Then U is fixed for every e since U(h s) is the closed constant Ω (J I) up to β. For n>0 the open body of Bₑⁿ x at s is n layers of Ω (J(·)) around x(hⁿ s). For n≤m, or any n on divergence, hⁿ s has a normal form needing s. Each surrounding layer keeps this need by the original-field property of J and inertness of Ω. Here we apply that property to an open payload, with s treated as free while working under its binder. Hence Bₑⁿ x cannot equal λs.E(x) with s absent from E. On halting the first such n is exactly m+1 by (6). Every closed value there is U because the internal argument of J is then closed up to β. In particular the fixed count is one. On divergence the [empty-field case of the pattern theorem](retained-arguments.md#3-one-specific-solution-and-a-cut) gives a closed injection. Indeed for the invariant family T(c)=λs.c we have Bₑ(T(c))=T(Ω (J c)) openly, and no power has this form openly.

For normal operators let Qₑ be the normal code with Qₑ I →* Bₑ and put

    A′ t = λa.a I t,       Cₑ x = x Qₑ,          Nₑ x = λa.a I (x Qₑ).

Now Nₑ=A′ Cₑ and Bₑ=Cₑ A′ by composition. The fixed-count and injection claims transfer. The **same literal** A′ U is fixed for all e and has the layout λa.a I (λs.c) with a single closed zero c. For the open-power test allow c to depend on x but not a or s. Its first success is at m+2 on halting. The closed zero just mentioned is the coefficient of the supplied fixed value alone. Power one cannot have the layout because x Qₑ is neutral. For n>1 use A′(Bₑ^(n−1)(x Qₑ)). The preceding argument still works with the extra closed argument before h^(n−1) s, by neutral-head cancellation. The free a head also cancels. Thus no total computable bound on the open delay follows even on the unique-count promise with the fixed value supplied, a normal operator, and just one use of the input. This concerns finding a power satisfying the fixed layout, not the separate threshold sufficient for a [one-hit inference](zero-heads.md).

A remaining question is whether, under finite count, late collisions with several visibly different sources can always be replaced by a collision having just one surviving source at a suitable observation. The delay examples exclude any general strategy based solely on a computably prescribed initial segment.
