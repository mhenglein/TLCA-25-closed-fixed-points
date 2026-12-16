# Long shortest paths in small comparisons

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7774750918) · [Register](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7774874641) · [Depth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775045835) · [Machines](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7775311051) · [Review](../reviews/history-cycles.md)

Does using a shortest path together with the syntax of the returning comparison suffice to bound the distance to a stored gate? The [earlier controls](first-disagreement.md#3-limits-of-the-obstruction) tested these separately. Here both hold at once.

* In one-field lists there are genuine cycles of the [history test](labelled-cut.md#5-a-finite-alternative-for-the-upper-price) opening u times for each level consumed, u ≥ 2. An initially shortest display makes arbitrarily many consecutive trips around the cycle. It ends at a gate already in the initial syntax. Both comparison paths have bounded length and the common input has bounded right depth.
* No **total computable function** of the raw terms and those comparisons bounds the affirmative depths, even when required to work only in the affirmative cases with all printed ends in the same fixed class. The comparisons prove fixedness. They do not include proofs identifying the auxiliary ends with that class.
* The actual count in the examples is countably infinite. There is a closed injection from all closed β-classes including divergent inputs. The printed ends in the first construction identify P and S.

These are ordinary arguments in pure β. The examples use different lists from the [§94 operator](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point). They refute a local estimate during a separation argument. They leave [the counting problem](../research/problem.md) open.

## 1. Literal syntax

Let u ≥ 2, k ≥ 1 and n = uk. Use K,E for the two Church projections, I for identity, and ⟨x,y⟩ = λs.s x y. Each displayed definition is a template with fresh binders. In the scope of a field variable a put

    G = g g f I a,                  H(x,v) = f f g I a (a x) v,
    B[x] = λa.H(x,G),              C(x,y) = λa.H(x,H(y,G) G).

Use the following gates and register.

    Q = λe.e I e,                  D = λi t a.i f f g I a (a (i Q t)) (i g g f I a),
    P = Q D,                      A = λs t.B[s s t],                S = A A I,
    Z₀ = λz x.⟨x,z z B[x]⟩,       Z(x) = Z₀ Z₀ x,                  z = Z(P),
    J(r) = ⟨P,r⟩,                 N = λc b.b c … c                 (n operands),
    h = λh r c.c (h h (r E)) (r K),
    read(r) = N K (h h r) E.

To specify f and g use the templates D, Z₀ and A **with r,e in place of f,g** in their respective bodies. In this notation

    V = i N K (i h h (i Z₀ Z₀ (i Q D))) E,
    f = λr e i a w v.r r e i a (a V) ((r r e i a w (e e r i a)) v),
    g = λe r i a.(r r e i a (a (i A A I)) (e e r i a)) (e e r i a).

This is finite. Before installation the calls inside the templates have variable heads. The guards i keep both generators normal. After installation Q and D too are closed normal. The operator is F = λx.B[x]. Direct β gives

    P →* B[P],         S →* B[S],           Z(x) →* ⟨x,Z(B[x])⟩,
    B[x] →* C(read(z),x),                   B[x] →* C(x,S).

In the first opening Q D → D I D, supply I and D and clear three identities under the field binder. For the two list steps perform the six stage steps or the four tail steps and clear the guards at the new print. Write V₀,V₁ for the two raw printed payloads, with guards still present.

The reader skips n entries and takes the next one. Each K in its left spine chooses the tail call, and the final E chooses the first projection. Thus read(z) →* Bⁿ[P]. In particular V₀ = P, V₁ = S. The two list steps join B[S] and B[read(z)] at C(read(z),S). Consequently **P = S**.

## 2. A short proof of fixedness

Let b(v) = λx y l.x y l v for any closed v. Set

    t = λt r b.C(read(r), t t (Jᵘ(r)) b),       T(r,v) = t t r b(v).

The program can be closed over v by abstraction. Write Wⱼ for j cells with entries P,B[P],…,Bʲ⁻¹[P] followed by Z(Bʲ[P]). Thus W₀ = z. For all j,d ≥ 0,

    Wⱼ →* Wⱼ₊ᵈ,                 Jᵈ(Wⱼ) →* Wⱼ₊ᵈ.

For the first path expose d cells. For the second advance each new P at position i by i openings, counting from zero. Advance every old entry and the argument of the old last Z by d openings. In particular Jᵘ(z) = z. Put p = T(z,v). Then

    p →* C(read(z), T(Jᵘ(z),v)) →* C(read(z), T(Wᵤ,v)) ←* B[p],
    p →* T(Wᵤ,v).

The right arm first exposes the print and then advances the register. Nothing evaluates N. Thus p is fixed. A constant number m of levels works in the same way. At level i the old front on the first side reads Jⁱᵘ(z), and the front on the other side reads z. Join the arguments at Wᵢᵤ. Use Wₘᵤ in the final input. This also works starting at T(Wⱼ,v) for fixed j, using Wⱼ₊ᵢᵤ in the fronts and Wⱼ₊ₘᵤ in the final input. For fixed u,m,j all these path lengths are bounded independently of n.

## 3. Exact shortest depth

Use the [one-field display](first-disagreement.md#2-premature-openings-on-a-shortest-route). A finished stage is H with a terminal G or a nonempty tail consisting of another finished stage applied to a tail, recursively. At each level reduce to an abstraction over a finished stage and follow any one wrapper a U to its payload U. Finish by reducing to literal Q D. Count levels, allowing arbitrary β reductions between them.

**Payloads.** From B[x] or C(x,y) every chosen payload is a reduct of x, y when present, V₀ or V₁. Use weak head factorization to the specified endpoint. At a stage the spine lengths before each step are 6,5,…,1, repeating. A finished stage requires a block boundary. The inner suffix reduces the wrapper and tail separately. Each block moves the old wrapper intact into the first child. A nonempty tail cannot become G since its left term never reaches an abstraction. Starting at G all four head steps are necessary to reach a nonempty tail, since before them its immediate operator can still reach an abstraction. The steps introduce the other print. Induct on the size of the finished target at the smaller children.

**Reader.** At r = Jʲ(Wᵢ) the head computation of read(r) selects Bⁿ⁻ʲ[P] for j ≤ n, otherwise P. The raw V₀ uses i = j = 0 with I Q D in place of P. Check the stops by factorization.

1. Until h takes the sentinel, the final argument is E, which cannot become D. Then come E U (r′ K) and I (r′ K). The first has two operands and I cannot become Q.
2. The pending projection K cannot become D. In K x y and its next step the discarded y is a stream with a single outer binder and rigid head at that binder. This cannot become D. Intermediate tail projections run with the final K still pending.
3. Once selected, a positive B power is an abstraction. The guards in the raw reader do not alter the pending arguments. At the selected gate I Q D → Q D. The raw back print ends in I until exposing its abstraction.

This excludes a premature hit on Q D. Write d for minimum depth. Minimize over V₀,V₁,S together. V₁ and S require one level to S or a print. Before reaching P in the n selected layers of V₀ any departure to another print would give it a smaller depth. Thus d(V₀) = n, d(S) = d(V₁) = n+1, the latter attained via the front print. The reader at Jʲ(Wᵢ) has depth max(n−j,0), since no extra print can improve it.

**Register calls.** Until the last of three head steps at T the final operand b(v) cannot become D. Inside three binders their heads have three and seven operands respectively. After those steps we have C. Continuing j times from T(Wᵢ,v) and then taking its front gives total cost

    j+1 + max(n−ju,0).

This holds as a lower bound on that choice too since reductions inside a payload can be prepended to its display. A new print requires at least n further levels. Minimizing gives

    d(T(Wᵢ,v)) = k+1.

At i = 0 and j = k the final read skips exactly the prepended entries and returns the first P of Z(P). At i > 0 it returns the first P of the exposed stream. Thus **the terminal was already present in the starting syntax** in every case.

## 4. Actual repeated histories

Project the shortest display at p through the comparison in §2. Follow the old continuation and read back along p →* T(Wᵤ,v). After s transfers, 0 ≤ s ≤ k, a route from p makes k−s continuations and then reads entry su in z. The chosen payload becomes Bˢᵘ[P]. Its remaining su levels follow the old wrappers.

Indeed one more comparison when s < k exposes the first C on this route. This leaves k−s−1 further continuations on Jᵘ(z). Reading entry (s+1)u there uses the old entry su. The change Jᵘ(z) →* Wᵤ advances the P in the old Z(P) by u openings. Moving these steps past the reader and the stream exposures advances that same P inside the su layers, since Z passes its input to the old slot under a B at each tail step. On the other arm z →* Wᵤ merely exposes u cells. Reading entry (s+1)u there has the same selected payload. This establishes the next route by actual reductions. After k transfers the choice takes the front instead of another continuation. The new depth is 1+ku.

Use the ordered words of [§92](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#92-one-history-for-all-later-choices-of-proof). Number p freshly. At a contraction with application word a and binder word b prefix A[b] on the argument, a R[b] on the result, and the occurrence word at each insertion. These prefixes go to roots. Hold every gate node except the application root in the reading. A prefix on this root goes to the exterior when opening the gate and never enters the next gate.

All selected gate interiors on the read-back routes therefore have the **same list D₀** of original numbers. Passing a whole gate as an operand, duplicating it and putting it under further B layers have changed only its root. At U = T(Wᵤ,v) read the interior of the gate in the last Z argument, under u layers. Under the left history substitution its list becomes Φᵘ(D₀), for Φ the single gate opening. Under the right substitution it becomes D₀. This is a repeat of weight u−1, including the opening binder readings in order. One can bundle m levels to give weight m(u−1). These repetitions are finite. There is no single infinite shortest display.

**Size.** With v = Ω fixed, right depth (maximum number of operand edges on a syntax path) is bounded independently of n for the terms in §2 at any fixed m,j,u. The only growing syntax is a left spine in N. Each individual β step at most doubles right depth by the substitution bound in the [Lean test](../reviews/history-cycles.md). For any fixed L the quantity

    m max { right depth of V | U → V in at most L individual steps }

is bounded independently of n. This also covers L obtained from the lengths of binder histories on the fixed comparisons. With singleton initial words and a bounded number of individual contractions, each word has bounded size, independently of how many nodes have such words. The shortest depth k+1 exceeds all these bounds eventually. Thus the estimate of [the interval argument](gate-intervals.md#4-reading-a-bound-at-the-repaired-spelling) cannot dispense with its alignment hypothesis even for shortest displays ending at an old closed gate.

## 5. A limit even without a numerical formula

There is no total algorithm giving a ceiling on the affirmative depths from the operator, the three fixed terms p,P,S and their displayed fixedness proofs, even with any fixed collection of the bounded joins of §2. It suffices to require correctness in cases where a display exists and the two prints are equal to S. Totality is required on all supplied fixedness examples.

Take any machine on a fixed input. Replace N by a program which ignores c and builds the left spine on b while the final E stays pending. Let add(w) denote w with u further K arguments. With a standard λ representation of configurations, let halt(t) return K on halting configurations and E otherwise, and next(t) give the next configuration. Use

    M = λd t w.halt(t) w (d d next(t) add(w)),
    N = λc b.M M start add(b).

For literal printing, in the closed code for the initial configuration and the two computable operations guard every application U V as i U′ V′, recursively. Guard the calls to both operations as well. Use i M M instead of M M. The parameter is the printer's i, and I in the ordinary reader. Keep the already normal spines on w and b literal. With i supplied by I this implements the stated operations. At free i the syntax is normal. In the list step of §2 clear just the four original outer guards, keeping any guards in N on **both** arms.

A Boolean test picks the exact unevaluated branch. At two fresh variables the head calculation reaches the selected variable with no operands by confluence and factorization, so it replays with the actual branches. The sentinel remains pending throughout these calculations. If the machine stops in k−1 transitions, the computation therefore hands the reader precisely uk copies of K, as in §3. Both prints equal S. Otherwise weak head computation of the reader diverges with E pending. It can neither reach a field nor stop at Q D. In this case there is no display from p. A shortest purported display among all its successive register calls, S and the back print would need to pass to another such term at a smaller depth. The fixedness proof of p still works.

A total ceiling would now decide halting by bounded simulation. In particular a uniform decision of display existence on these fixedness proofs is impossible too. The negative instances use a front print without an abstraction reduct. The proof does **not** apply to a partial bound only promised to halt with all ends in S, or to an algorithm receiving an additional conversion of each end to S.

## 6. The unrestricted count of the controls

In the numeral construction v ↦ T(z,v) is injective on closed β-classes. None of its values equals P or S. This checks why identifying the printed ends alone does not count all the solutions.

Take a smallest common reduct in the following comparisons, allowing arbitrary j ≥ 0 and arbitrary closed tags. On one side take T(Jʲ(z),v). On the other allow another such call at an independent index and inequivalent tag, or any of

* P, I Q D, S and the two prints,
* any front read(Jⁱ(z)),
* any B power on P or I Q D.

The pending stops on the first side retain b(v) as last operand up to reduction. Against a pending register call this equates the tags. Against a non-call the possible last arguments before a field are D, I, K, E and the discarded stream, ruled out by the shapes in §3. For the stop I (r′ K) compare operators instead. The first operator reaches an abstraction over a field, incompatible with I. Once the other side has exposed an abstraction a pending call cannot match it.

At an abstraction endpoint follow the continuation wrapper of the call down to a **strictly smaller common reduct** of payloads. For clarity this comparison also works at unfinished stages. Use [the payload argument of §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#5-an-attempted-escape-with-the-same-kernel). Before consuming the wrapper, the last operand of the immediate operator of the stage is that wrapper. Its opposite application has the same visible slot. Cancel a at a selected front. At a stop after consuming the wrapper but with the tail pending, that operator is a binder. Open matching binders and continue with the stage inside. Its newly formed first child holds the preceding front, and its pending tail is the new variable. When tracking a wrapper already in the tail, compare the outside operands. A nonempty tail has a binderless operator so an opposite G must have expanded. A pending tail variable cannot match it. Recurse in smaller children. A leading I on the stage or tail after a gate opening adds one preliminary stop leaving these same operands visible. Local names stay free.

The payload opposite the continuation now descends from another continuation at the other tag, an old front, a print or the old input of a B layer. Every case is among the comparisons above, contradicting minimality. The argument also works in the nonhalting controls since a divergent reader has no field and retains the sentinel. Together with §2 and countable syntax this proves the count claimed.

## 7. What to keep from the test

Freeze the attempt to exclude a positive cycle from the two local paths, including at a shortest display. Its last use can be followed by a genuine change of slot. For the coupled problem the open question is whether the **proofs returned by the printer itself** constrain that change. In particular the front here is a direct read of a register. Its identification with S uses a long computation or fails altogether. This construction does not supply the padded instruction and the two independent rows of the candidate.
