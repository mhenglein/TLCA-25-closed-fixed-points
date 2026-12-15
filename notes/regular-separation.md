# A binary family of fixed points and finite-state separation

14 December 2026 · [Route A](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7716614866) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7716749073) · [Checks](../experiments/records/E004.md) · [Review](../reviews/A151.md)

**Ordinary theorem.** Suppose closed F fixes closed A and B modulo β. If representatives of A and B belong to disjoint forward-reduction-closed regular tree languages, F has infinitely many closed fixed classes. The same conclusion holds if a common closed observer applied to the two points supplies such representatives. No condition on any other solution is needed.

The proof gives an explicit generator and a quantitative bound. Section 5 gives two distinct zeros on which the proposed general separation principle fails, even after a common observer. Section 6 still handles those two zeros directly. Section 7 constructs an operator defeating the binary family for **every** pair of exits, even on any prescribed computably enumerable finite menu of operator spellings. Section 8 puts the common answer inside a closed injection of all β-classes into the fixed set. Section 9 extends the menu to arbitrary closed substitutions in finitely many open bases and arbitrary surrounding terms that reduce to their hole. The [unrestricted count](../research/problem.md) remains open.

## 1. What the separator sees

Represent syntax by trees with de Bruijn indices. A state assignment gives a value at each variable, computes the value at a binder from its body's state, and computes an application's value from its two child states. A language is recognized if membership depends only on the root state. A finite set of states suffices for a regular tree language, with indices written in unary if desired. A product handles two languages. All terms compared at the root are closed. Changes under binders insert closed terms.

Let K be a closed observer, possibly I. For each side choose a set of closed terms containing some representative of K A or K B respectively. Require that every β-reduct of a member remains a member. Disjointness implies **no cross-conversion**, by confluence. Disjoint raw colors on just the two reduction cones would give a weaker premise and are insufficient for the following proof.

## 2. Fixed points indexed by binary words

Use ⟨a,b⟩ = λp.p a b with p fresh. For every finite binary word s write Lₛ for its closed normal Scott encoding. The three cases take arguments e,l,r and return e, l applied to the tail or r applied to the tail. Order words lexicographically with a proper prefix first.

Make a closed normal Wₛ with the following forward reductions for every t and closed X.

    Wₛ Lₜ X  →*  F X     when t = s
             →*  A       when t < s
             →*  B       when t > s.

To quote a closed expression P externally, abstract a fresh j and replace every application M N recursively by j M′ N′. The code is normal. Supplying J = λx y.x y gives a path to the original syntax, without contracting original redexes. Write d = λc.c J. Use leaves λh x.h ⌜F⌝ x, λh x.h ⌜A⌝ and λh x.h ⌜B⌝. With a variable t as head, apply it to the three cases for s, then d and X. A matching bit uses a bound tail as head for the next three cases. An unneeded tail is ignored. Thus Wₛ has no redex and size O(1+|s|) for fixed F,A,B. This construction needs no quotation operation on λ-arguments.

    Vₛ = λv p.p Lₛ (v v Wₛ)       Zₛ = Vₛ Vₛ       Sₛ = Zₛ Wₛ.

Each Vₛ is normal. Then Zₛ → ⟨Lₛ,Sₛ⟩ and Sₛ →* Wₛ Lₛ Sₛ →* F Sₛ. In particular the terms are fixed without any termination test on F.

For s ≠ t put M = Vₛ Vₜ. It contracts to ⟨Lₛ,Zₜ Wₛ⟩. The second entry reduces to Wₛ Lₜ Sₜ and hence to the indicated target Y ∈ {A,B}. Thus

    M =β ⟨Lₛ,Y⟩,     M Wₛ =β F Y =β Y,     M =β ⟨Lₛ,M Wₛ⟩.        (1)

Changing the right half alone realizes the desired change with its entire surrounding syntax intact. Opposite orders give opposite targets.

## 3. The comparison

If s ≠ t and Vₛ,Vₜ have the same state, **Sₛ and Sₜ are inequivalent**.

Suppose otherwise and take a common reduct D. Mark the seed Zₛ in Sₛ and follow the marks to D. At a marked root contraction mark the new Zₛ inside ⟨Lₛ,Zₛ Wₛ⟩. A step elsewhere carries marks through ordinary substitution, including copying and erasure. There is no step strictly inside a marked seed, as the halves are normal. If one reads every surviving mark instead as Vₛ Vₜ, each step preserves the reading up to β. For a root step this is (1). For the surrounding steps the inserted term is closed and a marked seed has an application at its root, so cannot supply the binder of an enclosing redex. This argument also works starting with several disjoint marks.

Independently track Zₜ from Sₜ to D. The two groups of marks at D are disjoint. A seed has no proper redex and the two roots cannot coincide since the halves contain different normal labels. Put D inside K. Change the first group alone. By (1) and replay this gives K Y up to β. By confluence reduce to a member of the appropriate language. Track the untouched second group through this reduction. Change those surviving marks in the opposite order of halves. The resulting term

* remains in the same language, since each right-half replacement preserves the state, and
* converts to K applied to D with both original groups changed, by replay of the second group.

Starting with the other group produces a member of the other language convertible to this same term. This contradicts disjointness and forward closure. Empty groups cause no exception. Newly created unmarked copies need never be edited.

The residual argument is related to [A046](fixed-descent.md#two-changes-to-one-value). The new feature is that **just exchanging two normal subterms of equal state** implements the two changes, with their destinations determined by their order.

## 4. Quantitative consequence and a local version

If M labels use q states on their halves, there are at least ⌈M/q⌉ different fixed classes. Every single state fiber injects into the fixed classes. With finitely many states an infinite fiber suffices. With an effective finite automaton one can also take successively larger finite sets and find arbitrarily large certified families. More generally even an infinite-state separator must use at least 2ⁿ/k distinct states on the normal halves of length-n labels if F has only k fixed classes. This is a bound on this family of inputs, without requiring a finite state space for all syntax.

For a fixed pair of labels the proof needs less. On each side allow a set of checkpoints such that every reduct of the chosen representative reaches some checkpoint. On the side whose remaining edit is Zₛ ↦ Vₛ Vₜ, take all terms obtained by that edit at any disjoint subset of the literal sites of a checkpoint. On the other side take the opposite edit. If no term in one resulting set converts to a term in the other, the same proof excludes this collision. Indeed join with the chosen representative and continue to the checkpoint before making the second change. This condition concerns whole marked redexes. A finite-state separator is one sufficient way of checking it.

As a small regular example take D = λh u p.h h u p. For any closed W, the zeros D D W K₀ and D D W K₁ with distinct normal Booleans Kᵢ admit the disjoint languages R Kᵢ given by

    M ::= D D | λu.R
    R ::= M (any term) | λp.R p.

The last p is the immediately bound variable. The wildcard may contain bound variables. The grammars are preserved by capture-free substitution for free variables and by β-steps. In particular D D produces λu p.D D u p, and contracting (λp.R p) X gives an instance of R applied to X. One may take a permanently generating payload W. The proof does not need to control its reductions.

## 5. The proposed general separator is false

There are two β-inequivalent closed zeros U₀,U₁ such that for **every** closed K, no two disjoint forward-closed regular languages can contain representatives of K U₀ and K U₁. A zero has no abstraction reduct. Both zeros are fixed by I, so this is a counterexample to the separation premise as a general principle, not a finite count.

Enumerate triples of closed normal terms x(n,0),x(n,1) and a closed test hₙ taking these terms to K₀,K₁ respectively. Only the two inputs have to be normal. Interleave finite certificates of both reductions, and repeat every successful triple infinitely often. Every pair Vₛ,Vₜ from §2 with s ≠ t is included for **any** fixed F,A,B. Apply the half to I and first projection to recover its label, then inspect the first difference. A successful triple exists, so the enumeration can be made total.

Use normal numerals n and a closed normal code C for a step program. Set

    P(n,i) = λs.s C n x(n,i)        T = λc n x.c J c n x
    D = λh w p.h h w (p T)         Uᵢ = D D W P(0,i).

Here W is any closed term. The step program on c,n,x computes the nth test and applies it to x. From the resulting Boolean it computes the next normal input and returns λs.s c (n+1) x(n+1,i). Concretely, compile the total numerical searches on syntax as λ-programs on numerals, decode the selected syntax by a λ-interpreter, and put the input code c back verbatim. A decoded term convertible to one of the desired normal forms reduces to it by confluence. The step program does not have to know its own code. Take C to be its §2 code. Consequently P(n,i) T →* P(n+1,i).

**Different zeros.** In deterministic weak-head reduction every stop has at least one argument and the final one is P(0,i) with n successive applications to T, normalizing to P(n,i). The three head contractions in a round leave W unused. By [weak-head factorization](../formal/FrontierResearch/WeakHead.lean) any reduct has a last argument reduced from one of these. An abstraction is impossible. A common reduct would imply equal normal packets, hence equal indices and then equal bits by the certified test.

**Cofinal stages.** From any reduct one can reach D D W′ P(n,i) with n arbitrarily large, and then each subsequent stage, allowing the junk W′ to reduce. Start at a stage, perform one complete development, finish the two remaining head steps and normalize the new packet. D and the packet are normal. The first development thus only unfolds D D and develops the junk. These rounds are cofinal. Indeed a competing path of r parallel rounds can be joined with the first complete development with at most r−1 further rounds on the development side for r positive, by the triangle property for the first step. Postponing these r−1 rounds past the rest of the chosen stage preserves their bound by parallel diamond. Iterate. This is the rectangle argument of [A026](join-cost.md).

If a state assignment merges even two Boolean-separable closed normal terms, any representatives of U₀,U₁ can therefore reach equal states. First join the representatives with the originals, advance to a common later index displaying that pair, and use confluence on the junk. This also works in every common observer K. A reduction of K Uᵢ projects to a reduction of K z, with z fresh, by treating copies of Uᵢ and their derivatives as holes. No such copy can become the abstraction at an outer redex. Internal steps disappear in this projection and substitutions merely move, erase or copy holes. Join the two projected open terms, replay on both sides, and advance the finitely many surviving holes to the same later index and common junk. Closed insertions have the same states under binders. If all holes disappear, equality of states is immediate.

In particular a separator would have to distinguish **all** Boolean-separable normal inputs, including every distinct pair of the halves above. Hence neither finite states nor slow growth on the halves covers all inequivalent pairs.

## 6. Whole redexes get past this example

If F fixes A and B and K A =β U₀ and K B =β U₁, the sequence in §2 is nevertheless pairwise inequivalent. Apply the local test in §4 at the cofinal stages of §5. At a stage D D W′ P(n,i), every literal Zₛ lies inside W′. Both D and the packet are normal, D differs from Vₛ in binder structure, and no larger application on the outer spine has a literal abstraction as its left child. The edits thus leave the stage form intact with arbitrary junk. Opposite bits are still β-inequivalent by the last-argument proof, including across different stage indices. This conclusion works even with the [C022 payload](fixed-descent.md#all-fixed-representatives-of-the-actual-c) having unavoidable programs inside it.

The zero example tests why one must distinguish arbitrary changes of a normal half from changing it only within a specified redex. The local test is closely related to A046 and does not supply an unconditional separation argument. In particular if the generated class already equals one target, editing the displayed seed can take it to the other. For an unrestricted proof one would still need to exclude that coincidence for a suitable generator or escape it by a different construction. No proof here establishes either step.

## 7. One answer for every word and every pair of exits

There is a single nonidentity operator with infinitely many fixed classes for which **no two distinct fixed points admit the separator in §1**, even with a common observer. Every call of §2 gives the same fixed class. This is stronger than the example of two zeros for I.

**Ordinary theorem.** Choose a computably enumerable relation R on closed syntax with finitely many literal G for each F. No effective bound is needed. Allow G = F as an extra option. There are a closed C and a distinguished fixed class A such that

1. For every allowed G at C with G =β C, every word s and **any** closed U,V, the term Sₛ(G,U,V) of §2 represents A. Use the codes of the actual G,U,V.
2. Every closed Y satisfying Ωᵈ(Y Ω) =β Y Ω and (Ω Ω)ᵉ(Y (Ω Ω)) =β Y (Ω Ω) for some positive d,e gives Y C in A. Powers here denote iteration. This includes every ordinary fixed point combinator.
3. Infinitely many other closed fixed classes exist outside both families.

This includes a partial algorithm returning a finite menu of spellings from the operator's syntax alone. Enumerate its outputs when it halts. We construct C **after** choosing R. The conclusion does not apply to the β-saturation of this finite menu.

### The list

Use the [literal list classifier](../research/claims/C021.md) C = C_E = λx.L_E(x) of [A136 §1](inner-delay.md#1-the-test), where L_E(x) is the actual output abstraction. Use Scott indices n starting at zero, successor, and the constant zero partner map. Thus all literal ends E n and E (partner n) have equal **C-images** by the list links.

We use the following theorem from A136. Suppose a set contains every literal end. For each fixed X in the set require that the first abstraction of X in deterministic weak-head reduction have a common reduct with L_E(Y) for some Y in the set, in at most b parallel rounds **from that abstraction**. One b must work throughout. Then C has infinitely many fixed classes outside the set. See the [descent](inner-delay.md#3-forcing-the-charge-inside-the-first-abstraction). There is no charge for reaching the first abstraction.

Set E = Θ (B ⟦B⟧), with Turing's Θ and a numeral for the syntax of the finite program B. Then E n takes head steps to B ⟦B⟧ E n with literal E. From the code of B we compute the code of E by writing that application and thus the code of C_E. The separate E argument gives a **literal** C_E when needed. This combines [A047 §4](../research/approaches/A047.md#4-make-the-entire-padded-sequence-agree) and [A108](closed-choices.md#3-agreement-and-the-missed-components).

B runs a total check on n for one of two records. Enumerate all finite syntax and certificates. On failure use C, empty word, exits I,I. Partner addresses run the same check at zero.

* A program Y with witnesses for both tests of part 2. Continue by head steps to Y′ C with Y′ a decoded term convertible to Y. Use C built from the E parameter.
* A word, two closed terms and a code i for G. Check a proof of G =β C and either literal equality with C or a finite witness for R(C,G). Continue with the program below.

Use a canonical coding so the same G always gives the same number i. To supply the **literal** numeral for i, count down a computation for i in Scott form with a separate accumulator starting at zero. Use Θ on λr n t k.n (k t) (λm.r m (λz s.s t) k). The successor case inserts a Scott successor without reducing t. At zero the driver passes exactly the i-fold successor to the continuation. The count can use a head computation supplying the constructors. No copy of the certificate or address remains in this accumulator.

### Two paths from the same program

Let Qᵢ be one fixed program applied to the literal numeral for i, reducing to the normal §2 code of G. Computing that syntax on numbers and decoding suffices by normality and confluence. Put Dᵢ = d Qᵢ with the decoder d from §2. Thus Dᵢ z =β C z at a free z.

Use the two exit leaves lo,hi of §2 with computations for their normal codes. Use the literal equality leaf go = λh x.h Qᵢ x. Write [u,v,w] = λp.p u v w with triple projections π₀,π₁,π₂. Put next(r) = λu.u (r π₀) (r π₁) (r π₂). Use a Church fold over the word to compute the table r.

    empty    ↦ [go, λu.hi, λu.hi]
    0-tail   ↦ [lo, next(r_tail), λu.hi]
    1-tail   ↦ [lo, λu.lo, next(r_tail)]

With l computing the normal Scott label of the same word, put the following template on the head path by literal substitution of the computations.

    W = λt x.t (r π₀) (r π₁) (r π₂) d x
    V = λv p.p l (v v W)                T = V V W.

Reducing the templates **under binders** gives the exact normal halves and program of §2, hence its binary point. The exit codes have normal forms even for divergent exits. Alternatively use only weak-head steps. T reaches W l T with T untouched. A matched bit selects next(r_tail) applied to the remaining label. The empty case selects go. This is induction on the word using the two constructor calculations. Neither go nor an exit is entered along the way. Hence

    T →* d Qᵢ T = Dᵢ T.

There are arguments pending until this displayed application. The first abstraction has yet to be reached. T is fixed. The [finite control](../experiments/records/E004.md) tests the two paths separately.

### The bound and the count

Take as the set in A136 all literal ends, all the T above and every p(C) for p(f) exposing arbitrarily many nested unary f heads. In the first branch the [two divergent tests](closed-choices.md#2-why-the-tests-can-be-repeated) give a head path from Y′ f to f q(f) with λf.q(f) again passing both tests. Iteration gives productivity. Every productive p similarly reaches f q(f) with q productive. Substitution gives a head path to the literal L_E(q(C)), at cost zero after the first abstraction.

For the other branch Dᵢ z =β L_E(z). Its head calculation reaches a first abstraction without using z as operator. That abstraction has a finite join with L_E(z). Substitute T into the head path and join. The same number of parallel rounds on the left suffices since T may be left idle. The corresponding ends and T itself reach precisely this first abstraction with T substituted. The successor in the set is T. Take the maximum over the finitely many actual i. This is the only use of the finite menu.

The second branch gives fixed ends. In the first branch the value of the end is C(q(C)), where λf.q(f) passes the tests, so q(C) occurs up to β as an end. C is not identity since C Ω reaches an abstraction. All end images coincide. Thus every end represents that common image. This proves parts 1 and 2. A136 gives part 3. Now a regular separator for any pair of distinct fixed points would make §3 separate two equal-state halves, contradicting part 1 with G = C.

A finite list containing A and any finitely many other fixed classes covers all the displayed answers for every pair drawn from it. **It fails actual exhaustion.** This example defeats a use of finiteness confined to covering those answers. It leaves open whether covering *all* closed solutions forces separation. Section 9 enlarges the menu. Arbitrary β-equivalent spellings remain an open case.

## 8. What a search using actual exhaustion would add

Suppose finitely many known representatives exhaust the fixed classes. On a **promised fixed input**, search in parallel for conversion to each representative. This gives a partial computable program halting on every promised input and separating each pair of classes. The promise includes every syntax for the same fixed point. Nothing requires termination elsewhere.

The counterexample in §7 can be strengthened. Keep all three conclusions. We can arrange a **closed injection** J of all closed β-classes into the fixed classes, with J I representing A. This means J t =β J u iff t =β u. In particular no computable program halting on every fixed input and returning the same integer on equivalent fixed inputs can distinguish A from **any** J t. Its composite on closed syntax with J would be a total class-invariant integer function. Two different answers are impossible. Give a waiting term the instruction to run the function on its own code and then denote one of the two inputs with a different answer, as in the [waiting-name argument](equivariant-numberings.md#1-setting).

More precisely, suppose two disjoint computably enumerable sets on syntax contain every representative of A and J u respectively, with u ≠β I. One can compute a fixed point outside their union, given their enumerators. Use a waiting name w for the instruction to denote u if the term J w enters the first set and I if it enters the second. Either event would put J w in both sets. Thus J w is the promised point. The sets need not respect β away from the indicated classes.

This is a distinction between two domains of search. One can still separate any finite list under a promise that the input belongs to that list. Even the single predicate of convertibility to A is enumerable. What fails here is classification on the whole fixed set.

### Adding ends without losing the other fixed classes

Use the [length-one construction of A136 §7](inner-delay.md#7-disjoint-cycles-of-a-prescribed-period) and its [two-payload comparison](inner-delay.md#2-the-open-argument). We spell out the ordinary extension to arbitrary tags. Write L(Y) for the literal C output and H(p) for the same abstraction with payload p a in place of a Y, where a is its binder. Use the normal decoder and code of A136, writing D(Q) →* λp.H(p). Thus D(Q) p →* H(p) in at most c parallel rounds uniformly in p. For each h ≥ 0 and closed t put

    G = λr q x v.v (D(q) (r Iʰ r q x))      N = G under h unused binders
    Pₕ(t) = N Iʰ N Q t                      Xₕ(t) = H(Pₕ(t)).

Here r Iʰ appends h copies of I. With a free, Pₕ(t) a reaches a (D(Q) Pₕ(t)), hence a Xₕ(t). This proves Xₕ(t) →* L(Xₕ(t)) and fixedness for **every** t.

In the list of §7 add one branch for every h, with head path to a literal H(P′(I)) described below. The H template is available by substituting the literal E parameter. The normal code Q for its abstraction can be computed from the self numeral. Write Q′ for that fixed computation and c′ for a uniform bound on D(Q′) p →* H(p). Neither depends on h. For a computation m of the Church numeral h take

    U = λu.u I                K = λu x.u
    G′ = λr q x v.v (D(q) ((m U r) r q x))        N′ = m K G′
    P′(I) = (m U N′) N′ Q′ I.

Reducing inside this expression gives Pₕ(I), including the exact h unused binders. Alternatively, by head steps m U N′ reaches N′ followed by h copies of I, then m K G′ consumes them and reaches G′. These head calculations use the numeral at free constructors first. A numeral expression convertible to the Church numeral exposes the first constructor and a tail convertible to the preceding iteration, or the base. Substitute the actual constructors and repeat. After consuming the tag the operator of P′(I) a is λv.v (D(Q′) P′(I)), with the **same unevaluated** P′(I). Thus each new end is fixed. Its C-image equals the common image, and Xₕ(I) represents A for every h.

We no longer have a single bound after the first abstraction for all these ends. Keep b just for the original terms of §7, including their successors. Their verification uses only the prescribed branch, so it still works for the enlarged E.

### Separation by a strict decrease

Write P ≼ᵢ R if some common reduct costs at most i parallel rounds on the left, with no bound on the right. Advancing P keeps this bound. Advancing R by k rounds costs at most k extra on the left, by parallel diamond. Use the following [A136 §2](inner-delay.md#2-the-open-argument) projection, including its ordinary extension. Comparing two output abstractions with payloads p,q at cost i gives p ≼ᵢ q or p ≼ᵢ a M for a literal end M. The first p may be Pₕ(t) a and q may be another arbitrary open payload. This is a claim about the actual terms under the binder.

Fix h greater than b,c,c′. If possible minimize i in a comparison from Xₕ(t) for **any** t ≠β I to

* an old term of the set in §7,
* a new literal end or its first abstraction H(P′(I)), or
* any Xₕ(u) with u ≠β t.

The common reduct is an abstraction, so on the right we may start at the first abstraction by weak-head factorization. For an old term, fixed by the alleged equality, pay at most b to compare instead with L(Y) for another old term. Project. This gives Pₕ(t) a ≼ᵢ₊ᵦ a M for M either Y or a literal end. For either remaining type of competitor project directly at budget i, getting a literal-end alternative or the indicated open right payload.

In any comparison to a M the left must spend h rounds contracting the delayed spine. The tag need not be normal. Until those h contractions the only other steps are within t, since the two copies of N, the identities and Q are normal. At most one spine contraction occurs per parallel round. On finishing this prefix the tag may be any reduct t′ of t. Advance the left for free to a Xₕ(t′) and strip a. This gives Xₕ(t′) ≼ⱼ M with j ≤ i+b−h, contradicting minimality since t′ ≠β I.

For the direct comparison with P′(I) a or Pₕ(u) a the left must again pay h. Before then the application ending in a has as operator an application ending in a reduct of t. On the right use weak-head factorization. Before consuming its tag the operator ends in a reduct of I or u, impossible by the respective inequalities. After consuming the tag the operator is an abstraction or the free variable a. A restricted suffix preserves these distinctions. Once h rounds are paid, advance the left to a Xₕ(t′). Matching this free head forces the right path through a (D(Q′) P′(I)) or a (D(Q) Pₕ(u)). Strip a and advance the right at cost c′ or c. We now have a comparison from Xₕ(t′) to the corresponding H at cost strictly below i. In the last case t′ ≠β u still holds.

This contradiction proves that J = λt.Xₕ(t) is injective. In a comparison of unequal classes at least one tag differs from I, so we may start the minimization from that side. This replaces the escape step of §7. The remainder of its proof is unchanged. The fixed classes J t for t ≠β I escape even though J I is the common answer.

### A necessary condition for attempts with this list

The descent has a converse use. For any literal classifier suppose its ends fall into a set with the A136 bound b and successors therein, or have first abstractions H(P′(u)) of the displayed kind at arbitrary delays, now allowing arbitrary last tags u. Assume the same uniform decoder bound c′. **Every single omitted tag class t gives infinitely many closed fixed classes.** Indeed use only left tags convertible to t in the minimum, and compare against any Xₕ(v) with v ≠β t. The right tag u in every exceptional comparison differs from t. The same strict decrease proves Xₕ(t) ≠β Xₕ(v). The closed map v ↦ Xₕ(v) always returns a fixed point, so its nonconstant range is infinite by the [finite range theorem](../sources/README.md). Thus finite count would require every tag class in this presentation. There is no claim that an arbitrary list admits the indicated split.

**Limit.** For the original question one needs an argument producing a failure of classification, or a new fixed point, from arbitrary inequivalent fixed points. This construction chooses the operator and arranges a specific comparison on its outputs. A finite exhaustive list is impossible for that operator. We have no corresponding argument for an arbitrary F.

## 9. Infinitely many literal programs

The operator in §§7–8 can defeat a larger set of binary calls. Let the menu supply finitely many **open** expressions G per operator, with ordered free variables z₁,…,zₖ. Keep only expressions with G =β C in the open calculus. Include C itself. Now part 1 of §7 holds simultaneously at every literal spelling

    W[G[U₁,…,Uₖ]/z]

where the Uᵢ are arbitrary closed terms and W has at most z free with W =β z. All substitutions avoid capture. Both the unused computations and the number of occurrences of z under binders may be unbounded. For example one may use G = λx.K (C x) z₁ with K = λu v.u, then W = K z (λv.v z). Here G reduces to C by contracting C x under the binder, since C is literally an abstraction. All previous conclusions, including the injection in §8, hold for the same enlarged construction.

Add to the binary records the Uᵢ, W and a finite certificate for W =β z. The accumulator still records just the base index. Let Qᵢ compute the §2 code of λz₁…zₖ.G from that index. Let q₁,…,qₖ and q compute the codes of the Uᵢ and λz.W respectively. With j fresh replace the computation in the equality leaf by

    Q* = λj.q j (Qᵢ j (q₁ j) … (qₖ j)).

Under binders first compute all the codes. Contracting the displayed applications of those codes and the resulting abstractions performs substitution **in delayed syntax**. The translation of an application is j applied to its two translated children, so translation commutes with substitution by induction, with fresh binders in the abstraction case. Thus Q* reduces to the exact normal code of the required spelling.

For the other calculation write J = λx y.x y as in §2. The head path from d Q* T reaches

    q J (Qᵢ J (q₁ J) … (qₖ J)) T.

For fresh u we have q J u =β u. By confluence and exact weak-head factorization it reaches bare u by head steps. Substituting the displayed argument and keeping T pending therefore reaches Qᵢ J (q₁ J) … (qₖ J) T with all the arguments unchanged. At distinct fresh variables we have

    Qᵢ J a₁ … aₖ y =β L_E(y).

Its first abstraction has a finite join with the right side. No free variable can be used as head before that abstraction. Substitute qᵣ J for aᵣ and T for y throughout. The head prefix is preserved and the join costs no extra parallel rounds. Hence the maximum b is still over the finite **base** indices for the enlarged classifier. The rest of §8 applies with the constants for this classifier.

### A spelling still outside the menu

Even this closure misses infinitely many spellings. Consider

    (λk.k I … I ⌜C⌝) (λu₁ … uₙ a.a J)

with n identity arguments. It converts to C by restoration. Every proper subterm is normal. No instance of a base can be normal since it converts to C, whose stage under the two binders continues head reduction indefinitely. A qualifying W must contain z since reduction cannot introduce a free variable. Consequently a closed base instance must occur literally, and the only possible occurrence is the root. But each open base already reaches a first abstraction in a fixed number of weak-head steps, unchanged by closed substitution. Finitely many bases give a uniform bound. The displayed term needs at least n+2 such steps, excluding a root match for large n.

This proves a limitation of the menu description. It says nothing about whether a binary call using one of the missing spellings actually escapes A. The unrestricted count remains open.

### Why a delay in the spelling need not pay for the next comparison

A tempting way to escape A is to set

    Rₕ x = (λu₁ … uₕ t a.a t) Iʰ x,        Gₕ = λx.H(Rₕ x).

Then Gₕ =β C, and the binary point T at Gₕ reduces to H(Rₕ T) by §2. But after paying h rounds on Rₕ T a, the tag T may already have advanced in parallel to T′. Stripping a gives a smaller comparison from T′. To repeat the same argument we need it from T. Unlike §8, the tag here is the entire next point. There is no fresh delayed head around the reduced tag.

The proposed general cost rule is false. For h ≥ 3 take t = (λu₁ … uₕ v.v) Iʰ I. Then Rₕ t a ≼ₕ₊₃ a I. Contract the h successive unused binders of each spine in parallel with their counterparts, then take three single steps. Yet t does **not** satisfy t ≼₃ I. Its only redex at each stage is the next spine contraction, and I is normal, so it needs h+1 rounds. This refutes subtracting h from the budget while retaining the literal tag. The [control](../experiments/records/E004.md) checks both orders for disjoint steps. It does not refute a more specific invariant on actual binary points.
