# Finite agreement of fixed-point choices with a free counter

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839222873) · [Rotation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839376690) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839502468) · [Finite lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839515832) · [Review](../reviews/open-clocks.md)

Can activating an instruction only at a sufficiently long counter prefix turn a [count with an open proof](protected-evaluations.md) into an unrestricted finite count? A function as the unknown makes the equation at a free starting value compulsory. But even after a finite stop, changing the spelling of a repeated answer to a cheap fixed-point choice can hide an arbitrarily high cost.

Here is one closed H and a closed family of operators Bᵥ.

* For **any finite list** of fixed-point combinators Y₀,…,Yₘ there is a closed w fixed by H such that Yᵢ B_w = w for every i. A stronger form in §2 works with arbitrary parameterized uniform choices. There is a general implication for finite counts.
* **No w works for all choices.** In fact for every closed v and every fixed class of Bᵥ, only finitely many of a specific sequence of ordinary fixed-point combinators can give that class. When v is H-fixed we give a bound from a finite proof, applying to the class of v itself. Thus the sets on the H-fixed promise defined by simultaneous agreement have the finite intersection property and empty total intersection.
* Each Bᵥ and H have countably infinitely many fixed classes. At H one can embed whole actions in reverse, with identification exactly by meeting after equal times. This gives disjoint cycles of every positive period. The same delay argument rules out finiteness for the stopped programs of §5.
* An algorithm cannot always give two different fixed classes on the infinite examples in §6, even allowing an arbitrary finite list of guesses.
* In particular, at a single ordinary operator, a fixed class can require arbitrarily many parallel rounds on one side of **every** proof, depending on the class. This includes classes admitting a fixed-point choice with a very short proof when the parameter is held fixed.

Work with arbitrary finite untyped λ-terms, including divergent terms. Equality means pure β, even at open variables. A fixed-point combinator here may satisfy its law just on all closed operators unless otherwise specified. The results are ordinary proofs with separate focused checks. **TLCA 25 is open.**

## 1. Advancing the counter

Let I = λx.x, σ(t) = λb c.c t with fresh b,c and tⱼ = σʲ(z) for free z. Use literal insertion in σ. For arbitrary closed L consider

    Φᵢ X = λz.L tᵢ (X t₁).

The shifts X ↦ λz.X t₁ and Y ↦ λz.L tᵢ (Y z) compose in the two orders to give Φᵢ and Φᵢ₊₁ on arbitrary arguments. Thus they give inverse maps on fixed classes. The first is a bijection on periodic classes preserving the action too. The composites there are the corresponding permutations, and both maps commute with the actions by associativity. The same argument works for any update in place of σ.

In particular equality of X tⱼ and Y tⱼ **at one j with z free** suffices for equality of Φ₀-fixed X,Y. One can also use their equations backwards j times and then abstract z. Each fixed function reaches an abstraction, so this last step uses no η. Even if L checks for a long prefix of the clock before enforcing an equality, one use at the appropriate time can suffice.

### The stream list

We use the literal [list with stream index](printer-prefix.md#1-a-list-with-an-arbitrary-stream). Put ⟨a,b,c⟩ = λs.s a b c and let K₀,K₁,K₂ be the respective three-place selectors. For any index r put r⁺ = r K₂ and rⱼ = r followed by j such projections. Under a fresh binder a use

    f = λp q r y u.p p q r (a (r K₀)) ((p p q r⁺ y (q p q r⁺)) u)
    g = λp q r.(p p q r⁺ (a (r K₁)) (q p q r⁺)) (q p q r)
    Jᵣ(x) = λa.f f g r (a x) (g f g r).

The binder of J scopes over the installed occurrences of a in f,g. In the data r,x it captures nothing. At any j we have Jᵣ(rⱼ K₀) = Jᵣ(rⱼ K₁). A front expansion places the first print at the front, moving the old input into a new first child. A back expansion places a child carrying the second print at the end. Expand the front at the second input against the back at the first to realize the link. To lift a link to earlier levels, expand both fronts. The steps work with all external names free.

Two readings of a join will be useful. A wrapper is a subterm a x representing a whole field. A finished forest has all exterior calls fully supplied, with arbitrarily reduced indices and payloads. When reading an index from an initial r, allow any reduct of the corresponding rⱼ.

1. A comparison of Jᵣ(x) to Jₛ(y) gives a comparison of x to y or to some **literal** sⱼ Kᵢ, i = 0,1, at a proper subterm of the joined syntax.
2. A comparison from any finished forest with a distinguished wrapper a x on the left to Jₛ(y) gives the same alternatives, keeping a bound on parallel rounds on the left. Include the enclosing binder. These readings need no equality of the indices in advance.

For 1 use the [unfinished comparison](printer-prefix.md#4-rebuilding-the-stream-inside-a-different-recursion), allowing separate initial indices. By weak head factorization the initial stage has a cycle of arities five down to one. With at least two remaining operands the wrapper and tail are compared separately. At one remaining operand, compare the tails and open the two head binders at the same fresh name. Their smaller bodies are expanded stages with the old wrapper in a first child and a tail variable. An application of a child to a tail has an operator with no binder reduct. To reach such a form a base tail must have taken its three head steps. Descend to a smaller comparison in the appropriate part. Each new index is the previous index applied to K₂, and each new payload is obtained by supplying K₀ or K₁ to that index. Any internal reductions respect this description by substitution. In particular one can prepend steps from the literal right print. There is no comparison just up to a score.

For 2 take i [cofinal waves](stopping-printers.md#2-a-stop-on-the-first-list) of the finished left forest when its bound is i. Each extends full parallel development, completing the exterior blocks. At the chosen wrapper take one full development inside x per wave. The wrapper persists once and the payload has had only i rounds. This endpoint extends the given join by the parallel triangle. On the right, exact factorization to this finished target forces whole blocks. Old wrappers persist through the blocks. All additions start at literal prints as in 1. Once again no address-dependent conversion price is needed. This argument does not require restrictions on the data selected by the stream.

One further consequence of the finished reading is Jᵣ(x) = Jₛ(y) only if r = s. Continue a join to a finished forest on one side. Transport on the other side preserves the root index up to conversion. See [the three stream facts](printer-prefix.md#1-a-list-with-an-arbitrary-stream).

## 2. Finite agreement

Set

    A = λd x k.k x x (d d x),          R(x) = A A x,
    C(w) = λz.R(w t₁),                 Aᵣ X = λz.J_{r z}(X t₁),
    Bᵥ = λX z.J_{R(v t₁)}(X t₁),      H(w) = λz.J_{R(w t₁)}(w t₁).

Here t₁ uses the z bound at that location. The templates may be abstracted to ordinary closed terms. Two steps give R(x) →* ⟨x,x,R(x)⟩. In particular Bᵥ = A_{C(v)}.

For closed D put Gᵣ X = D r (Aᵣ X) and F(w) = G_{C(w)} w. A choice associates to every closed r a closed solution of X = Gᵣ X. It may be a λ-term applied to r, or a partial computable map on codes defined on all such inputs, respecting β on r up to β of outputs. For **any finite nonempty list** of such choices there is one w fixed by F for which **all** the choices at C(w) give w.

Indeed let u₀,…,uₘ be the respective choices on the single r given simultaneously by the following syntax. Under λz start with m triples whose successive pairs are

    (u₀ t₁, u₁ t₁), …, (u₀ t₁, uₘ t₁),

each with the rest as third argument. End in R(u₀ t₁). With no pairs just use that tail. These equations have closed solutions. For λ-choices take a fixed point of the program producing r from the choices at r, then take those choices. For code choices use simultaneous program recursion as detailed below.

By §1 all Aᵣ uᵢ agree, since one link per pair suffices at the common index r z. Applying D r and using fixedness identifies every uᵢ with u₀, say w. The displayed finite prefix now folds to R(w t₁) **with z free**, giving r = C(w). Thus w = G_{C(w)} w. Invariance gives the required values of the choices there.

If F has finitely many fixed classes, there is a **single** such w simultaneously for **every** choice of the indicated kind. Otherwise take one failing choice at each fixed class, contradicting the finite-list statement. At D = λr x.x this applies to H, with the ordinary choices r ↦ Y Aᵣ. We will see why no such universal w exists in this case. For arbitrary D the hypothesis is meaningful, for example when D ignores the second argument. The lemma alone gives no obstruction to a finite count at that generality.

### What needs invariance?

Here and in §6 use an effective coding of finite syntax, an interpreter returning a term equal to the closed term coded by a given number, and the ordinary recursion theorem for programs. The interpreter can first compute a normal code and apply the [term interpreter](../formal/FrontierResearch/Interpret.lean). Equivalently translate to combinators and evaluate their application tree. Only terminating computations on actual data have to decode correctly.

For a program index e let uᵢ(e) be a literal closed expression interpreting output i of e on empty input, with e and i supplied as numerals. Its finite syntax is computable without running e. Build r(e) by the displayed template on these expressions. Use the recursion theorem to make e compute the tuple of choices at the syntax of r(e). Every such syntax is closed regardless of termination, so the program halts. Each uᵢ(e) is therefore equal to the corresponding output. This uses only the usual diagonal on program codes. For a requested behavior Q(e) let s(p) code p supplied with its own number. Take p computing Q(s(x)) on input x, then set e = s(p).

Even choices **depending on the spelling** of r therefore agree at some common literal r which is equal to C(w), where w is their common output and is F-fixed. Invariance is used just to change the argument syntax from that r to literal C(w). One cannot make this change for a general algorithm. It even suffices before this change that the choices return solutions on every closed parameter of the indicated literal prefix form.

## 3. Every fixed answer excludes all sufficiently long delays

For h ≥ 0 put, with h separate copies of I,

    Nₕ = λs₁ … sₕ d b.b (d I … I d b),
    Yₕ = λb.Nₕ I … I Nₕ b,
    Zₕ(b,t) = Nₕ I … I Nₕ b t.

These Yₕ obey the fixed-point law even on a free operator. Use the directed cost d(M,N), the least number of parallel β rounds from M to a common reduct with N, with the N arm arbitrary. It is finite precisely at convertible terms. We use [the parallel rectangle and composition](../formal/FrontierResearch/Directed/Budget.lean) as in [the delay criterion](stopping-printers.md#1-delaying-a-tagged-solution). One may freely advance M and add costs across a common middle term. Substitution of a fixed expression for a free variable preserves a bound by taking identity rounds on that expression.

**The cut.** Let b be the literal Aᵣ of §2, inlining the displayed binder of J, or Bᵥ. Allow b′ to be any reduct of b. If Zₕ(b′,t) reaches a common reduct with a literal abstraction at cost l on the left, then l ≥ h+1. Moreover for a further reduct b″ of b′ and some t →* t′, one can start instead from a binder over a finished forest with a distinguished wrapper around

    Zₕ(b″, σ(t′))

at cost ≤ l−h−1 against the same abstraction.

Indeed Nₕ is normal. Up to and including supply of d, the h+1 spine redexes must be taken in separate rounds. Early rounds may reduce b′ and t. The root must become a binder so all these redexes have to fire. Cut immediately after the last of them. The unsupplied b-binder has body b (Nₕ I … I Nₕ b) with b a variable. The separate argument for this binder may be an arbitrary further reduct of b′.

Before supplying that argument, advance it to b″ with a finished forest under its three binders X,z,a and a literal old wrapper a (X t₁). This is possible by §1 cofinality applied with X,z free from the initial b. The argument X t₁ is normal. Now supply b″ and t′ to expose that forest with the indicated recursive call. Substitution in a finished forest changes only data. All these advances after the cut are free on the left by the rectangle. This need to allow **reducts of b in the recursive comparison** matters, since the row may have computed during the delay.

**The pending argument.** Every application reduct of Zₕ(b′,t) has as last operand a reduct of t. By [exact weak head factorization](../research/claims/C019.md), take deterministic head steps first to the very endpoint up to an inner suffix. Up to the supply of t it stays pending and thereafter a binder is exposed. The inner suffix at any earlier stop preserves the last application. This also applies with open t.

In particular with t = tⱼ for j ≥ 1, a comparison from Zₕ(b′,t) to a literal print

    R(v t) K₂ … K₂ Kᵢ      (i = 0,1)

can be read against literal v t at **no extra cost**, with the same endpoint. On the right, before reaching v t the head path has pending last operand a three-place selector or R(v t). Neither has a common reduct with the two-binder t, since R unfolds to a one-binder triple with variable head. Thus the right arm to the endpoint factors through v t. The argument applies at a binder endpoint as well. This is a statement about the indicated spellings, stronger than convertibility of the print to v t.

### Applying the estimates

Suppose X = Yₕ Bᵥ. If X tₙ = v tₙ for some n with z free, the equality persists at every j ≥ n by substitution. For any y = v we get

    h+1 ≤ d(y tₙ, J_{R(y tₙ₊₁)}(y tₙ₊₁)).                          (1)

The right side k is finite by X's equation. Put b = Bᵧ. Minimize p = d(Zₕ(b′,tⱼ), y tⱼ) over j ≥ n and reducts b′ of b. These comparisons are finite. Append the comparison of cost k specialized by replacing z with σʲ⁻ⁿ(z). Cut and read the surviving wrapper by §1. The cost to the right old y tⱼ₊₁ or a print is at most p+k−h−1. In the print case the preceding argument recovers the same y tⱼ₊₁. The new left probe has an allowed b″ and index j+1. Minimality gives (1).

If X tₙ never equals v tₙ, take any y = X and use b = Bᵥ. Now

    h+1 ≤ d(y z, J_{R(v t₁)}(y t₁)).                                  (2)

Use n = 0 in the same minimization. A right print would imply X tⱼ₊₁ = v tⱼ₊₁, so the old field suffices.

For fixed v and any one proposed answer X the case and the right bound can thus be chosen independently of h. Hence the family Yₕ Bᵥ meets each class only finitely many times. If v is H-fixed then v itself is Bᵥ-fixed, so §1 shows that the first case requires X = v and we may use n = 0. At any other answer X = Yₖ Bᵥ we can choose y = Nₖ I … I Nₖ Bᵥ, giving right cost at most k+4 in (2) by ordinary head steps.

In particular (1) holds at n = 0 on **every spelling** y of an H-fixed w with Yₕ B_w = w. This proves the failure of total agreement and gives unbounded minimum directed cost for the displayed open equation at the single H by §2. It also gives d(y,H(y)) ≥ h with H(y) the inlined abstraction. Apply the join to z and append the single contraction of H(y) z to the body.

## 4. Other H-fixed classes and cycles

For any closed L use the following templates. All occurrences of the local name z in t₁ refer to the z of that expression.

    b(t) = λl.l t,                    B = λb l.l (L (b I)),
    D = λd z q.J_{R(d d t₁ (B q))}(d d t₁ (B q)),
    X(t) = λz.D D z b(t).

In D inline the abstraction of J. We have B b(t) = b(L t), and hence

    X(t) = H(X(L t)),        X(t) = X(u)  iff  Lⁱ t = Lⁱ u for some i ≥ 0.

The first law and the reverse implication follow by unfolding. For the forward implication, suppose the tags never meet. Choose a common reduct of least size, varying j ≥ 0, for the two terms

    D D tⱼ (Bʲ b(t)),         D D tⱼ (Bʲ b(u)).

These joins exist at j = 0 by opening the assumed equality. Up to consumption of the last argument it stays pending. Once consumed, the root is the binder of J. Thus at an application endpoint we recover equality of the last arguments and then of Lʲ t and Lʲ u by applying to I. At a binder endpoint both sides factor through the literal instantiations of J with old inputs the two calls at j+1 and respective streams R of those calls. Reading 1 gives a strict subterm join of the left new call with the right one or a print on the right. In the latter case use the pending-argument proof of §3. The last operand of the left call is now convertible to b(Lʲ⁺¹ t). That one-argument wrapper cannot meet a three-place selector or the triple R of a call. Hence the print again factors through the literal right new call. We have a smaller common reduct, a contradiction.

Taking L = I gives a closed injection of all closed β-classes into the H-fixed classes. For period l ≥ 2 take Church pairs of an l-way selector and an arbitrary closed label, with L rotating just the selector. On this set distinct classes never meet after equal times, since the phase and label are recovered by projections at each stage. Thus H rotates the represented classes backwards and the cycles have exact period l. This argument does not claim H injective on arbitrary inputs, where the shift to t₁ may itself forget information.

## 5. A stop at the closed counter

Choose any closed c = σ(c) by a fixed point. For any closed r put b = Aᵣ and consider the values Yₕ b c. They are all fixed by x ↦ Jₛ(x) for s = r c, and we allow any chosen spelling of s in this section. Suppose either

* s is a literal finite prefix of triples ending in R(M), with arbitrary closed entries and arbitrary M, or
* no sⱼ Kᵢ, i = 0,1, is fixed by that operator. In particular the stream can keep printing only Ω.

Then each class occurs for only finitely many h. Thus Aᵣ has infinitely many fixed classes. This argument uses a diagnostic specialization. We make no assumption that arbitrary solutions at c extend back to functions.

Indeed take any y = Yₕ b c. Form a finite set V consisting of y and in the first case all literal payloads of the finite prefix and M equal to y. Use just y in the second case. Set

    k = max { d(v, Jₛ(y)) | v ∈ V }.

This is finite and depends only on the chosen representative y and the specified stream. Minimize p = d(Zₕ(b′,t),v) for v ∈ V, b′ any reduct of b, t any term convertible to c. Use closed t. Append the comparison from v to Jₛ(y), cut and read as in §3. At cost ≤ p+k−h−1 we have a comparison from another probe of this form (since σ(t′) = c) to y or to a literal print. The latter is impossible in the second case since the probe represents y. In the first case the right print factors through a literal payload. Indeed before reaching that payload, the pending last operand is a selector or one of the remaining triple suffixes, including R(M). None is convertible to the two-binder c. Thus the recovered payload is in V and p ≤ p+k−h−1 in either case. This proves h+1 ≤ k, as required. No algorithm deciding membership in V is assumed.

### A concrete delayed assignment test

One can make a closed r z that enumerates proposed fixed solutions U of Aᵣ with their finite proofs, including nonnormal terms. The code is obtained by program recursion on the syntax of r as in §2. Each stage tests just a finite candidate by a bounded computation. Let D₀ be a canonical fixed point of Aᵣ. At stage i with a valid proof, emit a pair whose two entries return

    U(σ z),     D₀(σ z)

after checking mᵢ successive Scott constructors on z, for any total computable schedule of finite mᵢ. At zero remaining tests use the payload itself. At a positive test use z Ω (λp.…), continuing with p. Dummy stages print Ω in both places. The stream constructor passes the next stage as the tail independently of the gate. The mᵢ checks succeed on t_{mᵢ} openly and on c. At a success the pair link gives U t_{mᵢ} = D₀ t_{mᵢ} by fixedness, so §1 gives U = D₀. In particular an unfiltered enumeration has exactly one fixed class.

For a protected fixed P, coverage of every other class in this manner would give count at most two. A literal stop on finding a proof of P = D₀, using R(Ω) for the remaining tail, gives infinitely many classes whenever that stop occurs, by the first case above. If P stays distinct and all other classes are covered, the count is exactly two. These last premises remain unproved for a common effective protection rule. Delaying all assignments without changing the selection does not protect P. Merely making the check of mᵢ constructors expensive has no effect on the backwards propagation.

## 6. The exact cost of choosing two

Consider the following task on codes. On every closed operator with infinitely many fixed classes return a finite list of codes containing two inequivalent closed fixed points. Extra guesses are allowed. One can also require that a certified first answer be supplied with the input. No compatibility on different spellings is imposed.

**Any oracle solving this task computes the halting problem and the halting problem suffices.** In the lower bound it suffices to handle the following single effective family of Aᵣ. One may even be given the index of the family member. For the upper bound, on a promise of at least n distinct classes for given positive n, one can return n distinct certified answers. Enumerate finite proofs of closed fixedness, using the halting problem to reject a candidate equal to a previous one by a β proof. Exhaustiveness of enumeration gives termination.

For the lower bound fix a computable coding of all finite λ-terms. Given a machine e let r z produce stream triples as follows. At stage i starting at 0, if e has not halted by i steps, print the pair (Ω,Ω) and continue at i+1. If it has first halted at t, append one triple for each closed syntax U of code at most t, with pair

    (I, U(σ z)).

Then use R(Ω) as the remaining tail. This is a uniform closed λ-program in the machine index. Each continuing stage uses a bounded computation on numerals to determine the next cell. The finite block uses a syntactic closure test and a decoder on the finitely many codes. Its tail is literally R(Ω) up to β, which is more than pointwise correctness at each projection. In the nonhalting case only the individual projections need to compute. No test attempts to recognize nontermination.

In either case Aᵣ has infinite count by §5. In the halting case the finite block specializes at c and supplies the finite prefix there. In the nonhalting case Ω cannot be fixed since J exposes a binder. Supply for example Θ Aᵣ if a certified first fixed point is required, with Θ any explicit fixed-point combinator.

If e halts at t, **all fixed solutions of code ≤ t coincide**. For such a U, the link at the free clock gives

    U = λz.J_{r z}(U(σ z)) = λz.J_{r z}(I).

In particular I need not be fixed. Therefore the maximum code in any successful list must be greater than t. Run e up to that maximum. This decides halting with one call. The construction uses the free clock in the data of the finite block. Making the block independent of z would only compare specializations and would invalidate this proof.

One tempting finite list for a literal b = Bᵥ is Y₀ b, Y₄ b and Y₈ b. When v is H-fixed, (2) separates Y₀ b from Y₄ b provided Y₀ b differs from v. If they coincide, (1) at y = N₀ N₀ b need not have small cost because the printed v on the left may have to be converted to y. Thus no such three-element bound follows merely from (2). Indeed §2 supplies a v fixed by H where all three choices give v.

An arbitrary supplied **distinct pair** changes the task. The preceding reduction gives no third answer and no lower bound for that version. Returning a distinct pair for these operators already bounds the running time used in the reduction. The next question is whether on the promise of a distinct pair a single computable procedure can always find a further class, or a finite list guaranteed to contain one, and where a finite count could defeat such a procedure.

[Selection discussion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7839695481) · [Checks and limitations](../reviews/open-clocks.md)

## 7. Cost without any clock

Here is a smaller example for the high cost in the diagonal equation. There is no index and only one repeated pair. Use different normal generators with explicit parameters.

    f = λp q a u v y s.p p q a u v (a u) ((p p q a u v y (q p q a u v)) s)
    g = λp q a u v.(p p q a u v (a v) (q p q a u v)) (q p q a u v)
    L(u,v;x) = λa.f f g a u v (a x) (g f g a u v)
    T(y) = L(y,y;y).

The front and back blocks now take seven and five steps. The same link gives L(u,v;u) = L(u,v;v). The finished reading 2 holds with right alternatives the literal x,u,v. Indeed the root arity is now seven, the old wrapper and tail are still the last two arguments, and opening the last binder still gives a front step with a free tail. A back meeting a child application must finish the five-step block. Copies of u and v may reduce independently. There is no projection to decode.

Use a new normal half, writing Iʰ in a spine for h separate arguments.

    Mₕ = λs₁ … sₕ p q u v d a.p p q a u v
                             (a (d Iʰ p q u v d)) (q p q a u v)
    Wₕ(u,v) = Mₕ Iʰ f g u v Mₕ.

In h+5 head steps Wₕ(u,v) gives L(u,v;Wₕ(u,v)). Solve simultaneously u = Wₕ(u,v), v = W₀(u,v). The link gives u = v, say w. Thus w = T(w) and both Wₕ(w,w) and W₀(w,w) equal w.

**For every y = w we have d(y,T(y)) ≥ h+5.** Minimize p = d(Wₕ(u′,v′),y) over reducts u′,v′ of y. Append the comparison to T(y) at cost k. To reach a binder the h+5 old applications on the spine must all be consumed in separate rounds. Internal work below their binders is allowed. The last operand Mₕ is normal. Just before supplying it, the operator is an abstraction, and by exact factorization its body is a reduct of

    L(u′,v′; d Iʰ f g u′ v′ d)

with d free. This includes any parallel work in the body in the very round of supply. Indeed to reach that abstraction the operator's head prefix consumes precisely the earlier operands. Continue the open body to a finished forest by cofinality and then specialize d to Mₕ. The old field has only reduced within u′ and v′ because d was neutral. By substitution this is a free advance from the result of the last supply. The field now carries Wₕ(u″,v″) for further reducts of y. Reading against T(y) yields only y, giving p ≤ p+k−h−5 as claimed.

In the frozen operator x ↦ L(y,y;x) there is a spelling W₀(y,y) of w with directed cost at most five to its inlined equation. Changing the **parameters too** when changing that spelling would lose this estimate.

For scale one can obtain d(u,T(u)) ≤ h+29 for a specific spelling. Use P,Q the two pair selectors,

    E = λr s.s (Wₕ(r r P,r r Q)) (W₀(r r P,r r Q)),
    u = E E P,          v = E E Q.

Each selects its W in four steps. To compare v to u expand each to L with old input its W. Expand the front on the v side and the back on the u side, and reduce the compared new u and v to their respective W's. This costs at most 4+5+7+4 = 20 on the v side. Now expand u in 4+h+5 steps. Compare to T(u), advancing the right old u to Wₕ(u,v) and using those 20 rounds in parallel at the left copies of v. This upper bound and the lower bound concern genuine β joins, including arbitrary reductions inside the copied data.

## Resumption

Freeze the delayed single stream after the rotation, unfiltered coverage, stopped coverage, frozen-parameter, finite simultaneous and arbitrary code tests. They expose a difficulty with effective choice even at infinite count, and supply no protection rule. To resume the original count, start with two arbitrary distinct fixed inputs already supplied. An escape argument should use their distinctness essentially. Test it on operators whose fixed classes have a computable invariant with different values, where a single total λ-family cannot connect the two inputs. A finite list of new fixed answers guaranteed to escape **any supplied finite exhaustive list of size at least two** would suffice to exclude every finite count above one.
