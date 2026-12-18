# Escaping a supplied tuple of fixed points

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839841772) · [Product](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839946636) · [One sequence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840023965) · [Extra equations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840056880) · [Review](../reviews/tuple-escape.md)

Take any closed F, with n ≥ 1 pairwise inequivalent closed answers x₁,…,xₙ satisfying F xᵢ = xᵢ. Count all finite closed terms modulo pure β, including divergent terms. An escape is a further fixed class. We allow an algorithm to return any **finished finite list** containing an escape. It may read all the syntax and fixedness proofs and make arbitrarily many wrong guesses. A uniform algorithm for n ≥ 2 would rule out all finite counts above one. What if it only has to work on operators with infinitely many fixed classes?

* **That promise makes no difference to the existence of a uniform computable algorithm**, even if one asks for a fixed n and even on a particular family of products (§2).
* For the given table consider one computable sequence of such infinite examples. If the table misses a fixed class, escape is computable throughout the sequence. If the table exhausts, every computable attempt eventually fails everywhere. An oracle uniformly succeeding on even an infinite domain, with no errors there, computes the halting problem. Section 3 includes arbitrary computable randomization.
* Under exhaustion, one auxiliary theory can give **all sufficiently late examples** exactly n fixed classes at once. It can respect any specified computably enumerable set of constraints true in β and agree with β on any prescribed finite fragment. There is an effective bound on how late one must start, even for a computably growing fragment. Conversely the possibility of such finite-fragment agreement forces exhaustion (§5). One must count even the **new** solutions in the theory here.

Section 4 gives an unconditional construction of proper extensions agreeing with β on large finite fragments. Section 6 distinguishes computably enumerable extensions from the stronger diagrams required in §5. All claims below are ordinary mathematical arguments with separate focused checks. **TLCA 25 remains open.**

## 1. An infinite second coordinate with finitely many active instructions

We use [Open clocks §§1, 3, 5](open-clocks.md#5-a-stop-at-the-closed-counter) with a weaker stopping requirement. There σ(z) = λb c.c z. For a stream index r z the list J has the link law

    J_{r z}((r z)ⱼ K₀) = J_{r z}((r z)ⱼ K₁)

for the two projections of each cell, after j tail projections. This holds with z free. Take

    A X = λz.J_{r z}(X(σ z)),             d = Θ A,

with Θ a fixed-point combinator satisfying its equation at a free operator. Let a computable process announce finite sets of closed syntax at a finite number of events, with arbitrary waiting times. No effective last event or test for its arrival is assumed. At each event, for every announced U, print the pair

    (I, U(σ z)).

Also print this pair for U = d. Use junk pairs (Ω,Ω) otherwise, with Ω the self-application of λx.x x. Thus **every announced fixed answer equals d**. Indeed at such a U the displayed link gives U = λz.J_{r z}(I), and the same holds for d. The claim does not use I fixed. It holds for instructions emitted at different events as well.

The stream is a closed λ-program abstracting z. Each stage does a bounded part of a simulation and emits a finite block followed by the stream for the next stage. Insert at least one junk cell per stage. Decoding terms from syntax and obtaining the program's own index use [ordinary program recursion](open-clocks.md#what-needs-invariance). In particular d is computed from the code for this very A, before executing the simulation. All the intended projection equations follow by finite computation. The same method handles procedures whose written inputs include the operator, the designated fixed solutions and the proofs. A process that knows a program index can construct such finite text without waiting for that program.

**Infinitude.** Let c be a closed fixed point of σ. With s literally r c, only finitely many raw projections sⱼ Kᵢ, i = 0,1, can be fixed by x ↦ Jₛ(x), since junk has no abstraction reduct. For a proposed value y = Yₕ A c in the notation of Open clocks, let V consist of y and **all literal raw projections equal to y**. It is finite. Every shifted probe Zₕ(b′,t) with A →* b′ and t = c represents y. Minimize its directed cost to an element of V. Append the comparison to Jₛ(y), of cost bounded by

    max { d(v,Jₛ(y)) | v ∈ V }.

Here d with two arguments means directed cost. The cut of §3 there spends at least h+1 rounds. Reading the old field gives another probe against y or a literal raw projection, still representing y. Thus the minimum forces h+1 at most the displayed bound. Every y occurs only finitely often, so A has infinitely many fixed classes. This version does not require a β-equation folding the idle tail to a particular constant stream, nor any bound on the cost of computing one of the nonjunk projections.

## 2. The product and the promise

Use Church pairs ⟨x,y⟩ = λp.p x y and their two projections π₁,π₂. For A as above put

    G t = ⟨F(π₁ t), A(π₂ t)⟩,               aᵢ = ⟨xᵢ,d⟩.

The named points are fixed and distinct. In β and in every applicative congruence containing β the solutions are exactly the pairs of solutions of the factors. Indeed G t = t itself makes t a pair. By projecting one gets F(π₁ t) = π₁ t, A(π₂ t) = π₂ t and hence t = ⟨π₁ t,π₂ t⟩. Conversely these three conditions suffice. This uses no η or general pairing identity. In β the count is infinite even with the first coordinate held at x₁. For every finite list of guesses w, announce their **literal projections** π₂ w in §1. Then any listed escape at G must project to an escape at F.

Suppose a partial computable procedure always gives a successful list from a tuple as specified at the start, provided the operator is known to have infinite count. It suffices that it work at all the products just described. Use one program e with at most one event. By program recursion let it run the procedure on this very product with the displayed tuple. On termination announce all the second projections of the guesses. Whether it terminates or not, §1 applies. Thus the promise forces termination. The **first** projections give the required finite list at F. Conversely a procedure for arbitrary operators works on those with infinite count. The argument works also for one answer with no wrong guesses allowed, or a computable bound on the number of guesses.

The procedure on products may even be given the original table and its proofs and the index governing the second factor. This observation is about one procedure on **all** input tables. With just one supplied point this is impossible already by [A048](../research/approaches/A048.md), or by applying the argument to a singleton. A proof for n ≥ 2 must use the extra promise of actual distinctness. The [negative result for fixed expressions](uniform-tuples.md) does not cover algorithms inspecting syntax.

## 3. One sequence for all procedures

Take a fixed numbering of programs by natural numbers, allowing effective insertion of parameters. An output that is not in the required format can be replaced by an empty list. Use an effective coding of all closed terms by natural numbers and one of machines running on empty input. At row k ≥ 1 use the following process for §1.

* Simulate each machine of index ≤ k. When it halts in t steps announce all closed terms of code ≤ t.
* Also simulate every program of index ≤ k on every pair (k,N) with 1 ≤ N ≤ k. On each first completed output read a finite list of child program indices. Run each such child independently, once, with k available. Upon its first completed output, interpreted as a number B, announce every closed term of code ≤ B.

No child starts further children under this rule. It may do arbitrary partial computation in producing B. Use dovetailing. Even an enormous finite announcement can be serialized. There are only finitely many announcements in each row. The family Aₖ and the corresponding dₖ are independent of the base F, its table and the searches we are about to perform.

**Finite menus.** If program p on k produces a finite menu of partial computations each trying to return a finite list of terms, compile it to ignore N and output a list of children instead. Each child runs one computation and on success returns the maximum code, taking zero for an empty list. Thus for every k at least the compiled index, **every fixed Aₖ answer in every completed list equals dₖ**. The index is an effective cutoff. Divergence of one calculation places no condition on the others. One may take p partial, requiring this conclusion when its menu is produced. Notice that there is no computable uniform bound on the work required of a child. This removes the fixed-expression restriction in [the earlier comparison across coordinates](fixed-portfolios.md#6-exact-counts-in-a-computable-sequence).

Let Gₖ and aᵢₖ be the product and tuple of §2, and fix the original table. If there is an omitted fixed y, the pairs ⟨y,dₖ⟩ give a computable escape at every k. This is an existence assertion with y hardwired.

If the table exhausts, every partial computable attempt at a list fails at every sufficiently large k. Apply the menu property to the second projections. Even if an oracle need only return correct lists on some infinite domain, being undefined elsewhere, it computes the halting problem. Given e, find any completed list at k ≥ e by dovetailing. If e halts, its time is strictly less than the maximum code of the second projections. Otherwise all the fixed second projections in that list would have been announced. Bounded simulation therefore decides halting. Conversely the halting problem suffices to give single escapes everywhere, by testing equality to the finitely many anchors while enumerating fixed proofs.

### Random guesses and unfinished lists

Let a partial randomized program using fair bits try to give a list on k. Let m(k) be **any** partial computable positive integer. For all sufficiently large k at which m(k) is defined, if the table exhausts, the probability of success is at most 1/m(k).

After computing m = m(k), produce m children for j = 0,…,m−1. Search separately for a finite simulation with probability greater than j/m of completed lists with all projected codes at most some finite B. Use the second projections. The search only requires finitely many halting computations on disjoint bit cylinders. Return such a B on success. For any triggered child every output it counted fails. Write q for the total probability of termination. If q > 0 the greatest j with j/m < q triggers since the finite simulation masses approximate q from below. Thus the success mass is at most q−j/m ≤ 1/m. For q = 0 the conclusion is immediate. The cutoff depends on the codes of the randomized procedure, the table and m, independent of their runtimes. With m(k) = 2ᵏ even the sum of all success probabilities is finite.

An unannounced last answer is different. On any infinite instance enumerate fixed proofs and emit the first candidate. Wait for a match to any anchor before proceeding to the next candidate. The output stream is finite and contains an escape since otherwise the enumeration reaches each candidate. There is no certificate of completion. The finite menus above require a completed list. Sampling arbitrarily many finite initial segments in separate unfinished searches does not supply that certificate.

## 4. Proper theories whose finite proofs are hard to distinguish from β

A theory here is an equivalence relation on closed terms, containing β and compatible with application on both sides. This gives closed contexts with binders by abstraction. A diagram records a true or false bit for each ground equation. Conditions on diagrams are lists of finite propositional formulas in those bits. They include the theory axioms and consistency, expressed by distinguishing the two Church projections. A diagram is proper if it strictly enlarges β and stays consistent. Computably enumerable is abbreviated c.e.

Fix any c.e. set of ground Horn rules with finitely many equations as premises and one equation as conclusion. Require that they are sound for β. Include ordinary equational reasoning and β steps. For N ≥ 1 let L_N be the least theory generated under these rules by the extra equations

    u = dₖ      for every k ≥ N and every **β proof** of Aₖ u = u.      (1)

Here the proof in β controls issuance. The equations (1) are themselves extra. The L_N are uniformly c.e. by finite proofs, and L_{N+1} is contained in L_N. The following assertions require **no assumption** about finite counts.

1. For every computably given finite menu M(N) of equations, L_N agrees with β on the entire menu for all sufficiently large N. The cutoff is computable from the programs for the menu and the rules. Consequently L_N is proper for all sufficiently large N and the intersection over any unbounded set of indices is exactly β.
2. Even a partial computable procedure choosing finite lists of L_N proofs, with no bound on their endpoints, gets only β-true conclusions for all sufficiently large N where it finishes. This holds also for lists of proofs selected by any member of a computable finite menu of partial searches.

For 2 use the program at k of §3. On (k,N) run the menu computation on N, making a child for each indicated search. Recompute **the same** deterministic search on N, independently of k, checking its finite proofs. On success announce at row k all the premises u from uses of (1) at this particular k. Thus for every N beyond the compiled program index each instance of (1) in that proof list already holds in β. Indeed its row is at least N and so its child runs there. All other rules are sound. This proves 2 even if some menus themselves are never produced. For 1 take a separate proof search for each equation in the menu. The two Church projections differ in β, hence consistency for large N. Infinitude at A_N supplies a false added equation for every N. Any one atom is a possible constant menu, proving the intersection assertion.

The argument controls sets of arbitrarily many equations at once, for example every pair of closed terms up to an arbitrary total computable size bound in N. It does not allow a single fixed N to handle all such bounds. Even the index of **one** exceptional proof may depend on N in a way no partial computable choice succeeds in tracking infinitely often. One cannot use a proof search for some false conclusion as if falsity were enumerable.

## 5. Counting even the new fixed points

Now require one theory T with the following laws for every k ≥ N. All implications are ground instances in T, including every closed spelling.

    Aₖ u = u    implies    u = dₖ,                                      (2)
    Gₖ w = w    implies    w = a₁ₖ or … or w = aₙₖ.                     (3)

Require the xᵢ to remain distinct. The product argument in §2 then makes the Gₖ counts exactly n and the Aₖ counts one. Either (2) and coverage at F, or just (3) at a row, gives both laws at that row. Indeed pair any Aₖ-fixed point with x₁ and pair any F-fixed point with dₖ. The restrictions in T can be stronger than mere (1) because T may supply additional fixedness proofs.

**Characterization.** The original table exhausts in β if and only if the following holds.

> For any uniformly c.e. additional propositional constraints C(N) true in β, and any computable finite menu M(N) of ground equations, at every sufficiently large N there is a proper theory T satisfying C(N), (2), (3) and distinctness, with the **actual β truth values** on M(N).

In the forward direction one can compute a sufficient cutoff from the table and the programs. It suffices in the reverse direction to have arbitrarily large N for one empty C and M(N) the first N equations in a fixed effective enumeration. Indeed any further β-fixed y of F stays fixed in T. Projection of (3) gives y = xᵢ in T for some i. The first N equations eventually test all n possibilities, impossible if y is an escape.

**Proof of the forward direction.** For each N and each assignment of bits to M(N), enumerate the requirements, including the bits as literals and the ordinary theory axioms. Search deterministically for a finite propositional contradiction. The absence of a diagram is detected in finite time by compactness. Directly, if no finite subset fails, the tree of finite bit strings avoiding every violation so far on defined bits is infinite and finitely branching, so it has a path.

For each k use §3 on (k,N) with one child per assignment. Each child runs the stated search, taking the **same first** finite contradiction regardless of k and without testing whether the assignment is correct. It returns a bound covering at row k

* every u tested in an instance of (2) in that contradiction,
* every π₂ w for an instance of (3) at that row.

All candidate instructions are computable from k,N and finite text. Use the compiled program index as cutoff, increased to at least one. At any N at or above that cutoff consider the correct assignment. If a contradiction was found, every k occurring in its instances of (2) and (3) is at least N. So its child ran in the corresponding row. Every one of those instances of (2) is true in β since if the premise holds the announced answer must be dₖ. The same applies to the second projection in (3). If the premise of (3) holds in β its first projection is genuinely F-fixed, so the assumed exhaustion makes the consequent true in β. Hence the **whole finite contradiction** is satisfied in β, which is impossible. This proves existence. Infinitude in §1 and (2) force properness.

No assignment is being computed by testing β in this construction. The finite list of children covers the correct one. The finite menu may grow as fast as any computable function of N. Its agreement applies to M(N) alone, even though the fixed-count requirements extend over a whole infinite tail.

### A useful relative form

For each N let there instead be a computable finite list of c.e. constraint systems involving the bits of a distinguished diagram and arbitrarily many other diagrams. Allow constraints which are false on the all-β assignment. For every sufficiently large N, **each** system having a witness with distinguished diagram β still has a witness on imposing (2),(3) for k ≥ N on that diagram. Include the requirement that it be a theory with the designated distinctions. Use a separate contradiction search for each system, and in a finite contradiction keep the other diagrams at the original witness. The new instances hold in β just as before. This also applies to systems produced by a partial computation at N whenever it finishes.

## 6. What can be enumerated?

Take n ≥ 2. Include in C the following β-valid rules, adapting [the race of Relative contraction §2](relative-contraction.md#2-forcing-binary-choices). Let φⱼ be a standard acceptable enumeration of partial programs. For any two terms p,q and index j form a closed waiting name rⱼ(p,q) racing

* a β proof of p = q, returning x₁,
* a computation φⱼ(j) with output b in {0,1}, returning x_{b+1}.

Use a deterministic tie rule. Require the implication

    p = q    implies    F rⱼ(p,q) = rⱼ(p,q).                           (4)

The name is computed from the literal terms. If p = q in β the race terminates with a genuine fixed point, whoever wins. This is why (4) is a permitted rule.

A binary diagonally noncomputable function is a bit-valued function g with g(j) ≠ φⱼ(j) whenever the latter is defined. At each single sufficiently large N under exhaustion, even with M(N) prescribed correctly, **an oracle can enumerate the true equations of some admissible diagram exactly when it computes such a g**. The sufficiency even gives a decision procedure relative to that oracle.

* For necessity fix any one equation p = q in the theory false in β, using properness. Hardwire its text. By (4) and the projection of (3), every rⱼ(p,q) is equal in the theory to one of x₁,…,xₙ. Find that answer by enumeration. Output 1 at x₁ and 0 otherwise. On convergent diagonal bits the second event wins in β, so the output differs. No program can achieve this without an oracle, by applying its own index.
* For sufficiency take the nonempty effective compact class of diagrams of §5. At this fixed N the correct finite table can be hardwired. At any live tree node compute the index of a program ignoring its argument and searching for a child with a finite level having no extensions. It returns that child's bit if found. The value of g at this index chooses a live child. Repeat. This computes the entire diagram. With no truth tables imposed the same construction works uniformly on a tail by using the effective cutoff.

In particular fix the Horn laws of §4 including (4). For all late N the c.e. theory L_N there has **infinitely many F-fixed classes**, even with no exhaustion assumption. For a contradiction assume it had a finite list of representatives. Include x₁,x₂ as the first two, distinct at late N by §4. The necessity proof applies with this list in place of x₁,…,xₙ. In fact any two distinct fixed L_N classes can be used as race outcomes if one includes the variant of (4) conditioned also on their fixedness. These extra rules are uniformly β-valid.

Under β-exhaustion the intersection of all the diagrams in §5 with (4), for a fixed large N and the correct finite fragment, is c.e. by finite propositional entailment. It contains (1), preserves the anchors and satisfies (4), so the same argument gives infinitely many F-fixed classes. Thus **the intersection loses coverage**, although every participating theory has exactly n F-fixed classes. The Horn laws survive intersection. For example a new fixed race term can have different anchors in different diagrams.

### Uniform decisions

For M(N) the first N equations, a single oracle deciding the diagrams uniformly on even an unbounded computably accessible set of N decides β. The same holds if the set is the infinite domain of an oracle procedure returning indices of total oracle decision procedures. Find a large enough successful N by dovetailing. Even uniform enumeration of the **false** equations suffices, since the union of these enumerations gives the complement of β on a full tail. The degree is exactly that of the halting problem. β is c.e., and equality to I of a computation returning I on halting and running forever in head position otherwise decides halting. Conversely a halting oracle computes the finite tables and a binary diagonally noncomputable function, so suffices by the preceding construction.

## 7. One descending sequence and the information in a positive listing

There is a further distinction between deciding all equations and only listing the true ones. Under exhaustion, for any one fixed uniformly c.e. family C of β-valid extra conditions including (4), with n ≥ 2, there is a descending chain T_N satisfying §5 on a whole tail N ≥ N₀, **agreeing on the first N equations**, such that one oracle not computing the halting problem can enumerate all its true equations uniformly. The intersection is β. By §6 this oracle must still compute a binary diagonally noncomputable function.

Here are the details, since choosing the theories separately at each N does not give this conclusion. Use a fixed computable enumeration of ground equations. Let K be the halting set. Work with the positive set S of pairs (N, equation number) true in T_N, taking the rows below N₀ equal to β and imposing descent only from N₀ onwards. A positive enumeration procedure Ψ gives a c.e. set of pairs (finite set of positions, number). It outputs the number whenever all positions of that finite set lie in S. We construct S with

    Ψ(S) ≠ complement of K        for every such Ψ.                      (5)

A ban forbids every pattern in some c.e. family of finite sets of positive positions. At cutoff L ≥ N₀ require the laws of §5, including (4), and the correct first N bits in each row N₀ ≤ N < L. Require descent among these rows. Fill all remaining rows by β for now. For a finite list Q of bans on the entire array call this condition P(L,Q), including satisfaction of the bans. With the finite truth data hardwired this is an effective compact condition on the rows in the interval. A ban mentioning positions outside it only takes effect upon seeing β proofs at all such positions.

**Advancing a cutoff.** We describe below a single effective bound N₀. Subject to the finite parameter allowances there, nonemptiness of P(L,Q) implies nonemptiness of P(L+1,Q). At the new row L take the distinguished diagram of the relative form of §5. Impose all its β-true requirements, including the correct first L bits, and its containment in the preceding diagram when required. Impose the previous requirements and the bans with future rows above L still filled by β. This system has a witness with row L equal to β by P(L,Q). Hence one can add (2),(3) there for **every** k ≥ L. This proves the advance. In particular there is a descending chain just by starting with no bans and using compactness.

**A new ban.** At stage e for the eth procedure Ψ wait in the construction until L is at least e, the length of the old list Q and every index of a ban in it, advancing as necessary. Use the program recursion theorem to obtain an index b whose machine halts if the class P(L,Q) is covered by evidence of b ∈ Ψ(S), with the future still β. This index is computable from e, N₀, L, Q and the finite truth data. Indeed add to the compact condition the ban on all positive patterns witnessing b in that enumeration. The machine searches for a finite contradiction. This search is c.e., including on positions in the future, exactly as above.

If b halts, every permitted past has this positive evidence. It persists when the later β rows are replaced by theories extending β. Keep Q. If b fails to halt, append the new ban. The condition at L remains nonempty. This is a mathematical choice, with no decision of halting promised. In either case (5) at e is secured. Advance at least once and repeat.

**One bound throughout.** At an advance from cutoff m, use in the relative form of §5 a single computable finite menu. Include every proposed start N₀ ≤ m, every assignment for the finite tables through m, and every ban list of length and indices at most m. For each also allow one further ban generated by the preceding index construction using a stage e ≤ m, an earlier or current cutoff L ≤ m, the old list and the indicated truth bits up to L. These parameters give a finite menu even though the new ban index itself can be much larger than m. No search need finish to write down the index. This is sufficient during successive advances until the current cutoff bounds the enlarged list, at which time the next stage may begin. Choose the actual N₀ at least the effective cutoff of this **one** menu. The first empty interval with no bans is nonempty. For any finite portion of the final requirements take the construction far enough to include its rows and bans. Nonemptiness then gives finite satisfiability, hence compactness gives the desired S. Positive evidence secured in the halting case persists because restricting a final solution to such a past and filling the future by β can only remove positive entries. It cannot create a violation of an old ban.

**Obtaining an oracle.** Build a sequence listing S, using finite initial segments. At a given segment and a proposed Turing procedure on such a sequence, extend to a finite computation giving a wrong answer about K if possible. Otherwise if some input has no halting computation on any allowed extension, divergence is already forced there. If neither case applies, a finite extension giving answer 0 exists exactly on the complement of K. Enumerate the finite computations, requiring the finitely many extra sequence entries used to belong to S. With the current initial segment hardwired, this is a positive enumeration procedure contradicting (5). Thus each Turing procedure can be defeated. Interleave these requirements with listing the elements of S. The resulting sequence, coded as an oracle by its graph, enumerates S and fails to compute K. This is an existence proof, with no uniform bit decision implicit in the enumeration.

## 8. Resumption and limit

The first test used a self-referential row. Finite menus, randomized searches, finitary proof rules, Boolean choices and descending approximations then tested possible ways to find the missing class. Freeze this selection route. Section 5 makes a precise target for a contradiction. For every table of size at least two, find a uniform set of β-valid constraints and finite menus for which the required tail theories fail at unbounded cutoffs. A single genuine extra fixed answer would suffice, though the constraints do not require one to be supplied explicitly.

The new classes in the common equations of §6 do not by themselves yield that contradiction. At any fixed late N there must be an added equation which is false in β, but §4 prevents locating one by a uniform effective proof search on arbitrarily large N. Nor can we simply pass from a theory to a closed representative in β. The [representative problem](quotient-representatives.md) imposes additional conditions. For a different attack, use the distinct fixed proofs themselves to try to produce an ordinary solution whose equality to each supplied answer would force a visible conflict in pure β. Tests depending only on a fixed finite family of uniform expressions must confront [the portfolio examples](fixed-portfolios.md).
