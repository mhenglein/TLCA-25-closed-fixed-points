# Can the spelling of a fixed point supply an escape?

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757849422) · [Ranges](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757907770) · [First example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7757960798) · [Equal traces](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758058236) · [Oracles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758125541) · [Checks](../reviews/diagonal-ranges.md)

Use finite untyped terms modulo β alone. Write S(F) for all closed fixed classes of a closed term F. A program can use an actual finite spelling of its input X, including redexes. An argument y to a closed term acts by ordinary application.

* Allowing the spelling in a proposed diagonal test gives exactly the [A112](joint-transversals.md#1-from-rows-to-individual-inputs) condition. Equivalently no computably enumerable (c.e.) union of orbits missing all fixed points meets every range in the test.
* Such a union really can block **every pair in a computable infinite list of different fixed classes of one operator**. Even identical push, pop and lookup traces need not put two points on the same side of this obstruction. We give a stronger comparison forced on finite lists in the unsolvable case.
* When only an escape from X is required, there is an exact computability barrier. Every operator has a lift preserving all periods and with a test recognizing every fixed input. On each fixed input cofinitely many classes escape, every attempted output returns there in one step, and choosing an escape requires exactly the ability to compute a diagonally noncomputable function.

These are ordinary proofs. We do not have a blocking set for all unequal fixed pairs of an operator with more than one fixed class. The [original count](../research/problem.md) is open.

## 1. What an effective choice of a range would give

Let D be a c.e. relation between distinct members of S(F). All named sets and relations on classes are taken on syntax and saturated under β. Say H qualifies when H takes two closed arguments to a pair in D. Consider these requirements.

1. For every closed Z some qualifying closed H has H Z in S(F).
2. From each written closed X one can compute a closed V_X such that **any** hit X = V_X y forces X in S(F). For X in S(F) the program V_X qualifies.
3. Every c.e. W disjoint from S(F) misses the entire range of some qualifying H.
4. The same as 3 just for W with t ∈ W iff F t ∈ W.

**Equivalence.** Use the [totalizer and recursion theorem](../research/approaches/A019.md#a-general-waiting-argument). A waiting term can use its own literal syntax and will be convertible to the term returned if its search succeeds. No conclusion is drawn from nontermination.

From 1, for given X make Z wait first for a witness H to 1 at Z. Search simultaneously for the two alternative arguments, their certificates and fixedness of H Z. This first search always terminates. Then wait for a y with H y = X and return y on success. Take V_X to be that first H. Any hit, even if the witness y differs from the one found, forces X = H Z. The chosen program qualifies even off the promise.

From 2 make a term X returning V_X Z for any given Z. The return always occurs. Thus X is fixed and H = V_X works in 1. From 1 get 3 by the first waiting argument, now searching in the second stage for y with H y in W. Success is impossible. Clearly 3 implies 4. Finally if 1 fails at Z take

    W = { t | Fⁱ t = Fʲ(H Z) for some i,j ≥ 0 and qualifying H }.

This c.e. set is invariant as in 4, by advancing both sides once as necessary. It hits every qualifying range. If t in it were fixed, postcomposing H by Fʲ would preserve the two alternatives and give a witness at Z. This proves the equivalence.

If there is an exact finite list of at least two fixed classes, one may take D to contain all distinct pairs. Then 1 is impossible. Make Z run the first search, compute the label of H Z by searching for equality with a listed representative, and return an argument giving a different listed label. More generally 2 with qualification replaced by a partial computable choice of y such that V_X y ≠ X on fixed inputs alone is already impossible. Obtain X = V_X Z with the waiting program for Z knowing the written X by simultaneous self-reference. It must be fixed. Now return the chosen y for X. This last argument does not use finiteness.

## 2. What can be changed without being visited?

Use the [unshared weak head machine](pointed-tests.md#1-the-cost-of-an-observation) on closed terms. It pushes closures at applications, pops at binders and follows an environment pointer at each variable lookup. Each visit has a position in the initial syntax, even when a closure is used more than once. For the first test stop on displaying an unapplied binder. Keep **all** visits on an infinite run. Prune the initial syntax by replacing every maximal subterm whose root is never visited by a hole. Use de Bruijn indices, so the remaining variables still identify their binders.

Say two terms agree if they have reducts with identical prunings. No decision of nonvisitation is assumed.

**Matching step.** With equal prunings a forward contraction on one side can be matched on the other, possibly by doing nothing, to retain equal prunings. Indeed the traces in the common visible syntax are identical, by running with a fresh name in each hole. A step at a position not visited makes no change to the trace or pruning. For a visited application that is a redex the immediate dispatch of its binder is visited too. Contract at this same site in both terms. Use the [local replay](diagonal-choices.md#4-from-a-fixedness-proof-to-linear-equations) of a contraction. It deletes the push and pop at the redex and the lookups of the contracted variable. A lookup leads to the corresponding copy of the operand. Every retained visit comes from a visit in the old trace. Thus no copy of a pruned hole is entered in either replay, including holes under the binder. The exterior terms after the step agree outside these holes, and the new visits again coincide there. This proof allows different copies of an argument to have different sets of visited positions.

Consequently agreement is an equivalence containing β. For transitivity join the two reducts of the middle representative and match both further paths. More generally given finitely many terms each agreeing with a single term, there are simultaneous reducts with one pruning. Join the new comparison to the existing one on that single term, then advance the other paths by the matching step.

**Stronger version.** One can instead take the union of visits after all finite choices of entering a displayed binder with a fresh name, entering an argument at a rigid head, or entering the operand of a permanent push (never popped). Begin each descent on the closure with an empty stack. Matching still works. The deleted push is immediately popped. The other permanent pushes correspond in order and their stored closures replay under the same contraction. Use induction on descents as in the [comparison of computations](divergent-cost.md#1-the-machine-and-its-observations).

Suppose F has only finitely many fixed classes and even one unsolvable fixed point, meaning one with no head normal form. By the [hidden demand result](hidden-demand.md#5-one-depth-for-a-tree-with-applications) there is a single b such that for n ≥ b, all closed H and fresh z no such path from H(Fⁿ z) ever reaches head z. Hence H(Fⁿ t) have **literally the same stronger pruning** for all closed t. Each first entry into an inserted t would dispatch the corresponding free z in the open computation. No permanent operand changes status, by that same result. In particular, for any finite list of spellings of elements of the image of Fᵇ, applying H and then reducing each gives one simultaneous pruning. This includes arbitrary periodic classes. For any two periodic points with one unsolvable fixed point present, failure of agreement even for one H therefore proves infinitely many fixed classes. Failure need not be searchable.

## 3. A single operator, even with identical traces

Let I = λx.x and Ω = (λx.x x)(λx.x x). Fix **any** closed U, and set G = λx.x U. For each permutation p of 1,…,r with any r ≥ 0 put

    Bₚ(v) = a_{p(1)} (… (a_{p(r)} v) …)
    Dₚ    = λd a₁ … aᵣ.Bₚ(d d a₁ … aᵣ) U
    Xₚ    = Dₚ Dₚ I … I                                  (r copies of I).

Bₚ(v) means v at r = 0. The last argument U is **outside** Bₚ. Each Xₚ reduces to Xₚ U. The main head run leaves another permanent U at every turn, never exposing a binder at empty stack. Thus these are zeros. Their Berarducci trees coincide, an infinite left spine with U at every right child.

At fixed r the push, pop and lookup traces agree exactly when positions are omitted. Each round starts by getting the next d and binding the r arguments in their original order. The r lookups to call the wrappers go through equally long chains of aliases ending at I. At the next passage all r chains gain one alias. The steps to recover d also agree, independently of p. Thus only the positions of the variable uses change. Descending into a permanent argument also gives identical traces since U is closed. The same holds in any common context. Until entry into a copy the context runs unchanged, and once entered the main run cannot consume any previous stack. No uniqueness from timings follows even when all these traces have been supplied.

**Different permutations never agree even in the first test of §2.** Here is a grammar for all reducts at p. Use A for the whole expression, v for a variable or I, and V for any reduct of U. Write D for Dₚ with the final U replaced by an arbitrary V, independently at each occurrence. Use fresh binders.

    A ::= D D v₁ … vᵣ  |  v A  |  A V  |  (λb₁ … bₖ.A) v₁ … vₖ       (k ≥ 1)

Substitution of a v for a variable preserves this grammar. At the first production the root contraction of the two halves gives a block as in the fourth production, with the r wrappers and the new V inside, or just an A V at r = 0. Inside the halves only the V can change. An I wrapper disappears on firing. No A has a literal binder at the root, so the third production cannot contract across its boundary. A partial block contraction leaves a shorter block or its body. This proves closure even under internal steps.

In any closed such reduct the head run reaches the unique indicated pair of halves. Variables in the surrounding wrappers resolve through the finite block environments to I. V operands stay pending. Both halves are visited, since the second is used as d. In each, all the parameter binders, the ordered wrapper variables and both uses of d in d d are visited, the operand use on the next transit. Each forwarded parameter is also used then. The V in each body is never entered. Thus in the pruned term we can recognize the binder of d by a subterm applying its own variable to itself. No other binder has this property. Outside the halves the variable in v A is applied to an A, never a bare variable. Inside each half the wrappers apply their variables to applications. The only additional possible occurrences would be inside invisible V fields. Reading the consecutive parameter binders after d and the order of their calls determines r and p. This proves the assertion for arbitrary U, including a U that can generate all the halves internally.

There are therefore countably infinitely many fixed classes. A stronger consequence is that any closed operator fixing two distinct entries in this list has infinitely many fixed classes, by §2. In fact such an operator applied to z has to reach head z. If it exposed a binder, no zero could be fixed. If it ran forever before reaching z, all its applications would already have identical first prunings.

**Blocking all pairs in the list.** If H Ω is G-fixed and the range of H contains one Xₚ, the head computation at H z cannot display an unapplied binder. It cannot end at z either, since H Ω would then have a finite spine headed by Ω, which adding U changes. This uses confluence and the rigidity of Ω. So H z runs forever without visiting z. All H t have identical first prunings. By the preceding argument no other Xₚ occurs in that range. This step concerns the first pruning only. For example with U = Ω and A = λd.d d Ω the expression H z = A A z satisfies the test at Ω yet the last operand itself shows z on a descent.

Take D to consist of all pairs of distinct entries, closed under β. This is c.e. by the separation proof. Requirement 1 fails at Ω, giving the invariant W of §1. The obstruction leaves room for other pairs. For example

    E = λd t.d d t U,          Y t = E E t

gives a closed injection into S(G). Use a smallest common reduct of E E t and E E u. By [exact weak-head factorization](../formal/FrontierResearch/WeakHead.lean#L284), on either side the path can leave the final tag pending (with reductions inside the two parts), or take the two head steps exposing E E t U or E E u U, respectively. At the pending stop the immediate operator has an abstraction reduct, even if the first head step has fired. After both steps the immediate operator is a zero by endless head unfolding, so the outer application persists. Mixed cases are impossible. Two exposed cases give a strictly smaller common reduct at the left child. Two pending cases give a common reduct of the tags. Thus no obstruction as in 4 works for all distinct pairs of S(G).

## 4. Many escapes on every fixed input

We now allow escaping X by **any** other class. How close to a solution can these other classes be? Use a fixed effective numbering φᵢ of partial computable unary functions, with the parameter theorem. Codes are natural numbers, with an effective injection X ↦ ⌜X⌝ of written closed terms, decidable decoding and infinitely many spellings per β-class. Fix the Church pair ⟨ , ⟩ with projections L,R and use Church numerals k̄. Write b = Ω.

Make **one** [one-block classifier](joint-images.md#2-one-exceptional-equivalence-class) J. The block consists of b and the pairs

    ⟨k̄,y⟩    with φⱼ(k) = ⌜y⌝ for some j < k,

closed under β. This is c.e. Two outputs of J agree exactly when the inputs agree or both are in the block. Pairs cannot equal b, and equality of pairs gives equality at each component. There are at most k classes of y putting a pair in the block for this k.

For an arbitrary F use

    G X   = ⟨F(L X), J b⟩
    V_X y = ⟨F(L X), J ⟨k̄,y⟩⟩,              k = (2c+1) 2^⌜X⌝.

Choose c larger than the indices of a constant program printing I and the following program. On k > 0 read ⌜X⌝ as the exponent of two in k, and search for any t with J ⟨k̄,t⟩ = R X. Print its code on success. Diverge on invalid inputs. The list used to define J does not mention c, X or the program doing the search. Thus the choice of c is legitimate.

* For n > 0 we have Gⁿ X = ⟨Fⁿ(L X),J b⟩. All periodic classes of G are exactly the pairs ⟨x,J b⟩ with x periodic for F, with matching least periods and action. This accounts for every closed input.
* If X = V_X y then the search succeeds, possibly at another t. Its output is on the list for k, so R X = J b. Apply the hit again to conclude X = G X. Conversely on every fixed input the constant program gives V_X I = X.
* On a fixed X the equation V_X y = X holds precisely for the finitely many y-classes in the block at k. On the complement V_X is injective. For **all** y one has G(V_X y) = G² X, which here equals X.

Every partial computable chooser fails, wherever defined, on all but finitely many spellings of fixed inputs. Indeed a single program on k can decode X and run that chooser. Eventually its index is below k, so its answer matches the block. Even with an oracle, a chooser required to be invariant up to β across spellings of one fixed point is impossible. A constant program for a single representative of its answer would eventually intervene.

**Exact oracle cost for choices allowed to depend on spelling.** A total function d on natural numbers is diagonally noncomputable if d(i) differs from φᵢ(i) whenever defined. Such a function need not be binary. An oracle computes a chooser on the fixed promise precisely when it computes such a d.

Given the chooser and i, get an index j for the program ignoring k and returning φᵢ(i) when defined. Pad a spelling X of one fixed anchor ⟨a,J b⟩, using any F-fixed a, until k > j. The code of the chosen argument differs from φᵢ(i), or the chosen term would be in the block at k. This gives d without applying the chooser off the promise.

Conversely, given a written X and its k, encode k-tuples of natural numbers bijectively by natural numbers (k ≥ 1). For j < k take an index rⱼ for a program ignoring its argument. It computes φⱼ(k), decodes the result as a term and searches for a β-equal Church numeral. On success it decodes that numeral as a tuple and returns coordinate j. Now choose y to be the Church numeral for the tuple of the d(rⱼ). No φⱼ(k) for j < k can give even a convertible term, since then φ_{rⱼ}(rⱼ) would equal d(rⱼ) by uniqueness of numerals. This is the desired escape.

## 5. What is missing

The search in §1 needs a different **fixed** output, or some other effective way of avoiding the hit. Abundance of immediate predecessors alone cannot give this, even with full knowledge of a finite fixed list. The obstruction in §3 works for arbitrarily many named classes yet leaves an entire injection among other solutions. The next question is whether, assuming the simultaneous stronger agreement of §2 under every closed H, two different fixed points necessarily yield a qualifying range missing any given c.e. invariant W disjoint from the fixed points. The order of the variable visits in §3 cannot obstruct that restricted step. The solvable case without a common pruning would need a separate argument.
