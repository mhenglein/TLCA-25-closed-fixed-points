# Finite tests, varying returns and a closed representative

14 December 2026 · [A118](../research/approaches/A118.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7699918092) · [Lean](../formal/FrontierResearch/FiniteInterpolation/Main.lean) · [Checks](../reviews/A118.md)

> **Update, 19 December 2026.** The [range obstruction](return-obstruction.md#5-applications-to-label-classifiers) rules out item 1 below for every exact classifier. Some list of at most three inputs fails. Thus items 2 and 3 fail as well, and §3 gives the covering set. The proof below treats the original conditional implications.

## 1. Result

Does the absence of a failed finite test in [A101](../research/approaches/A101.md) already give the two fixed classes of [C016](../research/claims/C016.md)? It does with a **varying parameter**, in the precise sense below. We do not know that a single closed term can replace it. Nor do we have an exact classifier passing all the finite tests.

Fix an exact C016 classifier C at n = 1. Use the [notation of A101](one-context.md#1-a-local-test-equivalent-to-both-laws). D is the range of P, with data Z(u,v) = T(c(u,v),c(v,u)). The operation L reverses slots and is an involution on D. Exactly A = Z(I,I) and B = Z(I,δ) are fixed there. These are distinct by exactness and slot recovery. Equality at each stage is pure β on **all** closed terms.

Say Q passes at w if Q w belongs to D and Q (P w) = P w. Write F(Q) for λx.L (Q x). All three conditions below are equivalent.

1. For every finite list of arguments some one closed Q passes at all of them.
2. There is a sequence of closed Qᵢ such that, for every closed t, eventually Qᵢ passes at t Qᵢ and fixes L (Qᵢ (t Qᵢ)).
3. Such a sequence exists with both of the following additional properties. Every computably enumerable (c.e.) predicate on the written Qᵢ eventually has constant truth value. The solutions of

       F(Qᵢ) (t Qᵢ) = t Qᵢ     for all sufficiently large i                     (1)

   are exactly those closed t for which t Qᵢ eventually equals A or eventually equals B.

The alternatives in 3 are disjoint. The cutoff can depend on t. This counts expressions in the one parameter modulo **eventual β**, with two different constant classes. It makes no count assertion about the operator at any one index. The [Lean criterion](../formal/FrontierResearch/FiniteInterpolation/Main.lean#L25) works at any n with n+1 classes and uses the internal [finite-certificate notion of search](../formal/FrontierResearch/Histories.lean#L63). In the ordinary argument below we can use every c.e. predicate.

**Recovery.** For *any* sequence in 2, if there is one closed H such that

    for every closed w,  H w = F(Qᵢ) w  for arbitrarily large i,              (2)

then F(H) is a retraction onto D and H has exactly the two specified fixed classes on ordinary closed terms. The indices in (2) can depend on w without any joint agreement. Conversely a retraction gives a constant sequence and such an H. Thus existence of **some** run with (2) is an exact criterion for this route to the count.

There are two more consequences.

* If 1 fails, one proper c.e. set of classes covers **all** inputs that can be sent into D by any closed map fixing D pointwise. See §3.
* If 1 holds, a suitable sequence even gives a countable extension of the closed classes with a retraction, the two fixed classes and the range property. It also gives the identities and changed inputs of [issue 136](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/136) inside that extension. Sections 4–6 are ordinary arguments.

## 2. Asking about the map itself

For a set W of written maps say W suffices if every finite list passes under some member. Start with any sufficient c.e. W. Whenever an algorithm f returns a closed term on each member Q of W, the subset passing at f(Q) still suffices. This holds without invariance of W or f.

To see this, keep a prescribed finite list and prepare a [waiting name](equivariant-numberings.md#1-setting) z for one further challenge. Search for a member Q passing the list and z. Take the first certified success with a returned value f(Q) and command z to equal that value. The search must succeed by sufficiency applied to the list and the actual z. Passing at z implies passing at f(Q) by β. The extra test is c.e. on the same written Q throughout. A fixed finite number of such restrictions therefore works, even if later computations are only defined on the previous successes.

For example after testing t Q, search for w with P w = L (Q (t Q)). It exists by the range test and closure under L. Require Q to pass at this w too. This fixes the reversed answer. A request to fix the original answer works in precisely the same way. More generally, keeping k external tests, r further range requests and s requests to fix specified data needs at most k+r+s positions, provided each requested argument or raw name is computable on the previous successes. Induct on the number of requests, using one further waiting name for the last request.

For the [Lean proof](../formal/FrontierResearch/FiniteInterpolation/Trial.lean), first strengthen the tests at **given** inputs. The waiting object is a pair of a map and a raw name for the reverse of its answer. Its second projection is the extra input. A second diagonal makes the map used in every t Q agree with the very map doing the tests. Here W is searchable and saturated, and the t are closed. For empty lists no extra witness beyond existence of a map is required.

### Constructing and reading the sequence

Enumerate all closed t. For each finite prefix take one Q passing the strengthened tests for all its members. Stabilize countably many predicates by successive restrictions to infinite subsets, keeping either the positive or negative side. At stage i choose an index at least i in the ith retained subset. [Thin](../formal/FrontierResearch/FiniteInterpolation/Thin.lean) and [Sequence](../formal/FrontierResearch/FiniteInterpolation/Sequence.lean) implement this choice. The original list of prefixes can be processed by positive search under condition 1. We claim no computable stabilization. Conversely apply condition 2 to constant t and take a common cutoff for a prescribed finite list.

Write x = t Qᵢ and Q = Qᵢ. If x = L (Q x) when the strengthened tests hold, then x belongs to D. Also Q x = x since Q fixes the reversed answer. Thus L x = x, giving A or B. Stabilize the actual comparison of t Qᵢ with A to prevent alternation. Conversely at a fixed datum d, take a fixed raw name w with P w = d. A test at the constant w ensures Qᵢ d = d eventually.

The reversal condition matters. Idempotence alone at x would fix Q x, leaving open a two-cycle under L. The strengthened test also gives F(Q)² x = Q x by involution. Applying the same tests at the further expression L (Q x) gives Q (Q x) = Q x. Indeed Q fixes L (Q x), and on this second input the reversed answer is Q x. Thus F(Q)³ x = F(Q) x eventually. See [Count](../formal/FrontierResearch/FiniteInterpolation/Count.lean).

### Recovering an ordinary operator

Under (2), for each w there are arbitrarily late agreements, hence H w belongs to D. On any d in D the argument with the constant raw name gives H d = L d. Consequently F(H) maps into D and fixes D. The fixed classes of H are exactly A and B. This is [recovery and exactCount](../formal/FrontierResearch/FiniteInterpolation/Main.lean). A retraction R gives Qᵢ = R and H = F(R). If there is no retraction, every H must eventually disagree at some one fixed input. The analogous obstruction holds for Qᵢ themselves by [Sequence.leaves](../formal/FrontierResearch/FiniteInterpolation/Sequence.lean).

## 3. From individual returns to finite tests

For any c.e. set D of closed classes let

    Fix(D)   = { Q | Q d = d for every d in D },
    Reach(D) = { z | Q z ∈ D for some Q in Fix(D) }.

Suppose no proper c.e. set of classes covers Reach(D). Let k ≥ 0. Let R(Q,d,x) be any c.e. relation on the written map Q and two lists d,x of k closed terms. Suppose that for every Q in Fix(D) and every list d in D there is some x satisfying R. Then for every prescribed tuple z of length k there are Q,d,x satisfying R with d in D and

    Q zᵢ = dᵢ     for all i.                                                 (3)

This Q is **not** required to be a member of Fix(D). In particular the conclusion does not make the original universal premise c.e.

Induct on k. At zero take the identity map and apply the premise. Hold the first k−1 inputs fixed. Success as a function of the last z is a c.e. predicate saturated under β, even when R is a syntax test, since z appears only in (3). To see success for z in Reach(D), fix a P in Fix(D) with P z ∈ D. Use the induction hypothesis on inputs P zᵢ and the following relation on a proposed map Q and shorter lists d,x. Require Q (P z) = P z and

    R(Q ∘ P, (d,P z), (x,u))     for some u.

Use a fixed literal constructor for composition. This new relation meets the premise since Q ∘ P fixes D when Q does. The resulting composite meets (3) also at z. Thus the success predicate covers Reach(D), so it holds everywhere.

Now take k synchronized waiting names for z. On the first success of (3) command them to equal the corresponding xᵢ. This gives a version with Q xᵢ = dᵢ for every i, **on the original witnesses of R**. All names can refer to one search using the same order and tie rule. Neither change of representatives inside R nor recognition of Fix(D) is needed.

In the setting of §1 take R to require Q (P zᵢ) = P zᵢ for the externally prescribed zᵢ. This gives condition 1. The [Lean proof of this instance](../formal/FrontierResearch/FiniteInterpolation/Reach.lean) uses [A115](represented-actions.md#3-a-finite-test-for-a-whole-family-of-maps) with the row at w constant at P w. The bound on Reach(D) in case of failure is one proper searchable set independent of the attempted returns. The two alternatives of [Main.dichotomy](../formal/FrontierResearch/FiniteInterpolation/Main.lean) are inclusive.

## 4. A larger algebra where every element can be tested

Assume condition 1. There is a way of choosing Qᵢ for which the operations can be applied to more than closed expressions in Qᵢ. Use **every partial computable function** f on written maps returning closed syntax for which f(Qᵢ) is defined eventually. Identify two such sequences if they are β-equal eventually. Denote this countable set of classes by M. The sequence of indices used below need not be computable.

### Choosing the sequence

Start with all written maps. List all c.e. sets of written maps and all partial computable functions on them. Maintain a descending sequence of c.e. sets W that suffice in the sense of §2.

* At a set E, replace W by W ∩ E if this still suffices. Otherwise some finite list cannot be passed in W ∩ E. Restrict W to members passing that list. This preserves sufficiency by appending the list and leaves no element of E.
* At a function f, first do the same with its domain. In the positive case require passing at f(Q), using §2. In the negative case all remaining maps are outside its domain.

Take Qᵢ from the ith retained set. This is an existence argument. The decision to retain a set can be noncomputable. Each individual retained set has a finite description. For every f defined eventually, Qᵢ passes at f(Qᵢ) eventually. Every c.e. question on Qᵢ settles, including equality of two given expressions, by computing both and searching for a β-proof.

### What is true in M

Application is pointwise on a final segment, so it respects equality. Substituting finitely many representatives into a fixed open λ-term gives another representative. Congruence and β at the coordinates justify the equations so obtained. Ordinary closed classes embed by constants, with exactly their original β-equality. Denote the new parameter by q = [Qᵢ]. The notation q does not introduce a closed λ-term.

For every x in M the value q x is in the range of P **in M**. Indeed given x = [f(Qᵢ)], search for a raw name of Qᵢ (f(Qᵢ)) under P. This defines a partial computable function of Qᵢ, total on a final segment. This extra witness argument is needed even though the individual range assertions hold at every sufficiently late stage. Conversely q (P x) = P x by the other half of the same test. Thus q is a retraction. It follows also that any element whose entries belong to D eventually is in this range. The equations of §2 now give exactly the two constant fixed classes of L after q in M, since equality with A stabilizes. Every finite list of true equations **and inequalities** in M holds simultaneously at all sufficiently late coordinates for the given representatives.

Furthermore the range of any element f of M acting on M is a singleton or infinite. Here is a direct proof to check this property with the extra parameter present. Given distinct values f x₀,f x₁, extend any finite list of distinct values starting with these two. For a written Q prepare a waiting input using the algorithms for these representatives. On first evidence that its image under the representative of f agrees with the first value, command the input to be the representative of x₁. On first agreement with any other value command it to be the representative of x₀. At all sufficiently late coordinates all listed values are distinct and all needed computations terminate. Either command would contradict that distinctness. Hence the waiting input, computable from Q, supplies a further distinct value in M.

This construction is conditional on the specific finite tests. It preserves the equality of *ordinary closed terms*. See also the [source notes on other λ-theories](../sources/README.md) for the distinction from changing the equality used to count closed terms. If q were equal to a constant closed term in M, that term would be a retraction by §2. Even representing L after q on just the ordinary inputs would suffice.

## 5. Open equations with only finite tests

Here is a strengthening needed for the identity argument. Keep a sufficient c.e. W. Prescribe m ≥ 1 raw pairs rᵢ, possibly computed from the written Q by algorithms defined on W. The following restriction of W still suffices.

* There is an **open** β proof Q z = T(U z,V z) for closed U,V and fresh z.
* For the raw pairs rᵢ, both open diagrams of [A062 §§1 and 6](open-labels.md#1-necessary-open-equations) hold for U on slots, and both hold for V with the raw label reversed and the same ordered slot defaults. Retain the condition on disjoint slot blocks. The diagrams use the same Q,U,V.

For fixed m and algorithms these are c.e. requirements, quantified over finite syntax and conversion proofs. To keep k additional prescribed tests it is enough in this assertion that W covers every list of k + 2m + 3 tests. We give the details because the map chosen by a test can now change with the input.

### The inner search

Use the two [controlled waiting terms](open-labels.md#2-a-waiting-term-with-small-reducts) v,w of A062. First suppose that v waits forever. With Kⱼ the 2m distinct tuple selectors put

    pᵢ = (v K₂ᵢ₋₁, v K₂ᵢ),    bⱼ = w Kⱼ,    Bᵢ = T(b₂ᵢ₋₁,b₂ᵢ).

Each pᵢ is a singleton for the raw equivalence, with different zero coordinates. Search over Q in W passing the k tests and the following extra ones.

* Ω and raw names of A and B.
* For each i a raw name of Z(pᵢ) and the term Bᵢ itself.

Require the open split and also joint witnesses U Bᵢ = c(sᵢ), V Bᵢ = c(sᵢ*) for some raw pairs sᵢ. The Ω test supplies the split by [Slots.openSlots](../formal/FrontierResearch/Slots.lean#L310), followed by abstraction. Slot recovery supplies the joint witnesses. Thus these extra certificate requirements cost no positions.

Use the [forbidden triggers and finite reduction diagram of A062 §4](open-labels.md#4-waiting-for-a-common-open-term), with the following changes. A forbidden trigger at **any** eligible candidate suffices. The good trigger must give both reduction diagrams with the same candidate and witnesses. For V use the template c(y,x), retaining the same marked input. Every trigger, good or forbidden, commands w to return the tuple of labels of pᵢ and their reverses. There is one search on the original syntax.

If triggered, Bᵢ becomes Z(pᵢ). The chosen Q fixes those data, so sᵢ agrees coordinatewise with pᵢ by exactness. This excludes an abstraction reduct of either coordinate, a diagonal and the special transposition. Neither coordinate can equal w since w is now a tuple. Nor can it equal any bⱼ. Each bⱼ is now a label read by U or V at one of the Z(pᵢ). Both readers distinguish A,B since Q fixes those two. By [retention](open-labels.md#3-two-histories) every reduct of such a read contains W₀ W₀, with W₀ the slot constructor called W in A062. But every reduct of a coordinate of pᵢ can be further reduced to a clean state with its selector, containing no W₀ W₀. Thus no forbidden trigger can win.

If there is no trigger, choose a candidate using the assumed finite coverage. All its sᵢ coordinates are zeros different from w and every bⱼ. These are precisely the exclusions used by A062 §4 in cleaning slot marks and separating histories. For each reader, take the joins with its labels, finish and clean the surviving slot marks, replace raw residuals by free variables, and join the resulting open reducts over i. The cleaning and disjointness argument there applies separately to the two readers. No further calls to the candidate are used. This supplies both finite diagrams, contradicting nontermination.

Thus a good certificate wins. The clean states of the pᵢ coordinates erase the marks inside fillings. The replay of [A062 §§5–6](open-labels.md#5-after-the-search) gives both open diagrams for each reader. In particular the second direction uses only the diagrams just obtained, confluence on open terms and the same cleaning of the pᵢ coordinates.

### The outer search

Let v itself wait for the open split and these four open diagrams at the pᵢ, for some Q in W passing the k prescribed tests. Include computations of the requested pairs rᵢ(Q). On success return the tuple of their raw coordinates. Nontermination was just ruled out by the inner argument. On success the same certificates hold at rᵢ(Q) by conversion. There is no need to infer coordinate equality from equality of labels at an exceptional pair. No single candidate had to serve every external list.

### Why this supplies the identity under binders

In §4 take any datum a of M. Choose a partial algorithm naming a raw pair for a by search and repeat it twice. On a retained set where this algorithm is defined, §5 gives a sufficient c.e. subset with the four diagrams. To see that the diagrams hold eventually, use the decision for the c.e. set of successes of this request. A negative decision would give a later sufficient subset disjoint from the successes, contrary to §5 applied there. The same reasoning works if the domain decision came later. The certificates can be found by partial search on Qᵢ. Abstract the free variables of each diagram in a fixed order. These closed terms therefore represent elements of M.

Use the two first-direction diagrams H at these identical pairs. In each, set the raw arguments to the specified pair. Replace the two groups of oriented blocks by X or L X and Y or L Y respectively. Combine the two resulting outputs with T and call the result N(X,Y). As in [A062 §7](open-labels.md#7-consequences-and-controls), with either argument a and the other a slot S, the result equals T(U S,V S) = Q S. This calculation holds **with the entries of S free**. Put m(X,Y) = Q (N(X,Y)), using Q at the coordinate in question. It follows by the open split, even with f and z free, that

    m(Q (f z),a) = Q (Q (Q (f z))).                                         (4)

Abstraction over f,z gives the exact push identity of [Machines.UnitAt](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9a6a0dae7c970c78eab59fc2147a2c6e3faaa153/formal/FrontierResearch/DefaultAction/Machines.lean). The two unit laws on data and closure on data follow in M from the retraction. If an **ordinary** retraction is given, use its constant sequence alone or apply A062 directly at that retraction. In the constant case the same search always gives the same diagrams for a fixed ordinary pair. This proves the missing open implication in the draft without an ω-rule.

## 6. Changing the identity input at several positions

The following works both in M with q, and in the ordinary closed algebra if an actual retraction q exists. Use D for the corresponding range. In M, computations under a binder mean the indicated finite syntax at each coordinate with closed parameter terms inserted. We use (4) under its two binders at all sufficiently late coordinates. The rest is equational. The conclusion below gives simultaneous separations beyond the [single change proposed in issue 136](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/136).

For a closed fixed point combinator Θ put

    read(f,x) = q (f x),              root(f) = Θ (λx.L (q (f x))),
    blank = λf z.q (q (q (f z))),     start(k) = root(blankᵏ I).

For each f the value x = root(f) belongs to D and read(f,x) = L x by involution. Reading blank f gives the same as reading f since q is idempotent. Hence start(k) is a symmetric datum. Fix one of A,B occurring as start(k) at unbounded k, call it a, and denote the other by b. **Choose a before choosing the operation m** of §5 with identity a. Now set

    push = λy f z.m (q (f z)) y.

The open proof gives push a = blank. For any length l choose k ≥ l with start(k) = a. Start at blank^(k−l) I. For the l data inputs y₁,…,yₗ in order, replace f by push yⱼ f. Call root of the final f the response x. On the all-a tuple the actual argument to root is convertible to blankᵏ I, so x = a. For all data tuples x belongs to D and

    x₀ = x,        xⱼ = m(xⱼ₋₁,yⱼ),        xₗ = L x.                       (5)

Indeed on data, reading the padded initial function at x gives x. Each push changes the reading to m of the old reading and the next input, since its output is in D. The final reading is L x. This recovers the [draft trace](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9a6a0dae7c970c78eab59fc2147a2c6e3faaa153/formal/FrontierResearch/DefaultAction/Trace.lean) for an ordinary retraction and justifies its use in M by the displayed calculation.

Write ≡ for any applicative congruence extending equality in the chosen algebra. For a tuple with a single input p and all others a we have

    x ≡ a    iff    p ≡ a.

One direction follows from the reset and congruence of the response in its inputs. For the other, (5) reduces to m(x,p) = L x. Substituting a for x modulo the congruence gives p ≡ a by the left unit and L a = a. In particular the two principal congruences generated by the pairs (a,x) and (a,p) are identical.

### Many independent changes

There are ordinary data p₁,p₂,… such that any finite assignment of the pⱼ to a or b holds in some applicative congruence keeping a and b different. Use [CycleInputs.guard and settings](../formal/FrontierResearch/CycleInputs.lean#L16). Concretely choose a closed Z₀ such that no single added equation Z₀ = t identifies the two symmetric data. At coordinate j read a pair from the jth slot of the stream Z₀ and apply P to it. To set finitely many coordinates take t to be a sufficiently long tuple in stream form filled with raw names of the chosen data, as in [prefixEq](../formal/FrontierResearch/EquationStreams.lean#L64). In M use the congruence of eventual coordinatewise agreement in this same enlarged ordinary theory. It still keeps the two constant answers apart. These assignments are uses of congruences, not new β equalities.

For each finite nonempty set S of positive indices take a tuple with the entries pⱼ at indices in S and a elsewhere, of any sufficient length. Let its response be x(S). The choices of length and padding can differ between sets. Then all x(S) lie on proper reversal cycles and distinct sets yield disjoint cycles.

* Setting every marked entry to a makes the response equal a in a congruence separating a,b. Thus x(S) cannot equal b.
* Set one marked entry to b and all the others to a. If x(S) were congruent to a, the steps in (5) before the switch would stay at a, that step would give b, and every later step would stay at b. The required end L x(S) is congruent to a. This is impossible. In particular x(S) cannot equal a either. Since there are only two symmetric data, its cycle is proper.
* For different sets choose one index in their symmetric difference, set that entry to b and set all other marked entries in the union to a. One response is congruent to a, while neither the other response nor its reversal can be, by the preceding argument and involution.

For the empty set the answer is a. For a fixed length l the same padded program therefore gives **2ˡ−1 disjoint proper cycles** as well as the reset. The separation persists at ordinary coordinates for any prescribed finite collection by §4. It says nothing about a further symmetric datum.

## 7. Remaining question

The [original count](../research/problem.md) is open. Neither the finite tests for one exact C nor the extraction of a closed representative from those tests has been proved in general. Even the simultaneous switches only force proper cycles, which the data already have room for. Can some exact C pass every finite tuple while every sequence of §1 eventually disagrees with each closed H on at least one fixed input? Excluding this possibility would reduce the retraction route to the finite tests alone.
