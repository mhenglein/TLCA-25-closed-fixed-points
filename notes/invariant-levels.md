# What a shortest path can carry

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7855650100) · [Control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7855785578) · [Tables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7855817947) · [Checks](../reviews/invariant-levels.md)

We test a route to **excluding every positive finite count above one**. Work with all finite closed untyped λ-terms modulo pure β, including divergent ones. Assume a finite list S of distinct fixed classes of F, with at least two entries. By [Shortening paths §5](selector-comparisons.md#5-the-levels-between-two-fixed-classes) there are distinct a,b in S and a computably enumerable (c.e.) reflexive relation R compatible with application with

    distance(a,b) = N,       Dⱼ = { x | a Rʲ x and x R^{N−j} b },
    Dⱼ ∩ S = ∅                 for 0 < j < N.                            (1)

Distance counts directed steps. Powers of order zero mean equality. Each level is nonempty and invariant under every closed m-ary program H fixing a and b on constant tuples, including F. Apply H pointwise to m shortest paths. We can take any odd N ≥ 3. Call the sequences on shortest paths from a to b **columns**.

The proposal is to get an internal level with a precomplete numbering. This would give a new fixed point even without recognizing any inequivalence effectively. We prove the following.

* One can enlarge R preserving (1) to totalize **every** partial computation into its old columns, as well as solve any effective system of acyclic dependencies between new columns. This includes infinite backward histories. There is a strict obstruction to using just that totalization for the new names.
* Even for a **single closed operator** the actions on the internal levels can be prescribed independently as **any computable permutations** of nonempty numbered sets with c.e. equality. The levels can have no periodic classes at all, or they can be precomplete with any positive finite number of fixed classes. In both cases the endpoints and all internal points can contain every closed term up to reduction cofinally. We count the entire level, including all paths through unlisted terms.

The operator in the second result has countably many fixed classes overall. Its two endpoints force infinitely many solutions of any unary closed program fixing them. This rules out a transfer from the path properties alone. Whether exhaustion by S forces some choice of path or subset with the required self-reference is **open**, as is [TLCA 25](../research/problem.md). These are ordinary arguments.

## 1. Relative totalization

A numbering is precomplete when each partial computable map into its names can be extended, modulo equality of the points, by a total computable map. For a nonempty c.e. set of classes take names with membership certificates, invalid codes giving a chosen member. One can recover a name of any promised member from its syntax by search. If an internal level is precomplete, totalize the diagonal program evaluation e ↦ φₑ(e) there, obtaining a total f. Take a program e computing i ↦ F(f(i)) on level names, searching for certificates as needed. Then f(e) = F(f(e)), outside S. The same argument works for precomplete columns with F acting pointwise.

Here is a uniform construction that goes part of the way. Start with any c.e. R satisfying (1) and hardcode an old column. Use countably many new column names Uᵢ. Each instruction may wait indefinitely. When it returns it specifies one of

1. a certified old column,
2. a finite list of other names and a closed program H, with certificates of the two endpoint laws, to apply componentwise to those columns.

Use a fixed convention for validating syntax, taking no action on invalid output. A program can compute with all the actual finite texts of the new names. Assume the graph of dependencies on other names from the second instructions is acyclic. This is only a mathematical hypothesis. Infinite chains are allowed. Equivalently one can accept instructions in stages, discarding a new instruction if accepting it would close a finite cycle, with no subsequent instruction for that index. This latter version has no graph hypothesis.

There are actual closed terms Uᵢ and an enlargement R′ satisfying (1), with **all** the Uᵢ columns in R′ and every accepted instruction valid up to β. Take as R′ the least reflexive compatible relation containing R and the edges of all the Uᵢ with endpoints a,b. Use the [finite context description](selector-comparisons.md#1-generated-relations) to enumerate R′. A violation of (1) is c.e., since the required path of length N is already present. One can enumerate a shorter path or a path of length N through an internal member of S.

Use [waiting programs on syntax](binder-return.md#a-waiting-program-with-a-specified-failure-path) for the internal entries, with the endpoints fixed in advance. The numerical recursion theorem gives all texts at once. Run one common effective schedule for instruction discovery and violation proofs. At most finitely many instructions are accepted at any finite stage. As each instruction is accepted, return the prescribed expressions at that index, leaving any referenced terms unevaluated. At a first violation, return the old fallback at **every** index without an accepted instruction. This instruction to infinitely many programs is just a rule in their common simulation.

Such a violation is impossible. Upon it, substitute the fallback at all unassigned indices. Among the finitely many assigned ones, induct in dependency order. Each term denotes an old column, by an old certificate or by compatibility and the endpoint laws. The conclusions use actual β-equalities even if programs inspected the literal texts used in the violation proof. It follows that R′ = R, contradicting that proof. Hence there is no violation. Indices never receiving an instruction still name columns of R′ by its definition.

This gives relative totalization by using only instructions of the first kind. Partial requests for old individual level members can equally well be supplied, by waiting for a whole path certificate. For histories take, for example, Uᵢ = Hᵢ(Uᵢ₊₁). The argument can be iterated, taking effective increasing unions at limits, since every violation would already occur at a single stage.

### Why the old and new levels differ

One can include a special new column U such that **no** closed H fixing even a single member of S can take any internal Uⱼ into any old internal level. In the same schedule, on the first certificate of such a hit with H s = s and s in S, make the internal entries of U all return s. This would put s in an old internal level, impossible. This branch needs no claim about R′. Until such a hit, U has no instruction. The violation branch works as before. In particular all the powers of F at those entries miss the old internal levels. This proves strictness without assuming exhaustion.

A different choice exposes the precise issue with the diagonal. Include the instruction to return F(U) as soon as that tuple is certified to be an **old** column. It uses the first kind of instruction and is safe. If S is exhaustive, the instruction never returns, since otherwise U = F(U) gives a fixed class outside S. But F(U) is certainly a **new** column. Using this certificate instead would put a cycle into the dependency argument.

## 2. Prescribing the action on whole levels

Write I = λx.x, T = λx.x I and u[I]ʳ for Tʳ u. A zero is a term with no abstraction reduct. All internal entries and endpoints in this construction will be zeros. Fix N ≥ 2. For every 0 < j < N take any computable permutation σⱼ on a nonempty numbered space Mⱼ with c.e. equality. Its inverse is computable on names by searching for a preimage. We construct a relation satisfying (1) with S = {a,b} and computable bijections

    hⱼ : Mⱼ → Dⱼ,            T(hⱼ(x)) = hⱼ(σⱼ(x)).                    (2)

The inverses on the levels are computable on promised inputs by search. There is no assertion of a closed inverse. All these sets are c.e. on syntax.

Use the [representation on classes](represented-actions.md#1-the-representation) for each σⱼ⁻¹. It gives closed terms dⱼ(x) computable from the names, reflecting and respecting equality, and a closed Gⱼ with

    Gⱼ(dⱼ(x)) = dⱼ(σⱼ⁻¹(x)).

The extra binary operation in that result can be a projection. Also include j = 0,N with a one-element space and identity permutation. Fix pairwise different normal tags cⱼ, for instance λx.x … x with j+1 occurrences in the body. Put

    q          = λc u v.v
    Aⱼ(v)      = λr.r cⱼ U v
    Eⱼ         = λd t.d d (λr.r cⱼ U (Gⱼ(t q))) I
    L(E,v)     = E E v
    hⱼ(x)      = L(Eⱼ,Aⱼ(dⱼ(x))).

Here U is any one closed term. Write Pⱼ for the range of hⱼ and a,b for the unique points of P₀ and P_N respectively. Unfolding yields

    hⱼ(x) = hⱼ(σⱼ⁻¹(x)) I,

hence (2) with Pⱼ in place of Dⱼ. The inverse in the update is essential. Use [Hidden orbits §1](hidden-orbits.md#1-an-exact-calculation-under-a-head-computation) for the calls. For clarity, for any halves E = λd t.d d V(d,t) I their calls L(E,v) are zeros. At a comparison of two such calls equality requires equality of the halves and equality of state classes after the **same** number of updates v ↦ V(E,v). The cited calculation advances a join to cofinal stages E′ E′ v′ I … I, using full developments interleaved with contractions of exposed state binders. Each exposure contributes a permanent operand and the pending operator E′ E′ reaches a binder, determining the number of updates on the other path too. This works for arbitrary redexes inside V. Here the updated states are Aⱼ(dⱼ(σⱼ⁻ᵐ(x))) after m updates. Apply q and reflection, then σⱼᵐ, to prove injectivity of hⱼ. Thus T on Pⱼ has exactly the specified action.

We may choose U to have, for any closed W, a reduct with a permanent occurrence of W up to reduction. Use the stream of [Delayed names §1](delayed-names.md#a-stream-surviving-changes-inside-its-old-entries) which enumerates literal terms repeatedly in operands at the head Ω = (λx.x x)(λx.x x). Each printed field persists up to reduction. Thus from **any** reduct of hⱼ(x) one can continue to a representative containing reducts of any finite selection of closed terms. Advance to a cofinal stage and use the U field in the second half. Even in further reductions the right half is always retained or copied with its field, counting also the copy under a pending binder. This optional property does not require any restriction on Mⱼ.

## 3. Why other paths introduce no extra points

Let Zⱼ contain the classes L(E,v)[I]ʳ for all r ≥ 0, all closed v, and all closed halves of the form

    E = λd t.d d (λr.r cⱼ A(d,t) B(d,t)) I.

The two fields can be arbitrary terms using just d,t freely. Such halves keep their shape and tag under reduction. Each Pⱼ lies in Zⱼ. The Zⱼ are pairwise disjoint. To see this at unequal trailing lengths unfold one of the calls until the counts of trailing operands agree, then cancel trailing applications at zero operators. Equality of the resulting calls forces equal halves and thus equal tags. Every element of Zⱼ has a presentation with arbitrarily many trailing copies of I and a state updated accordingly.

Take R to be generated by all edges from Pⱼ to Pⱼ₊₁, for j = 0,…,N−1. We show

    x ∈ Zⱼ,   x R y   ⇒   y ∈ Zⱼ  or  (j < N and y ∈ Pⱼ₊₁).            (3)

Take a context witness for x R y. Mark its supplied sources on the x side. They are all closed zeros. Join to the given presentation of x and advance to a cofinal stage

    E′ E′ w I … I.

Follow the marks. A mark cannot give a binder to an outside redex. At the end the surviving marks are disjoint, with copies allowed. Replacing them by the corresponding targets gives y up to β, by replay of the exterior steps. This follows because substitution transports closed marks, and steps internal to each copy may be skipped after the change. Literal occurrences in the context need no marking.

* If a mark covers the prefix E′ E′ w, it is that prefix with some trailing copies of I. It belongs to Zⱼ, so it must have been supplied from Pⱼ. Its target with the remaining copies of I is in Pⱼ₊₁, since that set is T-invariant. There are no other surviving marks, as I has no closed zero subterm.
* Otherwise marks can occur inside w and in the arbitrary fields of either half. The application E′ E′ admits a binder. The binder nodes cannot be marked, the spines headed by d and r are open at those sites, and a closed normal tag has no closed zero subterm. Consequently the changed term still has two halves E₁,E₂ of the indicated shape with tag cⱼ. They need not coincide. Two contractions give L(E₂,v′) with one more trailing I for an appropriate v′. Hence y ∈ Zⱼ.

This proves (3). Induction along a path starting at a shows its index increases by at most one per step, even when a step changes the half. To reach b in N steps every step must advance. Each advanced point belongs to the specified Pⱼ, so Dⱼ ⊆ Pⱼ. Conversely any selection of members of the Pⱼ gives a path. This proves (1) and (2). The union of generators along complete T-histories from **all starting columns** suffices, since any choices in the levels have predecessors there at all depths. The same holds along any computable sequence of operations as in the next paragraph, using search for the predecessors.

**All programs fixing the endpoints.** Suppose H fixes a,b on constant m-tuples, m ≥ 1. Mark the arguments at a and advance to a stage as above. If no mark covers the prefix then filling with b instead gives an element of Z₀, impossible. Thus precisely one mark survives and at free variables

    H z₁ … zₘ = zᵢ[I]ʳ       for some i and r ≥ 0.                         (4)

A fresh variable can replace the surviving argument by the same replay. Conversely all (4) fix both endpoints. They are onto on each level and act on the constant tuples there by the prescribed power. In particular any unary closed program fixing a,b must fix **every** T-fixed point.

### The tag matters

Take D = λd t.d d t I and M(v) = L(D,v). Every M(v) is T-fixed, and M is injective by the same call comparison. This proves that the full count for T is exactly ℵ₀, by varying closed normal tags and using countability of syntax. It also shows that S is never exhaustive here. A tempting simplification for a single internal P₁ would use arbitrary M(v),M(w) as endpoints. Choose p ∈ P₁, a′ = M(p) and b′ any fixed point of M, so b′ = M(b′). Both endpoints lie outside P₁ by comparing halves, since the open state t differs from an abstraction. They differ by injectivity. But the generator p → b′ alone gives a′ = M(p) → M(b′) = b′. Merely keeping the intended middle classes distinct does not suffice.

## 4. A level with effective solutions of all finitely solvable tables

For a first example take Mⱼ = ℤ and σⱼ(k) = k+1. No level in the interior has a periodic class. For a second choose [Finite powers §1](finite-powers.md#1-choosing-periods-by-connected-components) with nⱼ ≥ 1 fixed classes independently at each level. In that example every orbit is finite and the numbering is precomplete. This transfers by (2), since the inverse is computable on the promise. We get exactly nⱼ fixed classes **in the whole level**. Such restricted finite counts hold for the very same T as in the first example.

Here is a stronger version of the first example. Take one internal level D. In a single choice of R we can have all the following.

1. T acts bijectively on D without any periodic class.
2. For **every c.e. system** of equations and inequations in countably many variables, using the operations H of (4) and finitely many constants from D, if every finite subsystem has a solution in D then there is a **computable simultaneous solution in D**. This is uniform given the system index and the finite list of constants. Inequations mean negations of β-equality. No test of inequivalence is required.
3. D is an effective increasing union of subspaces Dₛ stable under T and its inverse. In 2 one can even allow unboundedly many constants from Dₛ when s is given, with a solution in Dₛ₊₁.

Expressions here are first order, built by the indicated operations on the variables and constants. A closed program used as an operation is promised to satisfy the two endpoint laws. Its projection and exponent in (4) can be found by searching for an open β proof. Thus each expression equals a nonnegative shift of a single variable or constant. The claim also holds on allowing the inverse shift as a named operation. It does not cover arbitrary tests by other closed observers.

### Building a space of integer shifts

Start with one free orbit of the integers. At each stage we have names (v,k), a vertex and an integer, with translation by one in the second coordinate. All equivalences are generated by a c.e. list of edges

    (v,0) = (w,l),       with all their translates.

A path from v to w gives an equality with displacement the signed sum of its weights. We allow traversing an edge backwards with negative weight. Conversely any equality comes from a finite path. There is no nonzero closed walk, so each orbit is free.

Given this old space, adjoin a separate countable set of variable vertices for each program listing a system with constants named in the old space. Shifted names translate equations into proposed edges. Include isolated vertices for all variables regardless of how many equations arrive. Ignore inequations when adding edges. For each program maintain a finite graph on its new vertices, with at most one link into the old space per connected component. Dovetail the following rules.

* An edge inside a component is redundant if the displacement agrees and rejected otherwise.
* Treat each reference to an old point as a linked vertex, at its given offset. When joining different components with at most one linked, add the edge with the requested weight and retain any link.
* When both are linked, the new equality would impose a specific equality of two old points. The edge can be omitted. It is already a consequence in the new space if that old equality holds. The same rule applies to two old constants.

In this description a link can stay where it was added. The displacement from any vertex to it is computable in the finite graph. The processes for different programs are independent. The resulting inclusion of the old space reflects equality and the new action is free. Indeed any finite path uses finitely many added edges. At a finite stage each new component is a tree attached at most once to the old space. An excursion from the old space back to it can only retrace the same link with zero net displacement. A cycle wholly in the tree has zero displacement as well. This argument also verifies safety on inconsistent systems. Effective enumeration uses only old names and the program indices. It needs no oracle deciding which old points agree.

Take the union over the natural stages. It has c.e. equality since the stages are uniform, all inclusions reflect equality and every finite path appears at some stage. For a system at one stage use its new variable vertices at offset zero for the proposed solution. Suppose each finite subsystem is solvable in the union. Every equation holds. An internal conflict would contradict the earlier finite tree path in the free action. For two linked components take the finite paths to the links together with the proposed equation. Any solution forces equality of the indicated old points, so the edge was indeed redundant. Any inequation violated by the proposed solution would already be contradicted by finitely many equations. A witnessing path uses the program's included edges and true old equalities, after deleting excursions into other trees and later stages. This proves 2 and 3 on the union. For a finite list of constants choose a common old stage by taking the maximum of their name stages. Transfer by (2), including the search for names of constants from promised syntax, to obtain the asserted D.

### Where the parameter restriction is sharp

Consider **one** c.e. table with variables xₑ in this same D. Whenever φₑ(e) returns a name of D, include xₑ equal to the denoted constant. Every finite part has a solution. In fact there is a set-theoretic solution. A computable one would give a diagonal totalizer, impossible by §1 since T preserves D and has no fixed point there. Thus even with all the operations (4) and computable solutions over every bounded stage, we cannot remove the parameter restriction. This test uses equations to constants alone.

For the arbitrary F in §1 the next issue is the passage to **unbounded** parameters or a single cyclic instruction. Under exhaustion no such totalization can be available on any nonempty effectively numbered internal subset on which F acts computably. The controls exclude an argument from finite solvability and path preservation alone. To go further one must use a condition on the operator or the endpoints that the controls violate. In particular (4) already shows why these specific pairs cannot occur in a finite exhaustive list.
