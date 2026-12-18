# Absorbing the diagonal and counting all solutions

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829409052) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829554384) · [Review](../reviews/diagonal-absorption.md)

Suppose a closed F has a finite fixed count under pure β. A collision at one fixed class p gives a binary B with B(z,p) = B(p,z) = Fⁿ z at a **free** z. Can B(z,z) also equal Fⁿ z without erasing z? This would allow every nonempty subset of a large set of simultaneous changes to have the same effect, including the high joint dependence in [Inert fibres §4](inert-fibres.md#4-a-test-on-actual-outputs-only).

**Yes, as identities.** There is a closed injection F, a fixed p and a closed binary B with

    B(z,z) = B(z,p) = B(p,z) = F z.                                     (1)

For this same F infinitely many other binary terms have both axes and mutually inequivalent diagonals **outside the range of F** at every t ≠ p. On the fixed points (1) gives inclusive OR on each pair p,t. We have no implication from finiteness to the third equation.

**No finite count above one for the whole construction below.** For any finite system of its tree expressions, including arbitrary closed constants, there is exactly one solution if the dependency graph is acyclic. Otherwise the simultaneous closed solutions admit an injection of the entire closed β-quotient by a single closed program. In the cyclic case every positive period occurs, with countably infinitely many disjoint cycles. This includes the operator in (1). One can even put arbitrary programs at all leaves except a directed cycle and still get infinitely many solutions. The latter result also applies by observation to operators given in other forms.

These are ordinary proofs, with a focused [Lean check](#6-checks) of the main projection inside trees. All terms are finite untyped λ-terms. Equality is β-conversion, including under binders. We count all closed solutions, with no normalization or productivity requirement. [TLCA 25](../research/problem.md) remains open.

## 1. Three literal programs

Use I = λx.x and fresh binders. Lowercase arguments in the following displays denote literal insertions. T and H below take an operator e as a parameter so that S,T,H themselves are normal.

    S = λs u v.s s v u
    Q(u,v) = λa.a (S S u v)

    T = λd e x a.a (e e (d d e x) (d d e x))
    D(x) = T T S x

    H = λh e c z.h h e c (λa.a (e e z c))
    R(z) = Q(z,D(p))
    L(z) = H H S D(p) z
    A(z) = λa.a (L(z) E)

Here p,E are arbitrary closed terms. Each row in a system may choose its own p,E. The applications of L to E in A are permanent since L never exposes a binder. In particular one can keep a program enumerating arbitrary closed syntax there. No restriction on the closed subterms occurring in later reducts of E is used.

We have the open equations

    Q(u,v) = Q(v,u),     D(x) = Q(D(x),D(x)),     L(z) = L(R(z)).          (2)

The first uses three head steps inside Q, the second three at D, the third four at L. Put Fₚ x = A(D(x)) and B(x,y) = A(Q(D(x),D(y))). Then (2) gives (1) with Fₚ. To make p fixed take a fixed point of λs.Fₛ s. This is one finite closed choice by the ordinary fixed point theorem. The constructor argument below uses (2) also in reverse and proves Fₚ injective for every p.

By iterating B on a complete binary tree of height h we can substitute z at any **nonempty** subset of its leaves, filling the others by p. The result is Fₚʰ z openly, by induction using (1) and fixedness of p. Thus the identity can concern arbitrarily many simultaneous changes. Distinct closed values for z stay distinct.

## 2. What can meet inside a reduction?

Use the parallel reduction of [Budget](../formal/FrontierResearch/Directed/Budget.lean). A comparison with budgets i,j means that two terms have a common reduct V in i and j rounds, including idle rounds. Its size is the number of nodes of V. We will use actual smaller comparisons with the **same budgets**, not just equality of what they compare. [Budget.factor](../formal/FrontierResearch/Directed/Budget.lean#L81) gives a weak head path followed by restricted rounds to that very endpoint. The restricted rounds act inside the arguments and the body of a head binder. The arity of the head spine does not change in them.

### Unordered pairs

A comparison of Q(u,v) and Q(w,z) gives smaller comparisons of u with w and v with z, or of u with z and v with w. Both keep the stated budgets. Strip the outer binder and the fresh head a. Under a fresh binder, comparison of lifted terms descends with the same budgets and size by reversing renaming one parallel step at a time.

For the inner S S u v use induction on the common endpoint size. Every three head steps swap the arguments. At arities three and two both current arguments are still visible. At arity one the last argument is still visible, and on opening the operator's remaining binder the body is S S b u for fresh b and the other current argument u. Both sides must be at the same arity. Compare the bodies by induction in the one-argument case. The fresh b can only meet itself, so the two lifted arguments agree in smaller comparisons. This proves the unordered rule even at unfinished stops.

### Leaves and trees

Make finite nonempty binary trees. A leaf with label x reads D(x), and a fork reads Q of its two readings. If two readings have a comparison, **each** leaf of the first has a smaller comparison with **some** leaf of the second, preserving both budgets. There is no assertion of a bijection of leaves.

Induct on comparison size. With an application as endpoint both trees must be leaves. Before D consumes x the final argument is still x, so use those two arguments. With an abstraction as endpoint, any leaf on either side has taken all three head steps by factorization. It can now be regarded as a fork of two copies of itself. Apply the unordered rule and induction, following the chosen leaf into one child. This is where unbounded copying is allowed.

### Shifts and the row observation

A comparison of L(z), L(w) gives a smaller comparison of Rᵏ(z), Rˡ(w) for some k,l ≥ 0 with both budgets preserved. Indeed in every block of four weak head steps the current last operand is present until the full update. Compare the last operands at the two stops. Conversely equality of such shifts suffices by (2). A comparison of A(z), A(w) gives the L comparison by stripping the binder and fresh head, then separating the application with zero operator. Even different backgrounds E on the two sides cannot prevent this projection if a comparison exists.

In particular, when comparing two readings under A, each original leaf on the first side compares to some original label on the second or to its padding label p. Use the preceding tree argument on the shifted trees. This holds for different trees and different spellings of the labels.

### Exact form of the quotient

Two tree readings agree just when their following reduced **unordered** trees agree, with labels compared by β. Collapse a subtree with all leaves of one class to that leaf. Sufficiency follows from (2). Necessity for a leaf against a tree follows by following all leaves on the tree side into the single leaf. For two forks use the unordered rule and induction on total original tree size. Comparing A outputs with the same p,E adds just one step to this description. Strip root paddings, i.e. any number of top forks with a leaf p on one side, retaining a single p in the all-p case. Indeed adding a padding before this stripping either adds one such fork or leaves the all-p reading unchanged. Equality of stripped forms suffices by (2), and the shift comparison proves necessity.

Thus Fₚ is injective. At an arbitrary t ≠ p consider the binary terms

    Bᵢⱼ(x,y) = A(Q(Rⁱ(D(x)), Rʲ(D(y)))).

Putting p in either place gives the required axis since R(D(p)) = D(p). On the diagonal at t the stripped trees for distinct unordered pairs {i,j} with i+j > 0 differ. The two sides both contain t, so the root cannot be stripped, and at least one side contains p. They cannot be readings of single leaves. Hence none of those diagonals lies in the range of Fₚ or can itself be periodic. These are all closed claims too. In particular the existence of one open diagonal law need not tell us the diagonal of another witness for exactly the same axes.

## 3. An obstruction for arbitrary operators

Consider m ≥ 1 equations Xᵢ = Gᵢ(X₁,…,Xₘ) with closed Gᵢ. Draw an arrow i → j if some closed observer C satisfies, **openly** on the tuple z,

    C(Gᵢ(z)) = A(tree with one leaf labelled zⱼ).                         (3)

The other leaves can be arbitrary terms in z. Here and below A of a tree means A of its reading. Choose any parameters p,E and tree separately for each arrow. We may use a subset of the available arrows.

**Theorem.** One directed cycle implies countably infinitely many solution tuples. In fact each vertex from which a cycle can be reached takes infinitely many values. Thus even for a completely different unary F, one observation (3) with the input itself as one leaf excludes every finite count. A hidden occurrence in a repeated label can suffice.

### Price of one arrow

For convertible terms let d(X,Y) be the least left budget of a comparison with no bound on the right. Use the [parallel rectangle and triangle inequalities](../formal/FrontierResearch/Directed/Budget.lean#L45). In particular d is zero for a comparison leaving X unchanged. Moving either expression by a fixed open conversion costs at most a fixed additive constant after any substitution. Simultaneous insertion of an argument with many copies costs only its old budget.

Fix a target tuple Y solving the system. We choose its spellings below. For another solution X agreeing with Y just in classes i,j the arrow implies, for a constant cᵢⱼ depending on Y and the chosen presentations,

    d(Xⱼ,Yⱼ) ≤ d(Gᵢ(X),Gᵢ(Y)) + cᵢⱼ.                                     (4)

Apply C, use the open conversion on the two sides, then follow the leaf zⱼ by §2. The opposing source Z is in the fixed finite list of right-hand labels at Y or is the padding p. It has class Yⱼ. Pay the maximum of d(Z,Yⱼ) over matching entries of this finite list and use the triangle inequality. In particular no bound on how deeply the chosen leaf is copied in a common reduct is needed.

Another consequence uses only equality. Among solution tuples with a specified value at i, there are finitely many possible values at j. Indeed compare to any one such tuple, without assuming equality in the other coordinates, and use the same finite list. This propagates along paths and allows passage to a finite set of tuples on the reachable vertices. This assertion concerns classes, not a uniform decision procedure.

### Delaying all the rows together

Here are details, since the arbitrary operators of (3) need not produce abstractions. For each Gᵢ use a closed normal code qᵢ with a decoder dec(qᵢ) reducing to Gᵢ, as in [Join cost §2](join-cost.md#2-the-forced-initial-steps). The decoder is normal on a free code variable and has that variable as head. With vectors indicating lists of arguments write

    Jⱼ(v,q) = vⱼ Iʰ v₁ … vₘ q₁ … qₘ
    Bᵢ = λv₁ … vₘ q₁ … qₘ.dec(qᵢ) J₁(v,q) … Jₘ(v,q)
    Nᵢ = Bᵢ under h unused binders
    Xᵢₕ = Nᵢ Iʰ N₁ … Nₘ q₁ … qₘ.

Here h ≥ 0 and Iʰ means h successive arguments I. All halves and arguments before restart are normal. Removing h dummy binders takes h nonidle parallel rounds. After that a fixed number of ordinary steps gives Gᵢ(Xₕ), where Xₕ is the tuple of these terms. Thus Xₕ solves the simultaneous equations.

Call a target blocking if none of its reducts can occur strictly before those h dummy binders are gone, at any h. An abstraction blocks. A term whose every reduct contains a proper closed zero also blocks. Here a zero has no abstraction reduct. Indeed, at any intermediate stop before removing all dummy binders, every proper subterm is normal or on the outer left spine and able to reach an abstraction. Even after all arguments but the last qₘ there is a binder left.

Suppose some vertex leading to a cycle takes only finitely many values among these tuples. Pass to one unbounded sequence of h giving the same classes on the whole cycle, by finite propagation. Fix one of these solutions Y. On a cycle edge this suffices for (4), since we compare to the entire fixed right tuple Y and need agreement only in the source and destination coordinates.

### A blocking vertex or a cycle of projections

If any cycle coordinate in Y has an abstraction reduct choose that spelling for it. Otherwise all cycle coordinates are zeros. Consider an edge i → j. In Gᵢ(Y) mark Yⱼ and follow that occurrence by copying, erasure and internal reduction. In any reduction from here the marks can be replaced back by a free name because a zero never supplies a binder.

* If all marks can disappear, this row with the other inputs held at Y is constant as a function of zⱼ. That is impossible by (3), since one specified output allows only finitely many zⱼ, even on arbitrary tuples.
* If a reduct can be a whole mark, then Gᵢ with those other inputs held fixed gives zⱼ openly. This forces Gᵢ(z) = zⱼ openly with **all** inputs free. Indeed, run weak head reduction with all inputs free. It must expose a head variable, since the specialization reaches zⱼ. An exposed binder would persist. If another variable is at the head, give it the constant returning I after precisely that many arguments. This again leaves infinitely many zⱼ for one output. If zⱼ is at the head with operands, they cannot disappear at the indicated specialization. Thus the exposed term is just zⱼ.
* In the remaining case Gᵢ(Y) is a blocking representative of Yᵢ, since every reduct contains a proper marked zero.

When all edges of the chosen cycle are projections, fill that cycle by any one closed argument and solve the remaining simultaneous equations with that parameter. Existence follows by Church tupling and the ordinary fixed point theorem, including whenever other rows depend on the cycle. This already gives infinitely many values at its vertices, hence also at each predecessor by finite propagation. This case is handled directly, without requiring the delayed family to realize all those values.

Otherwise choose a blocking spelling at one vertex as above. Changing a target spelling merely changes the fixed costs in (4). Write dᵢ = d(Xᵢₕ,Yᵢ). For every edge on the cycle

    d(Gᵢ(Xₕ),Gᵢ(Y)) ≤ dᵢ + d(Yᵢ,Gᵢ(Y)) − hᵢ,

where hᵢ = h at the chosen vertex and 0 elsewhere. For hᵢ = 0 advance the left spelling to Gᵢ(Xₕ) for free by the parallel rectangle. At the blocking vertex first strip the h compulsory left rounds at a minimum comparison to Yᵢ, then advance the remaining left spelling for free. The final change of the right spelling uses the triangle inequality. Combining with (4) around the cycle cancels all dᵢ and bounds h by a fixed sum, a contradiction. This proves the theorem.

## 4. Exact counts for systems of trees

Specialize to equations in which each Gᵢ is A of one fixed finite tree, and the labels are among the variables and arbitrary closed constants. Include **all** edges from a row to its variables. A vertex is live if a directed cycle is reachable from it, including membership in one. The nonlive part is acyclic with no edges to live vertices. Its coordinates have uniquely determined classes by substitution in dependency order.

If no vertex is live there is just one solution. In fact one power of the tuple action is constant. Otherwise §3 gives infinitely many solutions. We strengthen this to a closed injection for **each exact period**, also identifying which coordinates distinguish the codes. Count tuples by literal Church m-tuples λs.s X₁ … Xₘ. Iterating a closed operator which reads by projections and outputs these tuples gives exactly the same periodic action on all closed terms. Any periodic term is itself an output up to β, and on the displayed tuples the projections are inverse. No tuple assumption on arbitrary inputs is required.

### Keeping tags throughout a delay

Fix r ≥ 1. Use tags σ_b(t) = ⟨b̄,t⟩ with Church numerals 0 ≤ b < r and Church pairing. Let ρ be any closed program sending such tags to σ_{b+1}(t) modulo r. For instance project and use a fixed lookup on the first r numerals. The entire second field is preserved. We construct, for each h, closed programs Wᵢ with

    Wᵢ s = Gᵢ(W₁(ρ s),…,Wₘ(ρ s)).                                      (5)

Thus at these tags the points lie on cycles of length dividing r, and the tuple action sends layer b+1 to layer b.

Here we need **literal** trees as soon as the last argument s is consumed. Choose spellings of all constants, including the parameters of A and the update ρ, as decoder expressions dec(q) with normal closed codes q. They represent the original classes. In the following construction let u stand for the whole list of auxiliary variables, supplied with the corresponding list U of normal arguments. Use separate variables for the three normal generators S,T,H of §1 and for the codes just chosen. In a tree expression replace these constants by their variables, using dec on code variables. This is normal on the variables, since Q uses the variable for S as head, D uses that for T, and L uses that for H. The syntax used for dec has variable head. Denote these templates by a superscript u.

    Jⱼ(v,u,s) = vⱼ Iʰ v₁ … vₘ u₁ … uₖ (ρᵘ s)
    Bᵢ = λv₁ … vₘ u₁ … uₖ s.Gᵢᵘ[J₁(v,u,s),…,Jₘ(v,u,s)]
    Nᵢ = Bᵢ under h unused binders
    Wᵢ s = Nᵢ Iʰ N₁ … Nₘ U₁ … Uₖ s.

The square brackets are simultaneous **insertion**, so no applied row abstraction was introduced. Thus Bᵢ and Nᵢ are normal. Use literal row bodies also for Gᵢ in (5). Until the h dummy binders are gone only the last argument can do independent work. The weak head steps up to and including consumption of s give exactly the right side of (5) with the chosen spellings. At every shorter weak head stop the last argument remains s. At the full stop a binder has been exposed. All these claims hold even with nonnormal s.

### One delay avoiding all constants

Fix a live vertex i, layer b and a closed class C. There are only finitely many h at which Wᵢ σ_b(t) can belong to C for **any** closed t. To prove this use the finite system with r copies of each vertex. Row (i,b) uses its former inputs at layer b+1. If there were unbounded such h, finite propagation from (i,b) would fix the classes along a reachable cycle on an unbounded subsequence. Choose the entire target tuple Y from one of those tagged solutions, taking binder spellings at the cycle vertices.

There is a detail here because reductions inside t can use the h compulsory rounds too. At each h on the subsequence take a witnessing t and use the distances

    dᵢᵦ = min { d(Wᵢ s,Yᵢᵦ) | s = σ_b(t) }                               (6)

on the cycle. Equality in the minimum is β-conversion. Take a minimizing spelling s independently for the row currently under consideration. Strip h compulsory rounds on the left. The remaining term has possibly advanced the argument to s′ = s. Advance the rest of the operator steps for free, now giving the right side of (5) at s′. Apply (4) at the chosen edge to this tuple and the fixed target. It applies because the output and the designated child have the required classes. The resulting left child is Wⱼ(ρ s′), with ρ s′ = σ_{b+1}(t), so its price is **at least** the corresponding minimum. Consequently

    d_{j,b+1} ≤ dᵢᵦ − h + constant.

Summation around the cycle is impossible. This proves the finite exception claim without any assumed speed bound on arbitrary tag reductions.

There are finitely many row constants, padding labels, values at nonlive vertices, vertices and layers. Choose h large enough that no live value ever agrees with any of these constant classes. This is a nonuniform choice for the given data and r. Each resulting program is an ordinary finite closed term.

### Separating every closed input

At this h, consider any comparison Wᵢ s = Wⱼ u at live vertices, with s,u each convertible to a tag as above, possibly at different layers and with different second fields. We show s = u by induction on the size of a common reduct.

Factor both paths to that very reduct. With an application as endpoint, neither final argument has been consumed, so compare the final arguments. With a binder both have been consumed. In the i-th row choose a leaf leading to a live vertex l. Such a leaf exists at every live vertex. By §2 the common reduct gives a strictly smaller comparison of Wₗ(ρ s) either with a constant, with a nonlive value or with a term Wₖ(ρ u) for k live. The choice of h excludes the first two possibilities, including padding. Induction gives ρ s = ρ u. On the indicated tags ρ is a permutation, so s = u. The induction allows comparisons between different rows, since their readings use the same Q and D, and the L projection only adds the respective paddings.

Use any live coordinate to distinguish the layers and the arbitrary second field. Thus the tuple at layer zero gives a closed injection of all closed β-classes into pairwise disjoint cycles of exact length r. At r = 1 these are fixed classes. Countability supplies the upper bound. This proves the count claims without classifying just one family of solutions.

## 5. Consequences and limits

The same counting rule works for a nonempty finite word of tuple actions from §4 on a common tuple length. Make one layer per letter in cyclic order, wired from the previous letter's output, and use the union of the row graphs on these layers. A fixed point of the word determines all intermediate layers and conversely. If acyclic, repeated application eliminates every dependency and gives a constant power. If there is a cycle and the word length is l, apply §4 to this layered system at period r l. Each edge moves back one layer, so any dependency cycle visits every layer, including the output of the last letter. On that layer the l-th power acts by the word. One live coordinate there distinguishes all r l tags with their entire second fields by §4. Taking every l-th step thus gives exact period r and disjoint cycles indexed by all closed classes.

For (1) the dependency graph already has a self-edge. The conclusion is unchanged by adding an arbitrary closed background E and taking any self-referential closed spelling of p making it fixed. The arguments never assume a distinguished syntactic marker absent from the rest of the program.

The gain over the two individual [axes](axes.md) is an exact diagonal law on an open input. Even that law and arbitrarily many joint changes do not enforce a finite count. The obstruction in §3 is the **finite list of possible opposing terms at one fixed target** with actual budget reflection through unbounded copying. A general observer might instead offer an infinite list of opposing spellings with unbounded comparison prices, as in [Join cost §§6–9](join-cost.md#6-an-actual-list-endpoint-forced-by-repetition). The next question is whether finiteness on the entire fixed set supplies a different comparison that eliminates such unbounded prices. Neither (1) nor (3) has been derived in general.

## 6. Checks

The [driver](../experiments/diagonal-absorption/trace.py) gives both the [finite controls](../results/diagonal-absorption/trace.json) and a Lean stdin test. From the repository root use

```sh
python3.12 -B experiments/diagonal-absorption/trace.py | diff - results/diagonal-absorption/trace.json
export ELAN_HOME="/Users/marcushenglein/Documents/ChatGPT/Research/TLCA/.tools/elan"
export PATH="$ELAN_HOME/bin:$PATH" LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/diagonal-absorption/trace.py --stdin | lake env lean --stdin
```

The Lean question was whether one can really descend inside the **given** endpoint with both parallel budgets, even for a partial swap or a leaf against a fork. The tests `pairMeet`, `dataMeet` and `treeMeet` check this on the displayed S,T and arbitrary finite binary trees over possibly open terms. Each axiom report lists only `propext` and `Quot.sound`. The shift, observation and count proofs are ordinary arguments.

The finite tests compare the tree rules to undirected connectivity on 3,873 ordered trees through five leaves over three labels. There are 174 components before top padding and 127 afterwards. They distinguish 153 unordered pairs of padding counts from 0 through 16 inclusive, and independently check the live-vertex criterion on every directed graph through four vertices, including self-edges. These test the combinatorial consequences, without deciding arbitrary β-conversion.
