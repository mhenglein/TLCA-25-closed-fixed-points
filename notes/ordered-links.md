# Later links and the number of fixed points

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7798912517) · [Addresses](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7799022698) · [Lifts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7799130878) · [Switch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7799226249) · [Review](../reviews/ordered-links.md)

**The unrestricted spectrum is already the spectrum at a single nontrivial input kernel.** In fact we can require that every class of this kernel be infinite, and that every nonempty word of the operators have that same kernel. Here kernel means equality of outputs on closed inputs. All terms are finite. Equality is pure β unless a theory is specified.

Given arbitrary closed F we put another coordinate beside its value. A single effective construction, controlled by a Π₂ condition on an external integer, gives two outcomes for the resulting closed operator.

* On success its periodic action is exactly that of F, via first projection. This statement even holds in every theory.
* On failure, over every base orbit of exact period d, every positive multiple of d occurs as an **exact** period. At each such multiple there is a closed injection of all closed β-classes into disjoint cycles. In particular every fixed class lifts to countably infinitely many fixed classes.

The same claims hold for a finite nonempty composition, with success meaning **at least one** letter succeeds, and with the corresponding composition as base. Sections 4–6 prove this for one fixed kernel independent of all base maps and indices. Even every closed term occurs infinitely often among the prints of every list used. This adds joint control of compositions, periods and kernels to the [earlier Π₂ separation](stopping-printers.md).

To prove the lower bound we first give an obstruction for **any** F with finite fixed count. If an observer of F z gives a literal list on z up to open β, one fixed class must occur in a specific configuration of later links at unbounded indices (§3). Printing that class infinitely often is insufficient. This extends the [unprinted tests](updated-calls.md) and uses a sharp bound on the positions of two old inputs. All fixed points including nonnormal terms are counted. The results are ordinary proofs. They do not determine whether the base count can be finite above one. [TLCA 25](../research/problem.md) is open.

## 1. Where the old input can go

Consider an ordered sequence of edges eᵢ = (Pᵢ,Qᵢ) on any vertex set, starting at i = 0. Permit loops and repetitions. Use undirected connectivity by finite paths. Write X ~ᵢ Y for connectivity using only indices ≥ i, including equality. Put

    D(X) = { i | X ~ᵢ₊₁ Pᵢ  and  X ~ᵢ₊₁ Qᵢ }.

An edge in D(X) is the earliest edge of a cycle, with X connected to that cycle after the edge is removed, using only later edges. Loops count as cycles. At a vertex X with many incident edges there can still be no such edge.

Use finite ordered trees as in [Paired readings §1](paired-readings.md#1-the-address-test), now with arbitrary prints. A node at level i starts with one token and no children. A front expansion puts that token in a new first child, overwriting the node with Pᵢ. A back expansion appends a new child with Qᵢ. All children are at level i+1. After f front and b back expansions the tokens, before expanding children, are

    Pᵢ repeated f times,  original token,  Qᵢ repeated b times.

Position zero is the root, each positive position the input of a child, independently expanded. Keep the **origin** of each token even when the vertices agree. Two expansions must give the same shape with equal vertices at corresponding positions.

Two inputs X,Y at level i can match iff X ~ᵢ Y. For sufficiency fix any finite path. With no edges use no expansions. Otherwise take the least index j on a simple path. Forward both inputs down to j by identical front steps. At j choose front counts 1 and 2 with two children on each side, interchanging sides if needed. The roots match. The two child comparisons use the two pieces of the path on either side of eⱼ, so induction applies. For necessity count tokens in each ~ᵢ component and subtract one copy of the corresponding component per expansion, as in the [A123 score](finite-without-return.md#reading-a-finished-forest).

### The exact opposing ends

Start with X on both sides at level zero. We ask when the old occurrences can end in **different positions**, and which indexed end of which edge can then be opposite the first old X.

**Answer.** Separation is possible iff D(X) is nonempty. The number of possible opposing ends is at most 2|D(X)|, sharp for finite sizes, and it is infinite for infinite D(X).

Indeed, at the first different front counts, say f < f′, the old tokens are at f and f′. The first must compare to Pᵢ, the second to Qᵢ, either directly at position zero or via level i+1. Thus i belongs to D(X). Conversely at any such i use front counts 1 and 2 as above. This produces a hit at an index ≥ i even when D(X) is infinite.

Follow just the first old X to its final position. Each time the front counts differ, remember the end Pᵢ or Qᵢ whose token it must now compare against. Call this a split. Equal counts either finish the comparison or carry the two old tokens on unchanged. Consider the **last** split whose index i belongs to D(X), remembering the end chosen there. There are at most two choices per i. This information determines the eventual opposing end.

To see why, let Y be that end's vertex. If Y = X, the old token must meet that end without a further split, since another split between equal vertices would belong to D(X). Otherwise we must eventually separate X from Y. A split at j > i requires X and Y connected at level j. They must be disconnected at j+1 or j would belong to D(X). Thus j is forced, namely the largest index at which they are connected. The end of eⱼ on the X side is also forced. Replace Y by that vertex and repeat. A process with no such largest index, or one that does not terminate, describes no finite hit from this last choice.

Conversely every terminating choice works. Use equal front steps to reach each specified index and choose the two positive unequal counts there with the indicated orientation. The other child comparison is possible by connectivity. This also gives an exact test for each possible opposing end. For sharpness take any finite number of triangles with just X in common. Put the edge opposite X first in each triangle. Both remaining edges can be hit on their X end independently for each triangle. For an infinite list continue with a separate component.

## 2. Actual joins, including unfinished reductions

Use the [literal normal generators of A123](finite-without-return.md#2-normal-generators). The vertices are β-classes, the prints at level i the outputs of E,D on Church index i. Write u₀ for literal zero and uᵢ₊₁ for the unnormalized successor s(uᵢ) in that construction. The raw terms for the two ends are E(uᵢ) and D(uᵢ), by literal substitution. These terms need not normalize. We use J(x) for the **inlined** label with old field a x under its fresh λa.

**Projection.** Suppose J(x),J(y) have a join at (k,l), meaning one common endpoint reached in k and l [parallel rounds](../formal/FrontierResearch/Directed/Budget.lean), allowing idling. Then there are matched expansions in §1 with a join at (k,l) for **every** corresponding pair of token sources. For old tokens use x and y themselves. For every print use its raw term. The token joins can be taken inside the original endpoint, with binder names fresh. We do not assume x and y are convertible. Extra free parameters in them are harmless.

Here are details since advancing an unfinished endpoint could otherwise cost extra on both sides. Use the technique of [Printed answers §3](printed-answers.md#3-balancing-an-unfinished-comparison). Open the binder. In the notation of A123 a forest with a tail is Hᵢ(M,T), a standard forest is Bᵢ(M), and a tail is a chain of forests at i+1 applied right-associatively down to Gᵢ. Permit a fresh variable in place of a terminal Gᵢ. Existing children and their inputs stand for expansions already made. On each side allow any deterministic weak head prefix **before** the charged rounds. Induct for forests and tails simultaneously on the size of the common target. Keep indices literally uᵢ. Free prefixes do not reduce inside arguments.

* Factor the remaining rounds to that very target into head steps and as many restricted rounds by [Budget.factor](../formal/FrontierResearch/Directed/Budget.lean#L84). Thus a spine argument has the same budget and so does the body of the head abstraction with its binder opened. At forests the two stops must have the same arity. Record a front expansion for each complete block of five. With at least two arguments left the last two are still a M and T at the current node. Read the matched root operands by stripping the a and apply induction to the tails.
* With only T left compare those tails by induction. Open the two head binders at a fresh w. Each body is now a forest Hᵢ(E(uᵢ), Bᵢ₊₁(M) w), so record one more front on each side. Compare the smaller common body by induction. The variable terminal w can only meet w. It occurs once, at the end of the level i tail, and can be replaced by the previously compared actual tails. This grafting uses disjoint positions and respects the order of front and back expansions.
* For tails, matching variables need nothing and two terminal Gᵢ can always be matched without taking any steps. An existing tail application has a forest as operator, with no abstraction reduct. It stays split. Against it Gᵢ must take its full three steps, since its immediate operator at an earlier stop still has an abstraction reduct, even after restricted reductions by confluence. Record a back expansion. Further head steps on an application with forest operator are inside that operator. Apply induction to this child and to the rest of the tail. A variable cannot meet either of these forms.

This gives the expansions from standard forests. Every new token is introduced with its raw syntax, even if the actual path reduced in an index before using it. Moving the head steps first is precisely what allows this.

### Two prices

Take x and y in the same class X. When D(X) is empty, **both** budgets reflect unchanged to x and y, since the two old positions agree. For finite D(X) and a fixed y, choose

    c(y) = max { d(R,y) | R raw at a possible opposing end for X },

with empty maximum zero. The directed price d(r,s) is the least left budget of a join with no right bound. This maximum is finite by §1 and each end actually has class X. Then

    d(x,y) ≤ d(J(x),J(y)) + c(y).                                      (1)

At a least left price use the projected old comparison if the old positions agree. Otherwise the first x meets such an R. Use the [triangle rule](join-cost.md#1-what-changes-when-we-apply-f). A uniform bound on the indicated prices would also suffice in the infinite case. In (1) c can depend on the **spelling** y.

### Exact two-colour rule

For [the two readings](updated-calls.md#1-two-readings-of-the-same-term) at any closed zero A, one has

    J(P(z)) ∈ M(A)  iff  P(z) ∈ M(A) or D([P(A)]) ≠ ∅.                (2)

The first alternative suffices by composition. In the second take matched expansions with different old positions. Each expansion can be done openly with the variable payload in place by A123, normalizing indices. Fill with A and join corresponding payloads independently, marking the inserted A's on each side. The erased readings still agree with J(P(z)) by open reduction since A is a zero. All surviving marks are in different slots on the two sides, so no opposite marks can meet.

For necessity put the two open readings of a common witness below J(P(z)) by [successive open joins](updated-calls.md#1-two-readings-of-the-same-term). The concrete witness is β-equal to J(P(A)). Continue it to a finished forest by confluence and [cofinality](finite-without-return.md#cofinal-finite-forests). Every marked subterm is a **closed zero**. These can only occur inside payloads, since the other positions have the wrapper letter free, are binders, or belong to normal syntax. Thus both erasures are themselves finished forests, open reducts of J(P(z)). The [finished-forest factorization](finite-without-return.md#reading-a-finished-forest) gives the two expansions with their old positions. At each such position its open operand is a reduct of P(z). Substitution at A gives precisely the concrete vertex there, up to β. All print positions similarly give their own vertices. Different old positions imply the second alternative by §1. Otherwise restrict the two colours to their common operand to obtain the first.

## 3. A restriction on an arbitrary finite count

Take F closed with finite fixed count, at least two values and some input moved. This includes all hypothetical finite counts above one. There is a fixed class A such that **whenever** a closed program C satisfies C(F z) = J(z) openly for any literal A123 list, D(A) for that list is infinite. The same A works simultaneously.

In fact enlarge the [uniform threshold test](updated-calls.md#4-a-uniform-threshold-without-any-zero-hypothesis). Use its delayed fixed class A and fixed representative Y as there. Permit reading P(z) out of J(P(z)) whenever D([P(Y)]) is finite, paying c(P(Y)) by (1). On an unbounded sequence Xₕ of delayed solutions in A, the new rule preserves the estimate

    d(E(Xₕ),E(Y)) ≤ d(F Xₕ,F Y) + cost(E).

Thus for every finite budget there is still a common threshold for all late packet readings, with no derivation of z within the budget. In the case C(F z) = J(z) one would only have to pay for that open conversion and the new rule. These costs are fixed before choosing h, giving the assertion. In particular if D is finite everywhere, J itself has infinitely many fixed classes provided J is nonconstant. A closed zero cannot be fixed since the output exposes a binder.

### A limitation intrinsic to the kernel

Suppose D(X) is finite at every closed class X. Then the intersection of all ~ᵢ relations on closed classes is equality. Otherwise choose distinct X,Y connected in every tail. Take a simple path arbitrarily late and let i be its smallest index. Both endpoints of eᵢ connect to X using strictly later edges, using another path between X,Y if needed. This contradicts finiteness.

Consequently, if two total computable maps f,g on closed names respect β and satisfy J(f(x)) = J(g(x)) everywhere, then either f and g agree pointwise or both are constant modulo β. Indeed for a fixed cutoff k only finitely many tail components contain endpoints before k. Fix their partition nonuniformly. For an input x either the two results are connected in the tail or they are in a specific ordered pair of distinct components from this finite set. This follows by taking a path comparing them in the whole graph. The alternatives are disjoint, saturated and computably enumerable, by searching for β proofs and paths. Therefore just one alternative holds everywhere by [the waiting argument](equivariant-numberings.md#1-setting). If f,g differ somewhere, for every sufficiently large k this forces the same ordered pair of distinct components across inputs. Intersecting tails proves the claim.

For instance the kernel cannot be a strictly larger applicative congruence than β. Given any two identified distinct classes U,V, take f(x) = ⟨U,x⟩, g(x) = ⟨V,x⟩ with Church pairing ⟨r,s⟩ = λb.b r s. This limitation concerns the equivalence, separately from the choice of enumeration. Conversely injectivity alone puts no bound on D, since all diagonal pairs can be repeated cofinally.

## 4. One kernel and arbitrary base dynamics

Fix a computable sequence xᵢ of closed terms listing each syntax infinitely often. Let π₁,π₂ be the Church projections and use Church numerals as indices. Put

    cᵢ = ⟨π₁ xᵢ, ī⟩,                       cᵢ — xᵢ.                         (3)

Let K be the equivalence generated by β and these links on closed terms, without taking congruence closure. Every class of K is infinite by the distinct second projections. Every link preserves first projection, so K has infinitely many classes as well.

For each e and any fixed decidable predicate R(e,m,n) we build a literal A123 list Lₑ. Put

    Good(e)    iff    ∀m ∃n R(e,m,n),
    Jₑ(t)      = Lₑ(⟨0,t⟩),
    Bₑ(F)(t)   = ⟨F(π₁ t), Jₑ(t)⟩.                                     (4)

The numbers in tags are numerals. This is a uniform external construction on indices. No access to the syntax of an arbitrary λ-input is required. Each **nonempty** finite word of the Bₑ(F), allowing different e,F, has exactly kernel K. The periodic action is described in §6.

A theory here is any equivalence of closed terms containing β and respecting application on both sides, hence all closed contexts. For a theory T generated over β by any set of equations between closed zeros, the same kernel assertion holds modulo T with K formed over T. These particular theories preserve distinctions between normal forms. More generally a term equal to a normal form in T is already β-equal to it. Indeed a replacement of one closed zero by another cannot affect normalization to a given normal form. Replay the reduction outside surviving zeros, none of which can occur at the endpoint. Use confluence for β and repeat over a finite chain of changes.

### The prints

Use four kinds of addresses, interleaved effectively. The construction below specifies one infinite computable sequence of edges.

1. Print the links (3) with tag 0 on both ends.
2. At reserved addresses j print ⟨3,j̄⟩ — xᵢ, covering every syntax infinitely often.
3. Include the finite batches described below, each using tags 0 and 1.
4. Use a fresh ⟨3,j̄⟩ — I at any unused address j, with I the identity. Each address used with tag 3 as source is distinct.

Compute a nondecreasing sequence of certified initial lengths for Good(e), for example at time s take the greatest r ≤ s with each m < r witnessed by n ≤ s. These lengths are unbounded exactly on success. At each new unit of length release one finite batch candidate from a fixed effective enumeration. Output its finite list in full before the next one, using the remaining address stream after reserving the first two kinds. This can be done by concatenating the lists for each s in order with at least one filler per s, so that computing a given print never requires waiting for progress.

Use the [theory construction of Passive recursion §1](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory) with the following finite batch rule. A candidate consists of closed x,y,p,q, a requested closed function h and a finite derivation of x = y by application congruence from β, p = q and equations of form

    Jₑ(f x) = Jₑ(f y)                     for closed f.                   (5)

Check the finite proof, including any β witnesses, never the truth of its assumptions. Skip invalid candidates. For **each function in the proof premises (5) and the requested h** use a separate fresh index b and print both links

    ⟨0,f x⟩ — ⟨1,b̄,p⟩,                     ⟨0,f y⟩ — ⟨1,b̄,q⟩.            (6)

Triples nest to the right. These instructions are finite syntax operations. The actual Jₑ occurs in the certificates. Use [literal self-reference](contractive-tails.md#1-contracting-all-the-lists-together) with e as an external numeral. The enumerator takes the numeral of its template, computes the syntax of its self-application and of the two normal guarded endpoint programs from that syntax, and hence the literal Jₑ. It checks the indicated candidate syntactically and outputs the chosen closed endpoint via the term interpreter. This involves no test of an infinite condition. Every chosen link holds after applying Lₑ by A123.

**One batch in any theory.** If p = q holds there, all equations (5) used in that batch follow directly from the links (6) in that batch. Thus the finite derivation gives x = y in that theory. This needs no induction on other batches or on the progress of Good(e).

**All batches.** If Good(e), Jₑ is contractive in every theory T. More precisely, for any x,y, if x = y in the extension of T by all (5), then x = y already in T. A finite derivation uses only finitely many leaves in T. Pack these equations by Church tuples into one p = q true in T, using projections to recover its consequences. Use a trivial equation if none are needed. The resulting certificate occurs in some batch, giving the assertion. Single inputs suffice. The all-batches conclusion is used only on success.

## 5. Verification and the exceptional inputs

Orient a graph of distinct sources pointing to their assigned targets. Each vertex has outdegree at most one. Each undirected component has at most one sink or one cycle, with no cycle in a component with a sink. Indeed the forward orbits of adjacent vertices intersect, hence so do the forward orbits of any two vertices connected by a finite path. A finite undirected cycle uses one outgoing edge from each of its vertices, so is directed. These arguments cover loops and pairs of parallel edges.

Take T generated by equations between closed zeros, including β itself. By the [list kernel in T](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory), equivalence under Lₑ is exactly graph connectivity with vertices taken modulo T. Projections and the normal numerals separate the tags and the auxiliary indices.

First the tag 3 sources form a graph of the kind just described. No two vertices outside these sources can be joined by such edges. Moreover the parts attached to other tags have no cycles. For tag 1 a path from an input of tag 0 through these auxiliary vertices can only return by the same instruction index b. Crossing to the other side requires p = q in T, which gives x = y in T by the single batch argument. Its two tag 0 ends are then already equal in T. Thus all auxiliary passages can be removed. The remaining equivalence between tag 0 inputs is precisely K over T, proving the kernel assertion for Jₑ. The reverse direction uses just the links (3).

Equation (4) has this same kernel by first projection. In (3) the sources are pairwise distinct by their second projections. Each output of (4) is a sink for this graph since its second projection is a list label and cannot equal a numeral even in T. The label body has an infinite head computation, excluding a β-normal form. Two sinks in one component coincide. Thus each next letter is injective on the combined image of all the letters, proving the common kernel for words.

**The failure case in pure β.** A sink in (3) starts, with tag 0, in a component with no cycle before the batches are added. The tag 3 parts cannot change this. A failed condition adds only finitely many further edges. Thus at all such sinks X the set D(⟨0,X⟩) is finite, and it is empty except at finitely many sinks. Indeed only finitely many of their components can be touched. After the last added index the component of each such sink in that tail is acyclic, as it lies inside the unmodified component. Hence no later index belongs to D there. The order of the other edges need not be bounded. Call the touched sinks exceptional.

An input ⟨a,y⟩ with y a list label up to β is a sink since y is never a numeral. Consequently joins of the two equal Jₑ outputs on such inputs project at unchanged joint budgets to their arguments for nonexceptional inputs. For any fixed exceptional target spelling, (1) gives the directed comparison with a finite additive constant. The tag and both layers of pairing project to their fields at no cost since the literal head binders and bound heads are rigid.

## 6. Periodic points of words

Let W be a nonempty word of lifts applied in the order of a list of letters. Let F be the composite of the corresponding base operators. First projection intertwines W and F. A periodic point of W is a pair up to conversion since it is an output. Include the intermediate positions between letters on a return path.

### A successful letter

In any theory T, take a base point with Fᵐ a = a, m > 0. Use the m traversals of the word, with the known first coordinate at each position. The equations for the second coordinates have the form

    y_next = Jₑ(⟨a_current,y_current⟩).                                   (7)

A finite cyclic solution exists by the ordinary fixed-point theorem applied to the composition, filling the other positions successively. If one of the conditions succeeds, choose one such letter occurrence and compare two solutions at its incoming second coordinates x,y. In the extension by (5) their next values agree, by using f(t) = ⟨a_current,t⟩. Agreement propagates around the cycle to x,y. Contractivity in T now gives x = y in T, so the whole lift is unique at this return time. Use a common return multiple to compare any two periodic lifts of one base point.

Thus first projection is a bijection of periodic classes, preserving dynamics and every return time. In pure β it preserves exact periods. This rules out extra solutions on all closed inputs, with no assumption that a general input is a pair or has a normal form.

### No successful letter

Now work in pure β. Fix **any** m > 0 with Fᵐ a = a, including a proper multiple of the least period. Number the r positions of the expanded word of m traversals **backwards** modulo r. The letter with index i sends the pair at i+1 to the pair at i. Denote the known first components by aᵢ, and write

    Qᵢ(y) = Jₑᵢ(⟨aᵢ₊₁,y⟩).

We give closed programs Xᵢ(t), at all closed tags t, with Xᵢ(t) = Qᵢ(Xᵢ₊₁(t)). At any one position in the word the different traversals and inequivalent tags give pairwise inequivalent second components.

Use an integer h > 2 to be chosen below, r distinct normal r-ary projections bᵢ and h separate arguments I denoted by Iʰ. Use the [delay idea](stopping-printers.md#1-delaying-a-tagged-solution). Make Qᵢᵉ(R) a literal expression normal on a normal variable-headed R. Insert the pairs literally, including the input tag. Write the fresh list abstraction as

    λa.e f₀ f₀ g₀ 0̄ (a M) (e g₀ f₀ g₀ 0̄)

with M its tagged operand and generators as in A123. In each fixed aᵢ₊₁ replace every application recursively by e applied to the translated children. At e = I this restores aᵢ₊₁ by a fixed number of rounds, bounded independently of h and t. Denote this guarded constant by a′ᵢ₊₁. The list itself has only the two outer guards to remove, in one parallel round, if we keep a′ᵢ₊₁ unchanged.

    Bᵢ(v,e) = λt.Qᵢᵉ(v Iʰ v e bᵢ₊₁ t)
    N = λw₁ … wₕ v e k.k B₀(v,e) … Bᵣ₋₁(v,e)
    Xᵢ(t) = N Iʰ N I bᵢ t.

N is normal, the w binders unused. Head reduction gives the displayed guarded label at e = I with next argument Xᵢ₊₁(t), proving the equations. This first binder at the root is an actual list abstraction with two guards.

**Avoiding exceptional inputs.** Every exceptional hit in (7) fixes one incoming pair class and hence all the others by going around the word. There are finitely many such candidate cyclic solutions, independent of h. For each actual one choose fixed binder representatives Yᵢ of all its second coordinates.

Suppose a driver hits such a tuple. From a comparison at price p = d(Xᵢ(t),Yᵢ) the charged side must reach a binder. It must spend the first h dummy contractions in separate rounds. Until these finish the only possible other work is inside the tag. Discard the prefix through these contractions. Advancing the remaining source to the literal Qᵢ(Xᵢ₊₁(t′)) for the changed tag t′ is free by the parallel rectangle. Change the target from Yᵢ to Qᵢ(Yᵢ₊₁) at its fixed directed price. Apply (1) with the latter spelling's tagged operand, and project the pairs. This gives

    d(Xᵢ₊₁(t′),Yᵢ₊₁) ≤ p − h + C,

where C is bounded over the finite list of positions and candidates, independently of h. All input classes here agree, since the second coordinates at each position are the specified ones. Choose h > C as well. Minimizing p over those tuples and positions actually hit and **all tags** gives a contradiction. The tag t′ is still in the same class. Thus no driver uses an exceptional input. The choice of h is existential.

**Separation.** If a collision occurs, minimize the sum k+l of two budgets of a join between drivers at the same word position, with either different traversals or inequivalent tags. The minimum ranges over all positions, tags and traversals. At least one arm has spent all h dummy contractions. Otherwise both are pending with their last two arguments intact up to reductions of the tags. Agreement there forces the same selector and equivalent tags.

On each arm having spent all h discard through the last dummy step. On any other arm keep the original path. Push the head prefixes to the two guarded labels through the remaining rounds by [head projection](updated-calls.md#projecting-through-a-call). Their reducts are binders reached by head steps from the same endpoint. These binders must be identical by determinism. Removing the two list guards on each source adds at most one round to the **opposite** budget by the parallel rectangles. Keep the guarded constants a′. We have two literal labels for the same letter at total budget ≤ k+l−h+2.

Their input pairs are sinks, so the kernel calculation forces equality of the inputs. They are nonexceptional by the preceding argument. Joint projection therefore gives a collision of the next two drivers within those budgets. The shifted positions are still at the same letter of the word with the same distinction of traversals or tags. This contradicts minimality.

At a chosen word boundary the closed program t ↦ ⟨aᵢ,Xᵢ(t)⟩ consequently gives an injection into exact m-cycles for W, with different tag classes giving disjoint cycles. In particular at m = 1 a countably infinite family over any single base fixed class is obtained. The upper bound is countability of closed syntax.

## 7. Scope and next test

Fix (3) once, independently of the words. Choosing an always successful condition and one letter proves the spectrum assertion at the start. In fact the class of **operators with the fixed kernel K** contains representatives of every attainable periodic action up to the bijection of §6. Conversely such operators are ordinary closed terms. For the constant base the choice of e switches between exactly one periodic class and closed injections into disjoint cycles of every period. The two cases have the same kernels of all nonempty words, even modulo all the zero-equation theories of §4. As in [Stopping printers](stopping-printers.md), this gives Π₂ hardness for each fixed positive finite upper bound on the number of fixed classes, here within that single kernel. The Π₂ upper bound asks for a proof of coincidence between two positions in each proposed tuple one longer than the bound with fixedness proofs. If one also requires the kernel condition on arbitrary indices, equality of the two c.e. relations is itself Π₂.

This does not give a way of testing Good on the unknown **value** of a λ-input. The integer chooses a finite program. Nor does it follow that arbitrary changes to the links at a protected candidate can be ignored. A batch already validates all equations **used by that very batch** whenever its packed premise p = q holds in the theory. The delay merely avoids their finitely many exceptional input classes.

For an unrestricted hypothetical finite operator the criterion of §3 needs enough observations to recover the open input. If list positions recur with unbounded indices in D, the bound (1) has no guaranteed finite constant. Even a finite constant at each consecutive argument need not give a common bound along arbitrarily long packet updates. Can one make the releases depend on the candidate solution so that two different classes remain and every attempted escape still has to use a successful batch?
