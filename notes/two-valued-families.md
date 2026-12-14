# Two answers in every row and no computable choice

14 December 2026 · [A117](../research/approaches/A117.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698212133) · [Repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7699821855) · [Review](../reviews/A117.md)

## 1. One family, two realizations

Work on all closed λ-terms modulo β. A computable operation on classes is given by an algorithm on names respecting equality of inputs. A closed term implements such an operation by application. The converse can fail. A selector is a function of classes returning one of the specified answers at every parameter. We measure its computational strength using **any** oracle giving output names on input names, even when different names of one point get different names of the same answer.

There is a family S(x) of exactly two distinct answers for every closed x, with the following properties.

1. Two closed binary terms G and H are each jointly injective. At every x the common fixed classes of G x and H x are exactly S(x). Even their images intersect in exactly S(x). Each row separately fixes infinitely many classes.
2. One computable binary operation h on classes, also jointly injective, has **exactly S(x)** as the fixed classes of h(x,−). Each row misses a point and has no proper cycle. The very same answers work in 1 and 2.
3. Every selector computes the halting set, and the halting set suffices. Thus no closed binary term can have even a nonempty subset of S(x) as its entire fixed set at every x. This conclusion applies also with a closed decoder taking every fixed point to an answer at the given parameter.

In a second example, 1 and 2 still hold and there is one closed selector. **Every selector differing from it anywhere computes the halting set.** For this example a single closed realization would have to hide the second answer at every parameter from *all* computable invariant choices, including every closed fixed point combinator. We do not exclude such a realization.

These are ordinary results. They separate simultaneous equations, code operations and a single closed family on the same targets. They do not exclude an individual row or an operator with two different targets. We give a converse test for the unrestricted count in §7.

## 2. Parameters and slots

Use the [precomplete numberings](equivariant-numberings.md#1-setting) of A113. All equivalences on names below are computably enumerable (c.e.). Use finite terms with constructors r, bᵢ, and l(v,e,j,t), where v is another such term, e,i are natural numbers, t is 0 or 1 and j is 0 or 1 in the first example, only 0 in the second. Number the vertices computably and bijectively by natural numbers with r numbered zero. Give each vertex at most one outgoing edge.

* If φᵢ(i) converges, bᵢ points to the vertex with that number.
* If machine e halts on its own number, l(v,e,j,t) points to v.
* No other edges occur.

Take undirected connectivity as parameter equality E. The quotient is precomplete since bᵢ can point to the answer to any partial computation, by making a program ignore its argument. Different sinks remain different. Indeed two vertices are connected iff their forward paths meet, as in [A006](../research/approaches/A006.md#a-concrete-shift). Thus the numbering is nontrivial.

Start two slots (v,0),(v,1) at every vertex. We specify an equivalence on slots. Slot equality will imply E on the vertices. The fiber over a parameter consists of the resulting slot classes at **all** its vertex names. A rule simply collapsing both slots along every triggered leaf can fail. For example a bᵢ may point to a triggered leaf with parent bᵢ, closing a cycle. Gluing in order along the b edge and collapsing along the leaf edge would leave just one slot in that component.

### Protecting two slots

Enumerate the edges fairly, one at a time, ignoring repeats. Each current component has two live classes represented by the slots of its least vertex. For an edge between different components use these rules.

* For a leaf edge whose source component has **larger minimum** than the target component, glue both live classes of the source to live slot j of the target.
* In all other cases identify the two live pairs in order, zero with zero and one with one.

Do nothing when the components already agree. These are finite updates. After a merger the slots of the new minimum still represent two distinct classes and exhaust that component. In a final E-class let v be the least vertex. Its slots are never collapsed. Every other vertex in the class joins it at a finite stage. Hence the whole fiber has exactly two elements, including in an infinite component. In the second example the original slot zero of every vertex agrees with live slot zero, by induction.

A vertex waiting for its outgoing edge is a sink of the currently enumerated graph. Its two original slots still represent the live pair in order. Indeed the only way a source component loses its live pair is for its unique sink to supply the new leaf edge. This cannot happen to a component containing another sink. A component containing a directed cycle has no sink, by the forward meeting criterion.

Fix the final least v, e and j. Consider the two leaves l(v,e,j,t). If e never halts, each retains both its original slots. If e halts, each edge joining separate components collapses its source slots to slot j of v, because v is least even in the final component. At most one of the two edges can be internal when processed. Such an edge closes a directed cycle in the component of v. Thereafter it cannot contain another waiting leaf.

### Computing the halting set

In the first example use v = r and find j opposite the selector's side there by searching both output equalities with the oracle. In the second, for a nondefault selector choose a parameter where it differs from slot zero and use j = 0. These are fixed finite choices in a Turing reduction. For every e,

    e diverges    iff    at both leaves l(v,e,j,t) the selector
                         returns one of that leaf's own two original slots.       (1)

The right side has a positive search relative to the selector. At a triggered leaf whose slots collapse, the selector must agree with its value at v, so the test there fails. Run this search against the ordinary search for convergence. Conversely 0′ finds the least vertex of each class and hence can select either live side. This also supplies a selector different from default in the second example.

The same proof handles a nonempty subset of the two answers given as a finished finite list. Require invariance only of the subset, allowing repetitions and changes of order. In the first example pick j so some listed answer at r differs from slot j. In the second use a row where the list includes the nondefault. In (1) require **every** entry to match one of that leaf's slots. On convergence the collapsed leaf must retain an entry outside those slots.

The argument uses equality on outputs, never a presumed ability to tell two slots apart effectively. A noninvariant procedure on individual parameter **names** can always print a local slot.

## 3. Placing the answers in closed terms

Identify E with closed β-classes by [Lachlan's isomorphism theorem](../sources/README.md#computable-maps-of-β-classes), using the nontrivial c.e. precomplete numberings on both sides. Write x(v) for the image of v. The inverse on names is computable by positive search.

Use a different closed normal numeral for each original slot. Put terms convertible to that numeral in its slot class. In the second example put also the terms convertible to ⟨I,x(v)⟩ in the class of (v,0). Here and below brackets denote Church pairs with projections L,R. Use ordinary Church numerals with two initial binders, so none is such a pair. These blocks are c.e. uniformly in the original slots. They are equal or disjoint by §2, projection and confluence. By the [partition theorem](../sources/README.md#one-injective-transformation) a closed classifier D has exactly this kernel, comparing terms outside the blocks by equality.

Let P(x,y) say that y is the D-label of a slot above the parameter x. This is c.e. and saturated under β in both arguments. The two slot classes give exactly two y-classes. In the second example y₀(x) = D ⟨I,x⟩ supplies the default by a closed term. With one fixed k as below set

    S(x) = { ⟨⟨x,y⟩,k⟩ | P(x,y) }.

Testing for an original slot in (1) now takes just two β searches. Constructing an answer from a chosen vertex and slot is computable. Thus all claims about selectors transfer. In the first example a proposed closed operator W with a closed decoder d would give the selector x ↦ d x (Θ (W x)) for any closed fixed point combinator Θ. This contradicts (1). Even if this expression sometimes succeeds, its successes form a proper c.e. saturated predicate on x. Hence it fails at every sufficiently late [A083 zero](zero-return.md#3-one-sequence-chosen-before-the-maps). In the second example the same conclusion holds whenever it gives a nondefault success anywhere. The cutoff can depend on W and d.

## 4. The two closed injections

Use two distinct closed normal tags i = I, δ with δ = λx.x x. Following [A105](joint-images.md#2-one-exceptional-equivalence-class), let J identify just the single block of inputs w satisfying

    (L (R w)) (R (R w)) = R (R w),
    P(L (L (R (R w))), R (L (R (R w)))).

In other words on w = ⟨i,⟨g,z⟩⟩ test g z = z and P(L(L z),R(L z)). This c.e. saturated block has a member by taking g = I and z = ⟨⟨x,y⟩,I⟩ at any success of P. Let k be its common label. Define G,H by the two choices of i in the following fixed point construction. At parameter x let B be the resulting row.

    B z = ⟨⟨x,R (L z)⟩, J ⟨i,⟨B,z⟩⟩⟩.

A fixed point combinator supplies B uniformly in x. Output equality forces the same parameter. Within one row, equality of J-labels gives equal arguments or two fixed inputs, either of which gives equal inputs. Thus each binary map is jointly injective.

For any y take a fixed point c of

    c ↦ J ⟨i,⟨B,⟨⟨x,y⟩,c⟩⟩⟩.

Then ⟨⟨x,y⟩,c⟩ is B-fixed. Projection separates all different y. When P(x,y) holds, acceptance now gives c = k, so every proposed answer is indeed fixed in both rows. Conversely a common output cannot come from equal arguments to J because the tags differ. Both inputs must be fixed and pass P on their projected coordinates. Thus both equal the common output and it belongs to S(x). This proves assertion 1, even with arbitrary positive powers of the two rows since taking powers can only shrink images and preserves every common fixed point.

## 5. The single injection on codes

The following construction works for any c.e. saturated P with every section nonempty. Use words of closed term names followed by a terminal. A terminal is either an anchor a for a certified pair (x,y) in P or a waiting symbol bᵢ. Identify anchors with equal parameters and equal answers, regardless of certificates. Write p(a) for the parameter of an anchor. Use a computable coding of valid names, including a certificate with each anchor. Impose the following equations in all prefix contexts, taking the equivalence generated by them and allowing equal letters to be interchanged at corresponding positions.

* a = p(a) a for every anchor.
* bᵢ = w t if φᵢ(i) outputs the code of word w with terminal t.

Use a total decoding of numbers. The second rule gives precompleteness, also after the next identifications. In the partial deterministic graph of terminals the latter equation gives an edge from bᵢ to t carrying word w. Anchors are sinks. Consider a directed simple cycle of waiting symbols. If the concatenated word is nonempty and all its letters equal one parameter x modulo β, identify its least vertex with **one** anchor above x. Choose once per cycle, for example by searching from the first letter starting at the least vertex, using a fixed search order for a P certificate. This is a c.e. rule. It requires no test for distinct parameters or for failure of homogeneity. It makes every vertex on this cycle equal to that anchor, by following the cycle to the chosen vertex and absorbing the letters. A zero-length cycle receives no such rule.

### Equality and periods

A terminal whose forward path reaches an anchor or such a collapsed cycle ends at one anchor class. Follow the path to append the successive words, then delete the maximal final string of letters equal to the anchor parameter. The result is a word of classes followed by one anchor class. This is a mathematical normal form. It is independent of any extra laps of the cycle and unchanged by the defining equations, including in prefix contexts. Each name equals a representative of its form. Two different anchor classes thus stay different, even if many components end at one of them.

Elsewhere two names agree exactly when their forward paths can reach the same terminal with coordinatewise equal accumulated words, including the initial prefixes. Indeed the forward meeting criterion applies to the graph with words of classes included in its vertices. No anchor equation or collapse crosses this part. A divergent bᵢ with empty prefix cannot equal any positively prefixed term, since accumulated length never decreases and its own path stops immediately.

Let h(x,u) prepend x. Suppose two outputs agree. In the first part of the graph, a nonempty resulting normal word still has the added first letter. Cancelling it recovers the input form. An empty result forces the input to be the same bare anchor and the added letter to be its parameter. Elsewhere cancel the leading letters at the meeting. Thus h is jointly injective and misses a point.

On the anchor part, prefixing x a positive number d of times returns to the original point exactly for a bare anchor over x. Elsewhere, return would give a meeting of w t with xᵈ w t, with the latter notation meaning d prefixed copies of the letter. Both paths follow the same terminal sequence. The unprefixed side must take more steps, since its word has to gain d more letters than the other. The extra segment is a closed walk of word length d. Count letters unequal to x in the two equal accumulated words. The shared part contributes equally, and the extra d letters on the prefixed side are all x. Hence every letter on the extra walk equals x. The walk consists of full turns round a positive homogeneous cycle, already collapsed. This is impossible in this part. There are no other periodic classes.

### Matching the prescribed answers

Map every anchor above (x,y) to ⟨⟨x,y⟩,k⟩. This is a c.e. partial isomorphism for equality, with nonempty complements on both sides by the divergent terminal and I, respectively. Both spaces are nontrivial c.e. precomplete numberings. [Shavrukov, Theorem 2.6](https://eprints.illc.uva.nl/id/eprint/1336/1/ML-1993-12.text.pdf#page=14) extends this match to a computable isomorphism of the spaces, as in [A113](equivariant-numberings.md#3-what-this-does-and-does-not-preserve). Conjugate the second input and the output by this single isomorphism, keeping x unchanged. The resulting binary operation on closed β-classes has the fixed points claimed in 2. Its action on names need not be application.

## 6. Comparing two certified answers

For either example the following problem is as hard as the halting set. Given two certified answers **in the same row**, do they agree? Use the two original slots at l(r,e,0,0), converted to the terms in §3. The two certificates can be found by positive search. Both are valid whatever e does. Since r is the global minimum and a permanent sink, this leaf can never close a cycle. The two answers agree exactly on convergence. The converse bound follows by enumerability of β.

In particular any oracle giving a finished finite list of valid answers covering both classes at every row computes 0′. With such a list, enumerate equalities within the list and with the two answers under comparison until there are just two connected components. At that point the partition is exact. This argument does not require invariance of the lists or a uniform bound on their lengths. It does require validity of all their entries. Conversely 0′ suffices to find the two answers by positive enumeration and inequality checks.

Two consequences follow.

* A c.e. test soundly certifying inequality of two answers in one row must miss all such pairs at every sufficiently late A083 zero. Otherwise the c.e. predicate on the parameter asking for some equivalent parameter name and some two answers passing the test would hold everywhere. A search would then supply finished lists.
* Fix a reference row of h. Every other row is computably conjugate to it by [A113](equivariant-numberings.md#2-extension-theorem). But an oracle supplying conjugacies from the reference row to every row computes 0′. Apply them to its two fixed names. Conversely 0′ suffices even to print ordinary program indices for the conjugacies. Choose the two destination fixed names with that oracle. Use the same missed point from §5 for each row. The A113 construction then uses just the row programs, a finite matching of the two fixed names on each side and a missed point on each side. No other periodic points need matching.

## 7. What the unrestricted count would give

For every positive finite n the following are equivalent.

* There exists a closed F with exactly n closed fixed classes.
* Some closed jointly injective binary B has exactly n fixed classes per row, and n closed selectors list them without repetitions at every parameter.

Indeed, given F put Tₓ z = ⟨x,F (R z)⟩. The fixed points of Tₓ are exactly ⟨x,a⟩ for F-fixed a. Take B x = U Tₓ with [A116](period-amplification.md#1-the-result)'s single U and key k′. The first component of every output has first projection x, so joint injectivity follows from row injectivity. The answers are exactly ⟨⟨x,a⟩,k′⟩. Use one closed selector per a. Conversely use any row. The same equivalence holds with the selector requirement dropped.

This particular B has a stronger property. **Every** computable invariant selector is one of the n listed selectors as a map on classes. Project out a. This is a computable invariant map with finite range. It must be constant. Otherwise prepare a [waiting name](equivariant-numberings.md#1-setting) for the input, search for which of the n outputs is given there, and instruct it to denote a known input giving a different output. With two inputs giving different outputs one of the two always suffices. This contradicts invariance.

For n ≥ 2 there is also an exact description of the oracles computing a selector different from every listed selector for this B. They are precisely the oracles computing a binary diagonally noncomputable function d, meaning d(i) is a bit different from φᵢ(i) whenever the latter converges.

* A nonlisted selector gives a nonconstant finite coloring of the closed classes by the index of a. Determine this index by positive search and coarsen to two colors, retaining known inputs of opposite colors. Give a waiting input the instruction to copy the input of color φᵢ(i) if that computation outputs a bit. Flip the color of the waiting input to obtain d(i).
* Conversely start with two prescribed inequivalent inputs of opposite colors. Process every remaining syntax code in order. At each step prepare a program that ignores its argument and searches for an equality of the new input to any previously colored one. If found, output the opposite of the old color. Use d at the program index as the new color. All earlier matches agree by induction, so the assignment respects β. Selecting between the first two listed selectors by these colors works.

Consequently the uniform choice obstruction cannot exclude the count merely from joint injectivity and the number of answers. A positive example would also give a family with enough selectors. In the second example of §1, a single closed family with the prescribed fixed sets would solve the count while forcing every computable invariant selector to coincide with the default. Can one realize that example by one closed family, or does having exactly two solutions in every row force two computable invariant selectors to disagree somewhere? [Q001](../research/questions/Q001.md) remains open.
