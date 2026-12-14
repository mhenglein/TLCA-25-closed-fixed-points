# Closed operations on a tree of repeated responses

14 December 2026 · [issue 116](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/116) · base `8e19367dbd097a75126565450ca31e2ef15b0484`

## Plan before proof

Resolve [C016](../research/claims/C016.md) at n = 1 in the
[original calculus](../research/problem.md). Fix any classifier
having the exact kernel and the data equation. Start from the
[tree test at issue 114](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0f9fdf57622960edf64b289aee7e6374f7dd9d0/notes/zero-return.md#7-following-every-returned-argument-at-unbounded-depth).
Its obstruction on incomparable raw terms also works for algorithms
on codes, where we already have a positive control. Test the extra
power of a closed map applied to its own response and to hidden
inputs built from responses. Compare its action when a node is
fixed to a datum, when two slots share an input, and when an
assignment is delayed arbitrarily far. Check for a forced
observation that fails on a prescribed finite tuple, or a way
to build compatible requests using these equations.

Check any proposed maps on every closed input including unsolvables.
Keep the count on data separate from the count on all inputs. Use
the partial constructions and the [delayed hits](finite-return.md)
to test for false positives. Check critical stable implications in Lean.
Separate ordinary proofs from formal results. Bounded failures
remain UNKNOWN. Exclusion at this kernel would leave Q001 open.

## 1. Result

**C016 at n = 1 stays open.** The tree test now distinguishes
a closed operation from some algorithms on syntax, for every
classifier with the exact kernel.

* Suppose a closed map returns the first label on every datum and
  returns some label on every slot input. Start from a sufficiently
  late root of [#114 §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0f9fdf57622960edf64b289aee7e6374f7dd9d0/notes/zero-return.md#3-one-sequence-chosen-before-the-maps).
  Use the two raw arguments of each answer as the next two vertices.
  Equate vertices according to **any** partition keeping siblings
  apart. The least closed applicative congruence makes exactly the
  requested identifications on vertices. On labels of pairs from
  the vertices and the eⱼ, it preserves the prescribed kernel
  **if and only if** equivalent parents have equivalent left children
  and equivalent right children.
* There is a total algorithm on syntax giving both right answers
  on every datum, and a pair of opposite labels on every closed
  input. At sufficiently late roots its trees preserve that same
  kernel for **every** partition, even one identifying just a parent
  with its left child. This rules out even two correct answers by
  one closed term at distinct vertices. The term can be chosen
  after seeing the two vertices. Either orientation of each
  answer is allowed.
* The algorithm can extend **any** compatible computably enumerable
  partial assignment on top of the data that leaves one slot input
  unassigned. There is a version for arbitrary closed inputs at the end of §5.

The first result needs only one of the proposed maps. Both results
concern the original β-equations. Extra equations serve as tests of
their consequences. The failure of a kernel in an extension does
not refute its exactness in β.

### Terms and assumptions

Use finite untyped terms up to bound renaming. All terms supplied
as arguments are closed. Write = for β-conversion and use fresh
binders in abstractions. There is no η-rule. Application associates
to the left. Use

    K = λx y.x,     K′ = λx y.y,     ⟨x,y⟩ = λs.s x y,
    eⱼ = λx.x(x(…x)) with j+1 copies of x,   I = e₀,   δ = e₁,
    W = λu a b z.z (u u b a),      T(a,b) = W W a b,    L = λx z.z x,
    X(x) = T(x K,x K′),           p* = (v,u) for p = (u,v),
    c(p) = C ⟨u,v⟩,               Z(p) = T(c(p),c(p*)),   D = { Z(p) }.

Fix **any** closed C. Assume c(p) = c(q) iff p E q. Here E compares
the two coordinates, collects all diagonals into one block and
joins (I,δ) with (δ,I). Nothing else is joined. In particular E
respects reversal. [Slot recovery](../formal/FrontierResearch/Slots.lean)
says T reflects equality in both arguments, and L T(a,b) = T(b,a).

First for M means M Z(p) = c(p) for all p. A step at x has children
a,b if M X(x) = c(a,b). Number the root 0. The children at i have
numbers l(i) = 2i+1 and r(i) = 2i+2. A prefix of size n here has the
vertices 0 through 2n and steps at i < n. This includes n = 0.
Write xᵢ for its raw terms. A complete tree has every step. Separate
maps Mᵢ with First are allowed up to the necessity argument in §4.

If First holds and M returns a label on each X(x), a complete tree
exists at every root. One can search for each next pair by enumerating
conversion certificates. For the late roots in §2 all vertices are
zeros (terms with no abstraction reduct) and all different, by
[#114 §7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0f9fdf57622960edf64b289aee7e6374f7dd9d0/notes/zero-return.md#7-following-every-returned-argument-at-unbounded-depth).
Thus each child pair is in a singleton E-class. For fixed M the
tree is unique up to pointwise conversion. We also obtain separation
directly below.

### The two tests

A theory is an equivalence on closed terms containing β and
respecting application in both places. The least such theory
containing specified equations has finite derivations, as in
[Ground.Gen](../formal/FrontierResearch/RawChange/Ground.lean).
Use P for the theory generated by equating all T terms. Distinct
eⱼ stay distinct there. In fact P-equivalence to eⱼ implies
β-equivalence to it by `Ground.exactWitness`. If First holds,
all labels are P-equivalent by applying M to the data.

Write s(i) for a natural number naming the block of address i.
Every partition has such a naming. We need no algorithm for s.
Define two conditions

    Split    s(l(i)) ≠ s(r(i)) for each i,
    Stable   s(i) = s(j) implies s(l(i)) = s(l(j)) and s(r(i)) = s(r(j)).

In a prefix check these only on expanded parents. Put Gₛ equal to
the least theory adding xᵢ = xⱼ whenever s(i) = s(j).

The atoms are the addresses and a separate copy of the indices of
eⱼ. Interpret an address by xᵢ and the other kind by eⱼ. Their
intended names are respectively the block number and the witness
index, keeping the two kinds disjoint. Write Eₛ for the formula
of E on atom pairs using equality of names, with the exceptional
indices 0 and 1 in the witness copy.

1. The raw test requires equality on atoms exactly for equal names.
2. The label test requires equality of the labels of atom pairs
   exactly for Eₛ.

The forward implications from intended identifications always
hold in Gₛ. Use congruence for equal coordinates and the β-equations
for the diagonal and the special block. The tests ask whether any
extra equalities follow.

## 2. Forcing values on a finite prefix

A positive test is a computably enumerable predicate on closed
syntax invariant under conversion. Fix once for all the sequence
of zeros wₕ from #114 §3. Every positive unary test missing a class
fails on all sufficiently late wₕ. The binary version holds on
**all** pairs of distinct sufficiently late indices whenever the
test misses a tuple. The cutoff may depend on the test. This uses
the ordinary proof there. The roots are chosen before C.

We use [totalization and self-reference](../sources/README.md#simultaneous-labels-and-retraction)
as in [A017](../research/approaches/A017.md#the-code-calculation).
A closed term z can be supplied to a search as its own syntax so
that if the search returns a closed term b then z = b. To implement
this, apply the recursion theorem to a program ignoring its runtime
argument and using the closed totalization of its index on itself
for z. No assumption about the value on divergence is needed.

Define a third observation and a parent with address tag h and
arbitrary visible value d by

    κ = λu v.I,      see(x) = (x κ) K,       tag(x) = (x κ) K′,
    B(h,d,a,b) = λs.s (λz.c(a,b)) (λz.c(b,a)) ⟨d,T(eₕ,I)⟩.

Write D′ = ⟨d,T(eₕ,I)⟩, p = c(a,b) and q = c(b,a). The third
argument remains after K or K′ selects a constant function.

    B K  → K  (λz.p) (λz.q) D′ →* (λz.p) D′ → p,
    B K′ → K′ (λz.p) (λz.q) D′ →* (λz.q) D′ → q,
    B κ  → κ  (λz.p) (λz.q) D′ →* I D′ → D′.

Thus X(B) = Z(a,b), see gives d and tag gives T(eₕ,I). The two
constant functions are explicit in [pack and select](../formal/FrontierResearch/TreeReturn/Codes.lean).
Different h give different terms by slot recovery. No B equals
any eⱼ. Indeed tag(eⱼ) I = I for every j, whereas tag(B) I
is T(I,eₕ). If one T were I, every T would be P-equivalent to I,
hence equal to I in β, contradicting recovery. Parents with
P-equivalent d are P-equivalent whenever First holds. All their
other varying arguments are labels or slot terms. Abstraction of
the fixed template gives the needed closed context.

### A table may contain a cycle

Take any finite assignment s satisfying Split and Stable on the
prefix. For each occupied block k with an expanded member choose
f(k),g(k) to be its two child blocks. These are well defined.
For all other states choose arbitrary indices in the same finite
table. Include unused numbers up to the maximum as needed.
Given any closed dₖ solve

    bₖ = B(k,dₖ,b_{f(k)},b_{g(k)}).

Use one β-fixed point of the function building the entire tuple
from the projections of its argument. The projection at k gives
the equation. This is an effective construction even if f(k) = k.
It needs no assertion of uniqueness. Put yᵢ = b_{s(i)}.

Suppose the actual root x₀ equals y₀, the steps hold, and at each
expanded i we have the particular certificate

    Mᵢ Z(y_{l(i)},y_{r(i)}) = c(y_{l(i)},y_{r(i)}).

Then xᵢ = yᵢ throughout. At a matched parent the step and certificate
equate the two labels. The prescribed children have different tags
and neither equals an eⱼ. Exactness forces both coordinates to
match. Induct down the prefix. In particular the reasoning needs
only finitely many certificates of First.


## 3. The raw and label tests on complete trees

Assume one closed map with First exists. Fix that map throughout
this section. It justifies the P-equivalence of labels even when a
search has found only partial certificates for the maps at vertices.

**Theorem.** For sufficiently late roots wₕ, every complete tree of
steps by maps with First has both properties below. Both hold even
with the extra equations

    see(xᵢ) = ⟨e_{s(i)}, t_{s(i)}⟩

for any family of closed tₖ, chosen after the tree.

* The raw test passes for **every** s, even after adding all of P
  to Gₛ.
* The label test passes in Gₛ whenever s satisfies Split and Stable.
  Here do not add P.

**Proof.** For each bullet search on a candidate root for a finite
prefix, a naming of that prefix and values tₖ for its blocks,
and the following evidence.

1. Give step certificates, allowing any closed representative of the
   root up to conversion. Supply the particular data certificates
   of §2 for the prescribed prefix below.
2. Give a derivation of an unintended equality using the allowed extra
   equations on the prefix. The endpoints are interpreted atoms in the
   first case and labels of atom pairs in the second. Their intended
   names disagree or their pairs fail Eₛ, decidable finite tests.

For the raw test give every address i its **own** state i in the
table of §2, irrespective of s, with visible value
dᵢ = ⟨e_{s(i)}, t_{s(i)}⟩. For the label test check Split and Stable
on the prefix and use the states s(i), with dₖ = ⟨eₖ,tₖ⟩.
In both cases the search can form all prescribed terms before
asking for their data certificates. The search uses two lists
of terms. Its derivation refers to the actual xᵢ. The particular
data certificates refer to the prescribed yᵢ. The search **does
not require** x₀ = y₀. This defines two positive unary tests.
Arbitrarily large prefixes, maps, states, derivations and closed
values are allowed in the same searches.

Each test misses a class. Let z search for its own acceptance.
On success return the prescribed root y₀. Then z = y₀ and the
propagation in §2 identifies all actual vertices with their
prescribed terms in β.

* In the first search all the extra equations now hold in P.
  Parents in a common s-block have equal visible values and so
  are P-equivalent by §2. Each see equation already holds in β.
  Thus adjoining the prefix equations to P leaves P unchanged.
  Vertices in different blocks remain different by the first projection
  of see and separation of the eⱼ. No vertex can equal an eⱼ in
  P since this would already hold in β. This contradicts the
  derivation on atoms.
* In the second search all the equations now hold in **β**.
  The actual vertices have exactly the intended equalities by
  the table and the address tags. They differ from every eⱼ.
  Exactness of C contradicts the derivation on labels.

Neither search can succeed at its z. Apply the sequence property
twice. Maps with First supply every requested data certificate.
Any derivation from infinitely many generators uses only finitely
many of them. Enlarge the prefix to contain their addresses and
the addresses at the endpoints. Restrict s and t to that prefix.
This justifies one cutoff for all depths and even noncomputable
partitions and values. Dropping the extra equations only weakens
the generated theory. This proves the theorem.

One consequence is that no closed program recovers even one chosen
vertex from other vertices and arbitrary slot terms **uniformly at
two different target positions** if all corresponding vertex inputs
can be equated without joining the targets. Indeed choose that
partition, add P and apply congruence. This argument also permits
one target to be an ancestor of the other.

## 4. Necessity and two controls

Now use a single closed M throughout. The raw and label tests use
only its first response. In every theory R we have

    xᵢ R xⱼ  implies
    c(x_{l(i)},x_{r(i)}) R c(x_{l(j)},x_{r(j)}).

Apply the same closed operation λx.M X(x) and the two step
certificates. If the label test holds in Gₛ and Split holds, equal
parent states therefore force equivalent child pairs by Eₛ. Their
members are vertex names, so the special block cannot apply.
Split excludes the diagonal. Hence Stable is necessary. With §3
this proves the equivalence in §1. The same necessity holds if
the additional see equations are included.

For the first control name the root 1, every left child 1 and
every right child 0. Split and Stable hold, so identifying all
equal states preserves the label test. This includes x₀ = x₁.

For the second control identify **only** x₀ and x₁. The raw test
still passes. The two first labels at the root and its left child
agree in that extension even though the ordered pairs of states
are (0,2) and (3,4) when state 1 is renamed 0. They fail Eₛ.
Adding further equations, as in the first control, can restore
agreement with the formula by identifying more raw arguments.

The first control also shows why the result does not contradict
the original equations. Split and Stable include the discrete
partition. No unwanted kernel identification in β follows from
the second control.

Split matters to the necessity proof. At n = 2 consider the five
states (0,0,0,1,1) in address order. The two expanded parents
have the same state and their child pairs differ. Yet (0,0) and
(1,1) are both diagonal. This passes the forced label comparison
without Stable. It makes no claim about all consequences in Gₛ.

As a finite check, enumerate states in address order starting at
0 and allow each next state from 0 through one above the maximum
so far. This lists each partition once. For n = 0,1,2,3,4 the
counts satisfying Split and Stable were 1,3,21,249,2935. For Split
with Stable false the counts were 0,0,6,160,6154. For each of these
prefixes I checked two formulas in Python 3.12. The number of
distinct (state, child pair) rows equals the number of expanded
states iff Stable holds. Under Split the forced Eₛ comparisons
give precisely the same test. These counts check only the finite
conditions. They do not test β-conversion.

## 5. A total algorithm that no closed map matches twice

Here no map with First is assumed. A rule q on syntax is compatible
if it relates inputs Y to pairs p by a computably enumerable graph
and any two answers at convertible inputs are E-related. Require
all the data instructions q(Z(p)) E p. This is possible by exactness
and recovery. Start, more generally, with any compatible graph
containing those instructions.

Fix a nonconstant closed operation H, with some H a outside the
domain up to conversion. For the main result use H x = X(x).
With just the data instructions a suitable a is the Church pair
of c(I,I) and c(I,δ). If X(a) were a datum, the first label would
force a diagonal and its reverse could not have the second value.
H is nonconstant by recovery.

**Theorem.** There is a total computable extension q up to E. In
each tree take the children of x to be any pair E-related to q(H x).
For all sufficiently late roots wₕ the label test passes on these
trees for **all** s without Split or Stable. In fact one closed
term J can satisfy

    J xᵢ = c(x_{l(i)},x_{r(i)})   or   J xᵢ = c(x_{r(i)},x_{l(i)})

at **at most one** position in the whole forest of sufficiently
late roots. The cutoff precedes the choice of J. This also rules
out J acting on H xᵢ by composition. A finite list of m such terms
can cover at most m positions.

### Construct one computable tree first

Write νᵢ for the normal Church numeral and let uᵢ = z νᵢ for one
self-referential z. Choose b,d with H b ≠ H d in β. Use conversion
saturation for the original graph's domain. Let z run the following
parallel searches on its own syntax by dovetailing bounded steps.
Take the first win, breaking ties by the order below (in particular
3 before 4), then by certificate code.

1. If H uᵢ is in that domain, return λv.a.
2. If H uᵢ = H uⱼ for distinct indices, return a function on the
   numerals giving b at i and d at j.
3. If z has an abstraction reduct, return Ω = δ δ.
4. If there is a derivation identifying two labels whose atom
   pairs fail Eₛ on a finite prefix of the uᵢ for **any** s,
   allowing the see equations of §3 with any finite t, return
   a function on the numerals giving at each index i of the prefix

       B(s(i), ⟨e_{s(i)},t_{s(i)}⟩, I, I).

Each outcome is a closed term. Finite case distinctions use Church
numerals. Only positive evidence is sought. In particular 4 checks
a finite derivation and failure of Eₛ on names, with no step or data
certificates required. It imposes no equations from P.

Wins 1 and 2 contradict the choices of a and b,d. Win 3 contradicts
confluence since Ω has only itself as a reduct. On win 4 all equations
of the derivation hold in β on the displayed terms. Their equalities
are exactly the states and none equals any eⱼ. Exactness refutes
the derivation. This time we are prescribing numerical entries of
one function directly. The only check is the implication from
derived label equality to Eₛ on those entries. There is no q yet,
and the displayed B terms need not give steps to the other entries.

No branch can win, by its own contradiction. In particular, if z
had an abstraction reduct, a certificate in 3 would eventually
force some win, possibly an earlier one in another branch. So z
is a zero. Hence every uᵢ is a zero, since a zero cannot consume
an argument.
Distinct indices give different classes by 2. The H uᵢ are all
outside the original domain. The label test succeeds for all s on
the uᵢ, by finite use. Add the countably many instructions

    q(H uᵢ) E (u_{l(i)},u_{r(i)}).

The graph is still compatible. The original graph includes the
data and the new inputs are disjoint from it and one another.

### Complete the graph

Use the [earlier input calculation](../research/approaches/A017.md#the-code-calculation).
Enumerate closed syntax Y₀,Y₁,… effectively. For each j totalize a
search for an instruction at a convertible input or for Yⱼ = Yₖ
with k < j, returning the instructed Church pair or the term already
constructed at k. In detail, the totalizer gives closed syntax Nⱼ
even if the search runs forever. Compute these codes recursively
in j using only the codes Nₖ for k < j. Output the ordered pair
q(Yⱼ) = (Nⱼ K,Nⱼ K′), encoded when needed as ⟨Nⱼ K,Nⱼ K′⟩.
The term Nⱼ itself need not be a Church pair. If the search later
succeeds, Nⱼ is convertible to the result of that search. No
decision that the class will remain unassigned is involved.

On an instructed class every search succeeds, and induction down
earlier pointers proves the required E-class. On an uninstructed
class every later name points down to the least name, whose
totalization is still a closed term. Thus q is total, computable
and invariant up to E.

In particular the entire tree at u₀ is forced up to conversion.
Each pair of prescribed children is distinct and consists of zeros,
so every such pair belongs to a singleton E-class.


### Transfer to all late roots

Now search at an arbitrary root for both a finite prefix following
the completed q on H up to E and a violation of **item 4 of the
search in §5** on those same vertices. The test ranges over all
ordered pairs of atoms on both sides of the proposed label
equation. In particular, at two positions choose the order of the
children independently on each side. All four choices occur. The
search is a positive unary test.
At u₀ every such prefix is pointwise convertible to a prefix
of the uᵢ. Changing representatives preserves the extra equations
in the generated theory and the derivation at its endpoints. Thus
the test misses u₀. The sequence property gives the stated result
on the entire tree at every sufficiently late wₕ.

In particular, use the discrete partition. A diagonal or special
child pair would have the label of (I,I) or (I,δ), respectively,
against the label test. Thus each child pair lies in a singleton
E-class. For a fixed q the tree at each late root is unique up to
conversion, by induction on the address.

Here is why this prevents two hits. For i < j join just i and j,
naming the joint class i. If J succeeds at both vertices then
the two labels in the chosen orders agree in that extension by
congruence. The children of j have distinct states larger than
both indices and larger than either state at the children of i.
Thus the pairs cannot agree in either order, cannot both be
diagonal and do not involve the special indices. The label test
forbids this. This argument includes i and j that are siblings,
since it only needs the children of j to have different names.

To include two different roots, use the positive binary test that
two finite q trees have a common J succeeding at one position
in each tree, allowing a different choice of orientation at each
position. It misses the tuple (u₁,u₂). Indeed those two prescribed
subtrees of u₀ have disjoint addresses, where the preceding argument
already excludes two hits. Apply the binary sequence property and
take the larger cutoff. This proves the assertion about the forest.

### What the control establishes

For the slot operation H = X the assignment passes the earlier
zero and distinctness tests on the same late roots. The proof of
[#114 §7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0f9fdf57622960edf64b289aee7e6374f7dd9d0/notes/zero-return.md#7-following-every-returned-argument-at-unbounded-depth)
applies with the positive step q(X(x)) E (a,b). At a prescribed
datum the rule gives the correct E-class, enough to force both
children in the singleton case. The raw test in §3 works for the
same reason when C has some map with First. The algorithm fails
the **necessity** in §4 for implementing these answers by one
closed map.

For H equal to the identity the construction in §5 needs just
one missing closed class anywhere. This addresses even partial
graphs covering all the slots. Completion can therefore fail
to admit a closed implementation after any proper compatible
computably enumerable prescription extending the data. This is
existence of a bad completion. It says nothing against a different
completion using the very same initial instructions. The choices
of missing class and distinct values need not be effective from
an index of the partial graph. For the data graph alone and H = X
all the initial choices can be made effectively from C.

## 6. Reversal, counts and the remaining gap

For a genuine C016 solution assume First for U and at **every**
closed Y assume U Y = c(p), V Y = c(p*) for some common p.
At Y = Z(q) exactness forces p E q and p* E q*, hence
V Z(q) = c(q*). Put R Y = T(U Y,V Y) and F Y = L (R Y).
These are closed operations. R fixes D and has image D. F maps
every input into D and acts there by reversal. Hence F² = R and
F³ = F pointwise. A fixed class lies in D and corresponds exactly
to a pair p with p E p*. The only two are Z(I,I) and Z(I,δ).
This uses neither solvability nor normalization of the input or
the slots. [Projection.fromLaws](../formal/FrontierResearch/Projection.lean)
already checks the conditional count.

For the algorithm in §5 take the functions on codes giving
c(q(Y)) and c(q(Y)*). All the same value equations and the count
of two hold for the induced operation on classes, by exactly the
same argument. These functions cannot be the required closed
maps. Even a closed representative of the induced R or F would
supply a label by postcomposition with a map with First, if one
exists. For R use that map directly. For F it reads the opposite
label, also forbidden by §5.

The [closed control at #114 §7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0f9fdf57622960edf64b289aee7e6374f7dd9d0/notes/zero-return.md#7-following-every-returned-argument-at-unbounded-depth)
still gives actual steps everywhere on **one** computable tree
with vertices Ω νᵢ. It has infinitely many fixed classes outside
D, as shown there. In particular a successful check of one entire
tree is insufficient. There is no conflict with §5. That control
chooses C after choosing its tree. Our construction chooses a tree
after C and protects the full label test even on the extra
equation joining only two vertices.

The attempted contradiction was to identify two parents while
keeping all the relevant raw arguments separate. The raw test
allows it, yet the return itself supplies an extra label equation
for that very partition. The cyclic prescription only protects
labels when child names are consistent. Using the stronger test
from §5 for an arbitrary return would assume the missing step.
Nothing here shows that every compatible total rule has the
extra freedom of the particular rule built there.

A next question is whether one can construct an effective assignment
extending the data whose **two** labels respect every added closed
equation. For Y,Y′ test that both answers agree in the theory
generated by Y = Y′. This condition is necessary for closed maps.
It already fails for the completion in §5. Pairwise agreement
in these theories alone has not been shown sufficient. C016 at
n = 1 and [Q001](../research/questions/Q001.md) remain open here.


## 7. A two-input test for the remaining question

Suppose C is exact and M has First. We can reduce the last
question of §6 to a test on consecutive roots. Ask for a total
computable compatible rule q containing the data instructions.
For Y and Y′ let A(Y,Y′) mean both

    c(q(Y))  ≡ c(q(Y′)),       c(q(Y)*) ≡ c(q(Y′)*)

in the theory generated by Y = Y′. Equivalently the corresponding
label equalities hold in every theory identifying the two inputs.
Write A_q for this predicate. Compare the following conditions.

1. There exists a rule q with A_q(Y,Y′) for all closed Y,Y′.
2. There exists a rule q with A_q(S,S′) for all slot inputs S,S′.
3. There exists a rule q with A_q(X(wₕ),X(wₕ₊₁)) for infinitely many h.

Each line uses one rule, fixed before choosing inputs or h.
Different lines may use different rules. They are equivalent.
Only the implications back up the list need checking. For fixed q
the binary predicate A_q(X(x),X(y)) is positive by finite proof
search. The rule is invariant up to E, and convertible inputs
generate the same theory and give convertible answers in both
orders. The binary property in §2 makes 3 imply 2 since X reaches
all slots on Church pairs. From 2 define the new rule at Y by
taking the old rule at

    T(M Y, M (L Y)).

This closed operation fixes every datum and always gives a slot
input. In the theory equating Y and Y′ the two new arguments are
equal by congruence, so 2 gives 1 for the new rule. A genuine
solution gives 1 by searching for its joint answers in β. The
converse to this last statement is open here.

With H = X the particular completion in §5 fails even 3. To
check this for the extension in which only the two probes are
identified, use the stronger theory equating their two raw roots.
The binary test that the first labels there agree misses (u₁,u₂)
by the unrestricted label test at u₀, joining only indices 1 and
2. Thus it fails for every pair of sufficiently late distinct
roots. An equality generated by the probe equation would persist
there as well.

Passing condition 2 would already suffice for the partition
criterion of §§3–4 on the q trees with H = X. For §3 use q steps
instead of Mᵢ steps. Once a parent matches, the data instructions
give the required E-class. The fixed map M with First is still
used for P. For §4, identifying raw vertices identifies their
probes, hence their first labels by condition 2. The same
necessity argument then applies. So even the full partition
criterion cannot by itself distinguish a closed return from a
code assignment meeting this two-input condition.

## 8. What Lean checks

At release these files were separate from the shared imports and audit.
The [integration review](../reviews/A085.md) records the combined checks.
The formal claims use the repository's `Beta`, `SwapLabels.Realizes 1`,
`RawChange.Ground.Gen` and `EquationStreams`. They cover the following
steps.

* [Codes](../formal/FrontierResearch/TreeReturn/Codes.lean) checks the
  three observations of B, the address and witness exclusions,
  P-equivalence and the singleton inference.
* [Cycles](../formal/FrontierResearch/TreeReturn/Cycles.lean) solves the
  simultaneous β-equations with arbitrary child indices by a tuple
  fixed point. [Diagram](../formal/FrontierResearch/TreeReturn/Diagram.lean)
  checks the finite table given child functions, bounds, transitions
  and sibling separation. The choice of those functions from the
  finite partition in §2 is an ordinary argument.
  `follow` propagates from the root using only the specified steps
  and individual data certificates.
* [Tests](../formal/FrontierResearch/TreeReturn/Tests.lean) checks the
  two contradictions after an activation. `soft` uses a map with
  First. Its table uses the address i as the hidden tag and the
  block s(i) in the visible mark, which can repeat. `hard` uses
  exactness and the table indexed by states.
* [Criterion](../formal/FrontierResearch/TreeReturn/Criterion.lean)
  assumes `Avoid C x`. Its raw test covers every prefix and every s.
  Its label test uses **global** Split and Stable. The search in §3
  tests just the expanded parents. A global s restricts to such a
  prefix, which is the only direction needed. No extension of
  arbitrary finite partitions is assumed. `atoms` includes the
  generators of P, the block equations and the see equations.
  With just the first two groups the raw test follows by inclusion.
  `plain` treats Gₛ alone. The label criterion for Gₛ assumes one
  closed map giving every step and separation of all siblings.
* [Contrast](../formal/FrontierResearch/TreeReturn/Contrast.lean)
  checks the preset children I,I of activation 4 in `assign`, the
  arbitrary-partition consequence and the at-most-one theorem
  `once` for one tree under `Free C x`. This premise says every
  finite prefix preserves labels even without Split or Stable. `positive` and `negative` check both §4 controls
  under their explicit assumptions.

The existence of the late roots with the needed tests, the
computability arguments including both self-referential searches,
the completion, transfer across different trees and §7 are ordinary
proofs. The existence of an exact classifier is not a Lean conclusion.
The laws on all closed terms are never assumed to follow from the
finite tables.

### Replay

Clean detached clone at `e5b4ccab4cf4f3f0f87f8bb21ac6126fd67ac3f5`
on base `8e19367dbd097a75126565450ca31e2ef15b0484`. Lean 4.33.1,
arm64 macOS. All six modules built and passed individual kernel
replay. Checked the types and axiom reports of all 57 theorems.
Three require no axioms, one only `propext`, 49 use `propext` and
`Quot.sound`, and four also use `Classical.choice`. The 42 named
definitions, abbreviations and structures require none. No new
axiom or sorry. To repeat from `formal/` in a clean checkout run

```sh
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.TreeReturn.Contrast
for unit in Codes Cycles Diagram Tests Criterion Contrast
do
  mod="FrontierResearch.TreeReturn.$unit"
  lake env leanchecker "$mod"
  { printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^(theorem|def|abbrev|structure) / {
      print "#check " m "." $2
      print "#print axioms " m "." $2
    }' "FrontierResearch/TreeReturn/$unit.lean"
  } | lake env lean --stdin
done
```

The [release in issue 116](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/116)
records the branch tip, repository check and handoff. No mathematical
inference uses bounded search failure. Such failures remain UNKNOWN.
