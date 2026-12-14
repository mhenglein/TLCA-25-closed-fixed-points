# Equal powers on closed and open inputs

14 December 2026 · [A120](../research/approaches/A120.md) · [Issue 139](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139)

## Route before implementation

Test whether equality between two different powers helps count the closed
fixed classes of a closed F. Use [C012](../research/claims/C012.md) on the
periodic image. Check the change of quantifiers against the actual list in
[C021](../research/claims/C021.md). Measure the cost of converting tagged
inputs and apply this test to the fixed function of
[C032](../research/claims/C032.md). The [problem](../research/problem.md)
uses β alone throughout.

## 1. What a power identity gives

Write F⁰ t = t and Fⁿ⁺¹ t = F(Fⁿ t). A **closed law** at a,b means
Fᵃ t =β Fᵇ t for every closed t. An **open law** means the equation
at a free variable x. Substitution gives the former from the latter.

Suppose the closed law holds at k,k+p with p positive. On the set D of
classes of Fᵏ t for closed t, Fᵖ acts as identity. Every power Fⁿ with
n ≥ k and p dividing n retracts the closed classes onto D. Its image
contains D because it fixes every member, and is contained in D by
factorization. Every periodic class belongs to D by taking a sufficiently
large multiple of its period. Thus D is exactly the set of periodic
classes. In particular all fixed classes lie there.

* For k = 0 the inverse Fᵖ⁻¹ works globally. C012 forces infinitely many
  fixed classes.
* For p = 1 the fixed classes form the range of the single program Fᵏ.
  The range theorem gives one or countably many.
* For k > 0 and p > 1 the same range argument counts **periodic** classes.
  With two fixed classes it gives infinitely many periodic classes. For
  example the law at 1,3 then allows infinitely many proper two-cycles
  alongside a finite set of fixed classes.

In the last case a collision as in C012 gives binary operations whose
two slices at the repeated point are Fⁿ for all sufficiently large n.
At a multiple of p this gives the identity on D. The C012 contradiction
would need the identity on every closed class. The same gap remains if
one knows the power law at a free variable.

## 2. Two presentations with exactly the same closed action

For **every** closed F there are closed U,V such that

1. U X =β V X for every closed X. Both have the same closed laws as F
   between **positive** powers.
2. For each p > 0 the classes fixed by Fᵖ correspond bijectively to those
   fixed by Uᵖ and by Vᵖ. The same correspondence respects the action
   of F, so it preserves least periods.
3. U has exactly the open laws of F between positive powers. V has no
   open law between any distinct powers, including power zero.

Use Church pairs ⟨s,t⟩ = λh.h s t with h fresh. Write L,R for the two
projections. Let J be the literal classifier in C021 with entries covering
every closed term up to β and partners all equal up to β to the initial
entry. Such a list is given by
[Block.menu](../formal/FrontierResearch/JointImages/Block.lean) with the
always true test and fallback I. Or simply enumerate closed terms by a
closed evaluator on numerals and take the partner index constantly zero.
Write J[t] for the literal abstraction after the input contraction.
Thus J[t] =β J[I] for every closed t. Put

    P[t] = ⟨J[t],I⟩                 c = P[I]
    U    = λs.⟨F(L s),c⟩           V = λs.⟨F(L s),P[R s]⟩.

Square brackets mean insertion with fresh binders. For m ≥ 1, reduction
alone, with no assumption on t, gives

    Uᵐ t →* ⟨Fᵐ(L t),c⟩           Vᵐ t →* ⟨Fᵐ(L t),Pᵐ[R t]⟩.

Here Pᵐ denotes m nested insertions. On closed inputs all the second
components convert to c. To recover a law for F put t = ⟨x,I⟩ and read
the left component, using closed x for the closed laws. The converse
follows by using L t as input. This also proves the open assertion for
U. Any closed point of either m-th power equals ⟨d,c⟩ with d its left
component and Fᵐ d =β d. Conversely every such pair works. Projection
and pairing are inverse on these classes. No pair η-law is used.

To check V, take t = ⟨I,x⟩. Read the right component, also at power zero. In **every**
reduct of Pᵐ[x] there is exactly one free x, by the
[original payload lemma](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct)
of [A053](../research/approaches/A053.md). At each layer the outer pair
retains both children. In J the input is protected as the argument of a
fresh bound variable. The list programs and all added entries are closed
relative to x. The lemma places the original input once at a parsed slot
in every reduct. It permits a fresh inert symbol. Equivalently, rename
all binders away from x and freeze the inserted term at a fresh symbol,
recording reductions inside it separately. This proves the assertion
inductively, including under pending list binders.

Two readings of a common reduct must select the same original slot at
each common layer. Indeed the parse at that layer gives the same set
of disjoint slots independently of the histories. Both distinguished
slots contain the unique x. Strip them successively. At different
depths one would reach x on one side and a pair abstraction on the other,
which is impossible. Church-Rosser now proves the claim.

For example, start with F = I. The two presentations agree on all closed
inputs and are both idempotent there. Only U is idempotent at a free
variable. Starting instead with a constant gives the same distinction
with just one fixed class. The restriction to positive powers in (1)
and for U is essential. U always returns a pair and cannot act as the
identity on the closed term Ω, even when F = I.


## 3. Losing all closed laws while keeping every cycle

There is a single closed U₀ and a closed c₀ such that for **each** closed
G, the following hold for H = U₀ G. Equality throughout is β on closed
terms. This construction changes the closed action away from the cycles.

* The periodic classes of H are exactly ⟨A,c₀⟩ for periodic A of G.
  H acts on these pairs by taking A to G A. This preserves fixed classes,
  least periods and all return times.
* For each pair of starts X,Y there is n such that for **all** i,j ≥ n,

      Hⁱ X = Hʲ Y    iff    Gⁱ(L X) = Gʲ(L Y).

  In particular a start eventually repeats exactly when its projection
  eventually repeats, with the same eventual period. Meeting of forward
  orbits is preserved and reflected. If a meeting occurs early, advance
  both sides by the same amount. Projection is onto by pairing.
* H has **no closed law at two different powers**. Above every fixed
  class A of G, there are starts that do reach ⟨A,c₀⟩ but take arbitrarily
  long to do so. In fact only finitely many of the starts given below
  can reach a periodic class within any prescribed time.

The [uniform theorem](../formal/FrontierResearch/PeriodicOpen/Lift.lean#L200)
uses just one U₀, chosen before G. In contrast to the injection of
[C010](../research/claims/C010.md), H allows unequal inputs to merge.

### A searchable set on every orbit

Take a computable list X₀,X₁,… covering closed terms up to β. Define

    W(h,x)    iff    x = hᵏ Xᵢ for some k ≥ i.

This test is computably enumerable on closed syntax and invariant under
β in both variables. If X = Xᵢ then W(h,hⁱ X). Membership persists on
applying h, so every periodic point belongs. For a point of period d take
a multiple of d at least i. No least index has to be computed.

On an arbitrary t use the predicate W(L t,R t). By
[Block.search and Block.existsBook](../formal/FrontierResearch/PeriodicOpen/Block.lean#L67)
there is a literal C021 classifier C with

    C u = C v   iff   u = v or both predicates hold.

The search encodes i and k−i by two unary depths, constructs the syntax
of the iterate and tests a supplied finite β-proof. The literal list
uses the menu of [A105](../research/approaches/A105.md). Its nonempty
block contains ⟨I,I⟩. Put c₀ = C ⟨I,I⟩. Use the closed uniform term in
[Injective.uniform](../formal/FrontierResearch/Injective.lean#L143) to get

    H X = ⟨G(L X), C ⟨H,X⟩⟩.

H occurs as ordinary syntax passed to C. There is no quote operator.
The right component equals c₀ precisely at W(H,X). Also H X = H Y
with W(H,X) false implies X = Y, by comparing the right components
and projecting their inputs.

For all n, L(Hⁿ X) = Gⁿ(L X). If W(H,Hⁿ X), then

    Hⁿ⁺¹ X = ⟨Gⁿ⁺¹(L X),c₀⟩.

This formula continues at every later time. Applying it to X,Y beyond
both entry times gives the assertion about meetings. Taking a large
multiple of a point's period shows that every periodic X is ⟨L X,c₀⟩.
Conversely suppose Gᵈ A = A with d > 0. Start at ⟨A,I⟩ and apply the
formula at two sufficiently late multiples of d spaced d apart.
Both answers are ⟨A,c₀⟩, so G's return lifts. Projection reflects it.
Lean instead uses [Injective.backPeriod](../formal/FrontierResearch/Injective.lean#L208)
to produce a periodic lift first, with no kernel hypothesis, then proves
that its right component is c₀. Starting at a periodic pair in the
display for H proves the action formula.

### Exact waiting time

Write τ(X) for the first n with W(H,Hⁿ X). For X outside the image of H,

    τ(X) = min { i+r | Hʳ X = Xᵢ }.                                  (1)

Every match supplies an upper bound, by applying H another i times.
At the first hit n write Hⁿ X = Hᵏ Xᵢ with k ≥ i. Cancel one step at a
time. Each predecessor on the X side has failed the test, so each such
cancellation is justified by the kernel. If k > n this would put X in
the image. Hence k ≤ n and Hⁿ⁻ᵏ X = Xᵢ, as required. The formal
[entryTime](../formal/FrontierResearch/PeriodicOpen/Lift.lean#L89)
states the corresponding equivalence at each cutoff n.

For a positive time n and d > 0, [after](../formal/FrontierResearch/PeriodicOpen/Lift.lean#L57)
gives the exact criterion

    Hⁿ⁺ᵈ X = Hⁿ X    iff    τ(X) < n and Gⁿ⁺ᵈ(L X) = Gⁿ(L X).

Indeed a return makes Hⁿ X a periodic pair. Its right component forces
the test one step earlier. The converse uses the displayed formula
at both times. Thus for X outside the image with projected preperiod p
(the first time a projected class is periodic), its preperiod is exactly
max(p,τ(X)+1).

Fix any A. Take Zⱼ = ⟨A,⟨eⱼ,I⟩⟩ with eⱼ the normal term λx.x(x(…x))
having j+1 copies of x. These are pairwise distinct. None lies in the
image, since a [literal classifier output cannot be a pair](../formal/FrontierResearch/Payload.lean#L228).
Each i occurs on at most one of these trajectories up through the first
hit, inclusive. For if Hʳ Zⱼ = Xᵢ = Hˢ Zₗ at such times, cancel as above
until one start is reached. Unequal lengths would put a start in the
image. Equal lengths give j = l. Consequently at most n+1 starts have
τ ≤ n by (1), using the match obtained by cancellation at the first hit.
Lean proves [eventual exclusion](../formal/FrontierResearch/PeriodicOpen/Lift.lean#L147)
without the numerical count. A closed law at n,n+d would make **every**
Hⁿ Zⱼ periodic, contradicting that exclusion.

Two controls are G = I and a constant G. In either case every orbit
eventually reaches a fixed point. For I there are infinitely many fixed
classes. For a constant there is just one. In both cases convergence
has no common time bound. With G the Church pair swap the projected
orbit enters a period dividing two in one step, and proper two-cycles
survive. No unbounded least period is claimed in these examples.

### Why the indices cannot be chosen effectively

There is no algorithm which, for each n, gives a closed term X whose
orbit in the constant example is still moving at time n. More generally
if every orbit of a closed H eventually reaches a fixed point, there
is no computable function n ↦ Yₙ with Hⁿ Yₙ ≠ Hⁿ⁺¹ Yₙ for every n.

Indeed, on the syntax of its own waiting term Z, a program searches for
any n and a proof that Hⁿ Z = Hⁿ⁺¹ Z. It then returns Yₙ. As in
[the finite table argument](../research/approaches/A088.md#why-the-cutoff-is-uniform),
apply the totalizer for closed β and Kleene's recursion theorem. More
explicitly let h(e) be closed syntax equal in β to program e's output
on e whenever it returns a closed term. Compile the search at h(e)
into a program ignoring its input, and take a fixed index e of this
compiler. Thus Z = h(e) equals the Yₙ returned on success. The search
terminates by the hypothesis on Z and contradicts the chosen inequality.
The same argument works for arbitrary eventual repeats if the selector
takes a pair a < b and separates the corresponding powers. Conversely
one nonrepeating start is a constant selector for all those pairs.
This last argument is on codes. In particular an explicit sequence with
cofinitely many successes at each n need not come with a computable cutoff.


## 4. Which comparisons lift to a free variable?

Use [parallel reduction](../formal/FrontierResearch.lean#L112). Idle rounds
are allowed. Write M ⇓ₖ N if the terms have a common reduct reached from
M in at most k parallel rounds, with **no** bound on the path from N.
This is [Compare](../formal/FrontierResearch/Directed/Budget.lean#L54).
A join with budgets k,l bounds both paths to the *same* reduct.

Let rᵢ = Ω (λz.eᵢ), with eᵢ as in §3 and z fresh. These are the
[rigid markers](../formal/FrontierResearch/Relevant.lean#L80).
Every reduct of rᵢ is rᵢ. Its proper subterms contain no marker of any
index. In particular Ω itself is an application with a lambda on the
left, while every marker has an application there.

For a term whose only possible free variable is x, write Mᵢ = M[x := rᵢ]. Use syntax tree
size |M| with each variable occurrence, application and lambda counting
one. Put B₀(s) = s and Bₖ₊₁(s) = Bₖ(4ˢ).

1. If i ≥ max(Bₖ(|M|),Bₗ(|N|)), there is a join with budgets k,l
   of Mᵢ,Nᵢ exactly when there is one of M,N.
2. If i ≠ j and j ≥ Bₖ(|M|), then Mᵢ ⇓ₖ Nⱼ implies N is convertible
   to a closed term. No lower bound on i is needed.

For the size estimate, substitution of terms with size at most s ≥ 1
multiplies size by at most s, also under a binder. One parallel step
increases size from t to at most 4ᵗ. Induct on the step. At a root
contraction the bounds for the two children multiply, giving at most
4 to the sum of their original sizes. At an uncontracted application
the two bounds add along with one node, within the displayed bound.
Iterating proves the estimate. No linear bound per round is assumed.

By [Filling.step](../formal/FrontierResearch/Relevant.lean#L132) a whole
path lifts through the rigid substitution without increasing its round
count. A marker cannot become a lambda. Conversely parallel substitution
maps an open path to a closed one. In a filled tree a marker formed at
an original application node has two children containing no inserted
marker. Its size before filling already exceeds its index. Thus below
the size threshold an equal-index marker can be read back uniquely
as the variable. This also works under binders, where new bound
variables remain variables and the older ones are shifted. Reading back
both lifted endpoints proves (1). In (2) the bounded endpoint contains
no j marker at all. Such a marker could neither be built outside the
i markers nor lie within one. So on the other path its lifted endpoint
has lost x. This endpoint supplies the closed representative.

It follows that

* M =β N iff some pair of budgets works on unboundedly many common
  indices i. Apply this directly to any two powers of F.
* M has a closed representative iff there is a k such that for
  unboundedly many j some i ≠ j has Mᵢ ⇓ₖ Mⱼ. In the forward direction
  reduce M to a closed term by Church-Rosser and substitute. That single
  path works for all indices. The reverse is (2).

These are [test](../formal/FrontierResearch/PeriodicOpen/Bounds.lean#L186),
[uniform](../formal/FrontierResearch/PeriodicOpen/Bounds.lean#L202),
[directed](../formal/FrontierResearch/PeriodicOpen/Bounds.lean#L222) and
[directedIff](../formal/FrontierResearch/PeriodicOpen/Bounds.lean#L234).

### Applying the test to solutions

Let D be [Readout.choose](../formal/FrontierResearch/OpenProbe/Readout.lean#L12)
for F. Every D rᵢ is F-fixed. For every closed observer H,

    ∃ k, for unbounded j some i ≠ j has H(D rᵢ) ⇓ₖ H(D rⱼ)
      iff
    some H(Fⁿ x) has a closed representative, with x free.

Apply the second equivalence to H(D x), then
[C032](../research/claims/C032.md) with right factor I. If at each depth H distinguishes
two classes in the corresponding power image, the right side fails.
The two classes may depend on the depth. Indeed closedness would
make H constant on the image at depth n. Every periodic class lies in
every such image.

In particular, suppose F has finitely many fixed classes and H separates
two periodic classes. All D rᵢ are convertible by C032. Yet for each k
and any unequal sufficiently large i,j, **both** paths of **every** join
of H(D rᵢ),H(D rⱼ) take more than k rounds. Use (2) separately in each
direction. The [Lean statement](../formal/FrontierResearch/PeriodicOpen/Powers.lean#L59)
takes absence of an infinite sequence as the finiteness hypothesis.
The delay implication alone needs no finiteness. A separating observer
exists when there are two fixed classes, simply take I. This obstruction
to short proofs does not itself separate any solutions.

### Two long paths even for the same index

There is also an ordinary strengthening of §2. Take distinct a,b > 0
with a closed law for F. Put Tᵢ = ⟨I,rᵢ⟩. The closed terms Vᵃ Tᵢ and
Vᵇ Tᵢ convert. For any k, both paths of every such join take more than
k rounds for all sufficiently large i. The equal-index test alone would
only exclude a joint bound. Here is the extra argument.

First compare the exposed right components Pᵃ[rᵢ],Pᵇ[rᵢ]. Mark the
**source** occurrence of rᵢ in each separately. Other literal copies
may occur. Replay with fresh x on the first path and fresh y on the second.
Every marker reduction is idle. Each variable stays once in its own
endpoint by the slot lemma of §2. Filling x and y by rᵢ gives the same
closed endpoint on both sides. Restoring the marker retains the parsed
slots, because the parser stops at each payload root. Thus each history
chooses its source slot from the very same parse of the closed endpoint.
At a common reduct the two marked positions are disjoint. To see this, peel simultaneous pairs
and inspect the chosen slots of the two J histories. Distinct slots
are disjoint. Coincident slots give the same problem one layer down.
Coincidence at every common layer would give a reduct of rᵢ equal to
a pair abstraction, which is impossible. This argument uses the two
histories of that exact endpoint.

In the first lifted endpoint the second marked position is therefore
a literal copy of rᵢ outside the fresh variable. Its size exceeds i.
With at most k rounds on the first path this is impossible once
i ≥ Bₖ(|Pᵃ[x]|). Exchange the readings for the other bound.

Finally, for any m > 0 there is a reduction of Vᵐ ⟨I,x⟩ to
⟨Fᵐ I,Pᵐ[x]⟩ in a fixed number dₘ of rounds. Substitution gives the
same bound at every index. If the first raw path had length at most k,
[Compare.left and Compare.right](../formal/FrontierResearch/Directed/Budget.lean#L56)
give a comparison of the exposed pairs with first budget k+dᵦ.
Explicitly, commute the k rounds past the first exposing reduction by
the parallel diamond rectangle. The resulting join still starts from
the second raw term on its unrestricted path. Commute the dᵦ rounds
of its exposure past that unrestricted path. Append the resulting dᵦ
rounds on the first side. Every parallel step inside a literal pair
restricts to steps, possibly idle, inside the two children because the
head is a bound variable. Strip the pair and read the right child.
The preceding lower bound applies. Reversing roles gives k+dₐ. This
proves the claim without assuming that confluence preserves lengths.

The same-index argument and the parsing used in §2 are ordinary proofs.
The separate-index tests in §4 and the uniform construction in §3 have
Lean proofs. In particular no unrestricted rule from equations at all
closed arguments to an equation at x has been used.


## 5. What the construction preserves at infinite depth

The following ordinary consequence strengthens the periodic statement
of §3. Write D∞(G) for the intersection of all finite power images.
A member has a preimage at every depth. No coherent choice of a backward
orbit is included in this definition. Then

    D∞(H) = { ⟨A,c₀⟩ | A in D∞(G) }.

On these classes H ⟨A,c₀⟩ = ⟨G A,c₀⟩. In particular the construction
preserves complete histories, even ones that never repeat.

Use the [single-test proposition of A104](two-images.md#5-why-visits-to-both-images-cannot-suffice).
An enumerable β-closed test met by every forward orbit contains all of
D∞. Here each complete orbit contains a forward orbit, as required by
that proposition.

For H the test “equals some ⟨A,c₀⟩” eventually holds from every start.
Therefore every member of D∞(H) has that form. Projection sends it into
D∞(G) by the projection equation. The separate test W(H,−) also holds
on D∞(H), which gives the stated action.

Conversely fix n ≥ 0. The test on A that ⟨A,c₀⟩ belongs to the image
of Hⁿ is enumerable and β-closed. It holds eventually on **every**
forward G-orbit. Indeed start H at ⟨A,I⟩. At any sufficiently late
m ≥ n the answer is ⟨Gᵐ A,c₀⟩ and belongs to that image. Apply the
proposition to G and this test. This works for each n separately,
proving the converse. The action and the inverse projections now
transport complete histories in both directions.

There is an additional property above each G-fixed A. The starts Zⱼ
of §3 trace paths of unbounded finite lengths to ⟨A,c₀⟩ that are
pairwise disjoint until they get there. At a purported earlier meeting
neither predecessor can have passed W, since the step after passing W
already reaches the target. Cancellation back to a start gives the same
contradiction as in §3. All these preterminal classes are outside
D∞(H), by the displayed characterization and the constant projection A.
Hence one can have arbitrarily long paths of this kind even while the
entire action on D∞ is kept unchanged. For a constant G every complete
H-orbit is stationary although no two powers agree globally.

## 6. Reading both kinds of law on the same starts

Here is an ordinary test for a fixed G with at least two distinct fixed
classes. Take the [sequence of zeros of A083](zero-return.md#3-one-sequence-chosen-before-the-maps)
chosen before G. A zero is a closed term with no reduct that is a
lambda. Use the starts Tₘᵢ = wₘ νᵢ where νᵢ is the ordinary Church
numeral for i.

* For each pair a,b the closed law holds iff for every sufficiently
  large m it holds at every Tₘᵢ. If the law fails, it fails at **every**
  i for every sufficiently large m.
* For all sufficiently large m, the orbits at different i never meet,
  even at different times.
* For each fixed m the open law holds iff a single pair of round bounds
  suffices at unboundedly many i.
* If there is any nontrivial closed law, one cutoff on m works in the
  first assertion for **all** pairs a,b. Thus every start in a late row
  has the full preperiod and period of the sequence of powers acting
  on closed classes.

For the first assertion with a failed law, search on root w for any i
with Gᵃ(w νᵢ) =β Gᵇ(w νᵢ). This positive predicate misses the constant
function returning one counterexample. Apply A083. For the second,
search for any i ≠ j and times a,b giving a meeting. A first success
would be contradicted by returning the finite table that gives two
different fixed classes at i and j. Use the
[A088 finite table lemma](../research/approaches/A088.md#why-the-cutoff-is-uniform).
This one search covers unbounded times. In the last assertion a law at
k,k+p reduces every exponent to one below k+p on all closed inputs.
Take the maximum cutoff over the finitely many pairs of representatives.

For the third assertion fix w = wₘ. A reduct of w νᵢ has the form
w′ νᵢ with w′ still a zero. A parallel path after substitution lifts
to one of the same length on the open term, with each surviving hole
filled by some such reduct. In a parallel root contraction an inserted
term cannot supply the lambda. Substitution copies or discards whole
closed fillings. This proves the lifting by induction on rounds,
allowing different reducts at different occurrences.

If the normal νᵢ is larger than both bounded open endpoints, replace
each **outermost** application with right argument νᵢ in the common
closed endpoint by x. Every surviving hole supplies such an application.
No application from the open endpoint can now have this right argument.
If its right child contains a hole it cannot be normal, since a closed
zero has no normal form. If it contains no hole it was too small.
Matches internal to a hole are ignored. Thus the replacement recovers
both open endpoints identically. The reverse implication is parallel
substitution. This version only needs a fixed zero, even one that can
reduce internally. The rigid version of §4 gives the explicit Lean test.

The rows are not given effectively. The proof in §3 explains why an
effective choice of separating starts for every pair of powers would
change the conclusion. In particular, pointwise eventual repetition,
a uniform identity on closed classes, and an identity at a free variable
are different properties. Neither change of presentation supplies a
new fixed count. Can one force a new fixed class from two of them when
every complete orbit has period dividing two?


## 7. Exact entry times compute the halting set

There is a sharper ordinary consequence of (1). Fix the actual H and A
of §3 and keep Zⱼ. This works for every G, even a constant. Define

    t(j) = τ(Zⱼ),                    Eₙ = { j | t(j) ≤ n },
    b(n) = least j outside Eₙ.

Each Eₙ is uniformly computably enumerable and has at most n+1 members.
For the enumeration, just use the test W at time n. In particular
b(n) ≤ n+1. The following three functions all have the Turing degree
of the halting set.

1. The exact entry time t.
2. The least exception b to entry by a given time.
3. The least cutoff m(n) after which every start is late, meaning
   every j ≥ m(n) is outside Eₙ.

In fact **any** valid upper cutoff, even a nonminimal one, computes the
halting set. When A is G-fixed, t(j)+1 is the least time to the common
fixed class. An upper bound on this time for a given j is computable
by searching for one successful time. Minimality is the extra demand.

For the upper reductions a halting oracle decides membership in Eₙ, and
also whether it has any member above a given bound. Search for the first
successful n for t, the first missing j for b, or the first empty suffix
for m. For the converse note that an index i with Xᵢ =β P is computable
from closed syntax P by enumerating positive proofs. If P =β Zⱼ then
j belongs to Eᵢ, by taking r = 0 in (1).

First take any valid cutoff function. Given a machine, use the
[closed term totalizer](../sources/README.md#computable-maps-of-β-classes)
to make P that equals Zₛ if the machine first halts at step s. Compute
its index i without waiting for the machine. Halting would imply
s ∈ Eᵢ, strictly below the supplied cutoff at i. Finite simulation
therefore decides halting.

Finally t computes b by a finite search. Here is why b alone suffices.
Fix an increasing computable enumeration Eₙ[s] of finite subsets with
union Eₙ, for example all certificates with codes ≤ s. Let bₛ(n) be
the least missing number at stage s. Let h(e) be the computable closed
syntax equal in β to the closed output of program e on e whenever there
is one.

Given a machine, write a program of index e taking an input d. First
compute an index i of h(d) in the list X. Simulate the given machine.
If its first halting step is s, return the syntax of Z with index
bₛ(i). Here s counts steps of the given machine only. The program uses
no oracle. Use d = e and compute that same i externally. With oracle b,
wait until all numbers smaller than b(i) have been enumerated in Eᵢ.
Call this stage s₀. Then bₛ(i) = b(i) for every s ≥ s₀. A first halt
that late would imply

    Xᵢ =β h(e) =β Z_{b(i)},

putting b(i) in Eᵢ. This is impossible, so simulating through s₀
decides the question. The argument uses least choices. It does not
assert the same degree for an arbitrary choice of one late start.
