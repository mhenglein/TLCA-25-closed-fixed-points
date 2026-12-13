# Returning through later labels

13 December 2026 · [issue 108](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/108) · base `74460b787bbc0894be30418fe974d8c01a559155`

## Route before implementation

In the [original calculus](../research/problem.md) try to construct
[C016](../research/claims/C016.md) at n = 1. The two maps may both
change. Work from [the three tags](../research/approaches/A017.md)
and [the guard on a chain](../research/approaches/A019.md). Aim to
get an actual delayed computation of the raw pair on each input
code, compatible with the later labels. Search for a witness on
an entire later suffix, so that entries at different depths can
refer to one common pair. Handle the case with no witness and all
β-equivalent input codes, including late proofs. Check whether
the guard at a finite cut suffices for separation. Look for an
open identity giving a finite β-proof on the full tower.

Test against the collapse of the index equation, the two-sided
chain without an inverse, off-data and zero arguments, and the
[recent two-input test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ff3e34b9a993322dad428b9f6b835b668cbd89db/notes/raw-change.md).
Keep ordinary proofs, any conditional Lean results and bounded
UNKNOWN distinct. Determine the actual count over all inputs for
any proposed endomorphism and distinguish a failure of this
construction from [Q001](../research/questions/Q001.md).

## 1. Result

**A mixed input defeats every replacement for the classifier built here.**
One may first prescribe any uniformly computably enumerable list of
compatible rules for choosing raw pairs. The new classifier can
implement **all** these rules on all closed inputs after extending
partial rules. It also has separate maps that return the correct two
labels on every datum. Yet a single map getting the first label
right at two different data cannot even return *a* label at their
mixed input. This works at **any two** different data. The input
is given by a formula, without a search for a failed comparison.

This strengthens the [direct list](literal-return.md) in two ways.
The same list can now contain arbitrary earlier rules, even total
ones whose answers cannot be distinguished by a computable test.
The mixed input is itself made of two genuine labels. The proof does
not require finding raw arguments missing from a list.

**The classifier is chosen after the rule family.** The result does
not exclude every classifier. In particular there is no premise that
every classifier has this list form. The general existence question
in [C016](../research/claims/C016.md) at n = 1 remains open. Even a
general impossibility here would leave Q001 open.

### Statement in the original calculus

Work with finite untyped terms up to bound renaming. All inputs
are closed, including unsolvables. Write = for β-conversion alone.
Use capture-free substitution. Write

    I = e₀,    δ = e₁,    eᵢ = λx.x(x(…x)) with i+1 occurrences of x,
    ⟨u,v⟩ = λs.s u v,     p = (u,v),      p* = (v,u),
    W = λu a b z.z (u u b a),    T(a,b) = W W a b,    L = λx z.z x,
    c(p) = C ⟨u,v⟩,        Z(p) = T(c(p),c(p*)),
    D = { Z(p) },          X(p,q) = T(c(p),c(q*)).

The block relation E identifies all diagonals and separately
identifies (I,δ) with (δ,I). Otherwise both coordinates must
agree. It is invariant under simultaneous reversal. Write p⁰ for p
and p¹ for p*. By [slot recovery](../research/claims/C016.md)
T reflects both coordinates and L T(a,b) = T(b,a).

Suppose given uniformly enumerable relations fⱼ(Y,p) on codes for
closed terms Y and closed pairs p satisfying

    fⱼ(Y,p),   fⱼ(Y′,q),   Y = Y′     imply    p E q.               (1)

A relation may be partial. Extend it to a total rule satisfying
(1) as below. Use f for the extended list. Say fⱼ(Y) gives p
when the graph supplies some pair E-related to p. Where convenient
we saturate the graph in Y by β and in p by E. There is a single
closed C with the following properties.

1. **Exact kernel.** c(p) = c(q) iff p E q.
2. **Data.** There are closed M,N with M Z(p) = c(p),
   N Z(p) = c(p*) for all p. The joint range condition for M,N
   holds at X exactly when X belongs to D.
3. **Prescribed answers.** For every j there are closed Uⱼ,Vⱼ
   with Uⱼ Y = c(p), Vⱼ Y = c(p*) whenever fⱼ(Y) gives p.
   Thus Rⱼ Y = T(Uⱼ Y,Vⱼ Y) belongs to D on every closed input.
4. **No replacement.** For any closed H, if H Z(p) = c(p),
   H Z(q) = c(q) and H X(p,q) = c(t) for *any* t, then p E q.
   In particular no pair of maps obeys both laws and no closed
   retraction onto D exists.
5. **Unique answers to finite systems.** For every positive k,
   choose arbitrary closed Hᵢ, indices jᵢ and bits bᵢ for 1 ≤ i ≤ k.
   There is exactly one solution up to E in each coordinate of

       pᵢ  E  f_{jᵢ}(Hᵢ Z(p₁) … Z(pₖ)) raised to bᵢ.             (2)

   Here the bit acts on the output pair by reversal. The Hᵢ may
   mention any terms, including this very C. For partial rules
   before extension the upper bound still holds.

In particular each composition Y ↦ Rⱼ(H Y),
and Y ↦ L(Rⱼ(H Y)), has exactly **one** closed fixed class. So does
Y ↦ Z(A Y,B Y) for arbitrary closed A,B if we include the rule
Y ↦ (π₁Y,π₂Y) and take H Y = ⟨A Y,B Y⟩. Here π₁,π₂ are the Church
projections. We can always include that rule. For
F Y = L (T(M Y,N Y)) there are two fixed classes on D and countably
infinitely many outside D. See §7.

## 2. Delaying the assignment

### Finite and infinite waits

In fact let the input comparison be any computably enumerable
equivalence containing β, with (1) required for that comparison.
These equivalences can vary uniformly with the rows. Enumerate closed
syntax Y₀,Y₁,… . For each row form codes for Nᵢ by recursion on i.
Its program searches fairly for either of the following.

* An earlier equivalent Yₖ. Return the code of Nₖ.
* A pair p assigned anywhere in the class. Return the Church pair
  of its two components.

Use the [closed β totalizer](../sources/README.md#computable-maps-of-β-classes)
as in [A017](../research/approaches/A017.md), so the code of Nᵢ
is available even during a permanent wait. It converts to the
returned term whenever the program halts. Use the two projections of
Nᵢ as the new answer. In a class with a witness the search terminates
at every index. Any chain of pointers ends at a witness by strict
decrease, and (1) makes all witness answers agree up to E. In a
class with no witness every index except its least points to an
earlier index. Every answer therefore agrees even coordinatewise
with the projections at the least index. This argument includes
arbitrarily late discoveries of equalities between old inputs.
It does not decide whether the least index ever returns. The extended
graph is uniformly enumerable and valid. No λ-term computing these
projections from the *input term* has been assumed.

### An old tower and an entire later suffix

An effective sequence of earlier exact classifiers Gₙ is allowed.
For each n the partial rule Y = Z_{Gₙ}(p) gives p. This is compatible
by the two old hypotheses of slot recovery and exact kernel.
Hence the new Rₙ takes Z_{Gₙ}(p) to Z(p). Even if a closed H is
only asked to take Z(p),Z(q) back to the two corresponding old
data, (2) with k = 1 forces p E q. In particular this applies to
any effective old tower as in [A019](../research/approaches/A019.md).
Compare the one chain of [A023](../research/approaches/A023.md).

We can also delay past an unknown number of bad entries. Take
uniformly computable closed terms sₙ(p),hₙ(p) with

    sₙ(p) = ⟨hₙ(p),sₙ₊₁(p)⟩,
    for every n, equality of hₘ(p),hₘ(q) at every m ≥ n implies p E q.

For example hₙ(p) = Gₙ ⟨u,v⟩ works. Form s by a closed fixed point
on the numerical index, passing the two raw terms along, with a
decoder for the effective sequence Gₙ. More generally a computable
sequence on codes of (n,p) suffices by fixing p's code as a
parameter. The hypothesis need only hold along arbitrarily late
separating levels. There is no assumption that E alone makes the
streams equal.

Assign p to T(a,b) if, after some number of second projections,
a equals the corresponding suffix sₙ(p) and b equals sₙ(p*).
Allow different initial lengths for the two tests if desired,
since an equality persists at every later depth. Require each
suffix equality by one finite β-proof. This rule is enumerable.
It is compatible even for the following coarser equivalence on
inputs. Allow ordinary conversion, or T presentations whose two
corresponding slots agree after some common number of second
projections. Recovery and going to the maximum of two depths
give transitivity. On two assigned inputs related this way, go
past all the cutoffs, then take first projections at all later
levels. The separation hypothesis gives E. Use this equivalence
also for the no-witness branch of the totalization.

For example arbitrary closed terms, including Ω, can replace
both first entries of a pair of streams. The rule still gives p
if both remaining suffixes are as specified. A tower eventually
constant at I for every raw pair, with a common literal tail,
fails this test. It assigns the very same input to the diagonal
and to (I,δ). Equality of all individual heads alone was never
used to infer equality of open terms or of entire streams.

This gives an actual incoming map for delayed data into the new D.
No closed H can turn two distinct new data into inputs accepted
with their own answers by this suffix rule, by (2). This includes
attempts to change the prefix by an arbitrary closed computation
depending on the entire new datum. In particular an open identity
with raw variables x,y that sends Z(x,y) by a closed H to the two
specified streams would give these hits just by substitution at
(I,I) and (I,δ). Thus no such open identity holds here.

## 3. The list and the self-reference

Use exactly the [stage construction and literal stops](literal-return.md#2-one-closed-classifier)
of A071. Write J(Y) for the literal abstraction obtained after
applying its classifier to Y. Write D₀ for a tag, to keep it
distinct from the range D. In addition to the old tags take two
new ones with an inner pair.

    D₀(p)  = ⟨⟨u,v⟩,e₀⟩,    A(Y) = ⟨Y,e₁⟩,    B(Y) = ⟨Y,e₂⟩,
    Kⱼᵇ(Y) = ⟨⟨eⱼ,Y⟩,e₃₊ᵦ⟩,    b = 0 or 1.

Define C by abstracting the inner pair in J(D₀(p)), M and N by
abstracting Y in J(A(Y)), J(B(Y)), and Uⱼ,Vⱼ similarly at Kⱼ⁰,Kⱼ¹.
In the first four kinds of link below use literal
T(J(D₀(p)),J(D₀(p*))) for Z(p). In the tests we may use Z
with the C application still present. These presentations convert.
A link from s to t means one stage whose two endpoint programs
give s,t up to β. By [the two expansions](../formal/FrontierResearch/Links.lean)
this gives J(s) = J(t), regardless of all other links.

Request the following links, including both orders and arbitrarily
late repetitions.

1. D₀(u,u) to D₀(I,I) for every u.
2. D₀(I,δ) to D₀(δ,I).
3. A(Z(p)) to D₀(p).
4. B(Z(p*)) to D₀(p).
5. For fⱼ(Y,p), Kⱼᵇ(Y) to D₀(pᵇ), for each bit b. Use the
   **extended** rule of §2 for every input code i. Specifically,
   Y = Yᵢ and p = (π₁ Nᵢ,π₂ Nᵢ) give a request for both bits
   as soon as the syntax of Nᵢ is available. Neither emission
   waits for Nᵢ to return. Thus the two K links give a datum even
   on a class with no witness in the original relation.

For two pairs p,q write **couple p and q** for requesting both

    D₀(p) to D₀(q),       D₀(p*) to D₀(q*).

Two further tests only add couplings.

6. For any two solutions of (2) with the same finite system,
   couple the corresponding pairs at **every** position.
7. For any p,q, form the following two relations with these
   parameters fixed. If p and q are related by the second,
   couple p and q.

For test 7 let ≡ be the least congruence on terms containing β
and X(p,q) = Z(p), X(p,q) = Z(q). Use ordinary application and
abstraction congruence, with these closed equations weakened under
binders. Let ∼ be the equivalence **on raw pairs** generated by

* E,
* componentwise ≡,
* aᵇ ∼ dᵇ when fⱼ(Y) gives a, fⱼ(Y′) gives d and Y ≡ Y′,
  for the same j and bit b.

There is no application rule on ∼. Both relations use finite
derivations only. In particular test 7 is a positive test on
syntax even though its predicate depends on p,q and on the
classifier being built.

### Compiling the list

Here are details to separate the program recursion from the
object-level self-application. On each numerical input i, read
k = floor(i/2) and the side i modulo two. A single instruction at k
encodes both ends of one link, with kinds and closed payload codes.
Reserve a dummy link from D₀(I,I) to itself. Use k to encode a
request and a simulation bound, repeating each code and allowing
arbitrarily large bounds. A request for test 6 includes syntax for
the Hᵢ, the two tuples, the position and which of the two coupled
links is wanted. All the comparisons in the entire system must
succeed. A request for test 7 includes p,q and the choice of
coupled link. Run the indicated searches for the bounded time.
Use the dummy on malformed codes or unfinished searches. Thus
if one required link is certified, all the companion links
eventually occur too. They need not occur at the same stage.

As in A071 let t₀ be Church zero, tₖ₊₁ = s tₖ with s adding
two, and let d add one. At the two sides use t = tₖ or d tₖ
respectively. For any proposed numerical program index e compile
the syntax of an enumerator

    Eₑ = Θ (λw t.(selectₑ t) B₀ … B₁₅ t),
    Θ = H H,    H = λr y.y (r r y).

Here the selector and payload decoders run program e at the
numerical k to obtain the instruction. A finite selector suffices.
Use a D₀ template on decoded coordinates, an A and a B template
on the literal Z according to the indicated orientation, and
two K templates. Pad the unused positions with dummy templates.
Each Bᵢ ignores its last argument. Its body is a literal tag in
w,t. In every literal J in the A and B bodies put w in place of
the enumerator. A K body can decode the entire inner pair as one
expression in t. Its outer tag is literal. Use the [forward
decoder](../formal/FrontierResearch/Generator.lean) on normal
application trees as in [A028](../research/approaches/A028.md).
Each requested coordinate has an effective such code, including
terms containing the very classifier under construction.

Form the syntax of Cₑ using Eₑ, without running e. Compile a
program taking k and performing the bounded request calculation
above for that syntax. The compiler is total for every index.
The program it produces is total too, since even the search for
a finite certificate in test 7 is bounded at any one k. Choose
e by [Kleene's recursion theorem](../sources/README.md#simultaneous-labels-and-retraction)
to compute this compiled program. This fixes the actual list,
including the exact syntax used by the tests. No assertion about
the least fixed point of a program equation is needed.

At this index the selector on sixteen fresh variables applied
as branches returns the requested variable by conversion. By
weak head factorization it reaches it by head steps. The
[dispatch argument](../formal/FrontierResearch/LiteralReturn/Dispatch.lean)
now applies at every address. Unrolling Θ puts the *literal*
enumerator back for w. Any reduct of the endpoint program is
either an application with last argument a reduct of t, or
a reduct of the chosen literal tag. In particular an A or B
endpoint exposes the literal data on its two argument expressions,
even when some other computations were reduced under binders first.
The two numerical expressions for one link differ, but decode
the same requested coordinates where the link requires that.
Different addresses have distinct normal Church numerals. None
can be a label since J reaches one binder and its body has no
abstraction reduct by [the stage cases](../formal/FrontierResearch/Stages.lean).

For clarity about the formal witnesses, at address i take the
variable application (selectₑ t) b₀ … b₁₅ for the open selector
in `Dispatch.Builds`. Substitute the sixteen branches with w set
to Eₑ and t set to the original expression at this address. This
is literal substitution under fresh binders. The selected branch
is an unused abstraction on the printed tag, giving `builds`.
Take `atSide` on a K tag from the certified graph pair in the
requested orientation. The decoded inner payload converts to
⟨eⱼ,Y⟩. A K tag is paired with its own D₀ endpoint, never with
the K tag for the opposite orientation. The other assignments
are in §4. In a coupling each end is a decoded D₀ whose coordinates
convert to the requested ones, as permitted by `Admitted`.
Test 6 supplies `Requests` separately from test 7 supplying `Close`.
These are positive statements of coverage. On each request use
the conversion to the printed tags and
[`Maps.toLink`](../formal/FrontierResearch/SuffixReturn/Maps.lean)
to get the actual link.

### Why the new links are safe

Separate a printed link from agreement of the raw pairs. For
**any** enumerator, at index k the two stage expansions give

    J(entryₖ) = J(twiceₖ).

Indeed the two terms at level k reach the same stage. Expanding
one earlier level places them in the same context. Descending
to level zero and abstracting gives the displayed conversion
([meet, lower and realize](../formal/FrontierResearch/Links.lean#L205)).
If the two programs print s and t up to β, this gives J(s) = J(t)
by congruence alone ([linked](../formal/FrontierResearch/LiteralReturn/Kernel.lean#L68)).
No agreement between s and t is required. A list printing arbitrary
couplings would still give these conversions and could fail exactness.
Here we first apply this fact to the compiled list, then prove that
each of its couplings respects E, and only in §4 prove exactness.

A coupling gives
Z(p) = Z(q) by converting both slots. For test 6 this happens
at all positions, so the two inputs of each fⱼ are β-equal by
application congruence. Condition (1) and reversal invariance
of E imply E at each position. This proves uniqueness in (2)
already, and verifies every test 6 link.

For test 7 the same two slot equations give

    X(p,q) = Z(p) = Z(q)    in β.

Thus each step of ≡ is a β-equality. By (1) every generator of
∼ is now in E. Since the test required p ∼ q, we obtain p E q.
In particular for the constructed list and **every** p,q we have

    p ∼ q   implies   p E q.                                        (3)

This does not say ∼ is contained in E at parameters where the
test fails. The proof assumes neither direction of the new
kernel. The graph in (1) is given before compiling this list.
We use (1) on the actual convertible inputs, regardless of
whether they contain the new classifier. A graph defined by
inverting this new classifier itself would require a different proof. Just one link in a coupling would not justify
replacing both slots. This is the difference from an argument that
uses reflection to validate the very requests needed for reflection.

## 4. Exactness and the two kinds of maps

Positive expansions for links 1 and 2 give preservation of E.
Links 3 and 4 give both data equations, including N Z(p) = c(p*).
Link 5 gives both prescribed labels at every input of its row,
including outputs represented by two unsolvable terms. No choice
of an index for an input is required inside the λ-term.

For reflection assign a raw pair to each literal endpoint
program by its chosen tag. At D₀ use the two coordinate expressions.
At A use the pair of the literal Z, at B its reversal, and at K
an answer of the indicated row in the indicated orientation.
At both ends of every link the assigned pairs are E-related by
§3. The assignment is unambiguous up to E on literal sources.
An endpoint program is an application with a last argument
determining its address, whereas D₀ is an abstraction.

Take a common reduct P of two literal first labels. The [chain
extraction](../formal/FrontierResearch/Links.lean) connects
the two D₀ arguments by literal links and joins strictly smaller
than P. The only intermediate vertices are endpoint programs
and the initial and final arguments. Compare the two sources
of each join.

* Two pending programs must have the same address by the last
  argument. A pending program cannot meet an exposed tag.
* Exposed tags must have the same outer kind by projection.
  At D₀ the two inner coordinates convert. At K projection
  gives identical j and convertible inputs. Apply (1).
* At A or B read both label slots in the joined data. Their
  smaller joins are strictly below P. Apply induction to the
  first slot for A, the second for B.

Finite transitivity gives E at the endpoints. This is induction
on actual reduct size, with no bound on the time taken to find
a witness for fⱼ. It gives the exact kernel. In particular
X(p,q) cannot belong to D when p and q differ modulo E. Indeed
if it equals Z(t), recovery gives p E t and q* E t*, hence p E q.
For equivalent p,q it equals both data, as a positive control.

The [finite open equations](literal-return.md#4-all-finite-open-diagrams)
also persist. For either map choose strictly increasing levels of
the required links 3 or 4, in the required order. Repetition covers
duplicate requests. Use the same finite stage expansion up to
the last chosen level, retaining all other endpoints unchanged.
With all variables at their defaults it contracts backwards to the
initial label. With one input free at its designated raw pair, the
second expansion at that level gives the map on that free input.
Exchanging the link order gives the converse diagram. No equality
at infinitely many inputs is promoted to an open equation.

## 5. All replacements fail at a mixed input

Fix p,q in different E-classes. Use ≡ and ∼ at exactly these
parameters. The goal is to derive p ∼ q from the three proposed
answers, contradicting (3). In this step ≡ need not agree with β.

### Following the input

Use [the four slot shapes](../formal/FrontierResearch/Slots.lean),
including the two intermediate applications before the slots have
fully entered the next wrapper λz.z t. Each shape has two current
slots. In a reduction these slots can reduce but their order as
indices is unambiguous. A wrapper has its inner slots in reverse
order. A shape with slots a,b converts to T(a,b). For example,
finish pending binders and use the conversion for a finite prefix of
wrappers on a raw encoding. Join with that encoding by confluence
and use uniqueness of both *current* positions in the common reduct
to identify its slots up to β.

Compare terms structurally by identical variables, application
and abstraction, with one more option. A mark compares two whole
slot shapes at the following slots, in either column order.

| Mixed column | Other column |
| --- | --- |
| c(p), c(q*) | c(p), c(p*) |
| c(p), c(q*) | c(q), c(q*) |

Allow both entries in **both** columns to be reversed together.
Each cell must actually be an abstraction converting to the stated
label, weakened to the surrounding context. This last condition
is retained by substitution under marks, including two different
substitutions, and by reduction. We can start with the literal J
labels, which are abstractions.

Call two terms matched if they have structurally compared reducts.
The two terms are then ≡-related. At a mark use the shape conversion
and one defining equation of ≡, applying L on both sides for the
reversed case. The rest uses congruence. A reduction from either
side can be followed on the other. Internal reductions leave a mark
with updated cells. At a contraction consuming a marked abstraction,
the operator is a wrapper. Expose a wrapper on the other side and
apply the argument to the inner shape on each side. Both pairs of
slots reverse. Ordinary substitution can duplicate or erase marks.
These cases give replay for a parallel step and hence for a finite
reduction. By confluence and replay the matched relation survives
conversion on either side. We use no transitivity of matching.

### Reading the comparison

If c(t) and c(u) are matched then **t ∼ u**. Here are the details
of the weight argument, with the extra cases for this list.
Give each source of §4 weight one if its assigned pair is related
to t by ∼, and zero otherwise. This is a mathematical weight.
There is no decidability premise. It is constant across each link.

At two structurally compared reducts of first labels, use the
[stage comparison](../formal/FrontierResearch/SuffixReturn/Compare.lean).
As in [A071 §3](literal-return.md), the weight of a stage is the
weight of its payload plus the integer weight of its tail. Advancing
moves the old payload into the tail and charges the next listed
pair with opposite signs. The signs cancel by equality across the
link. Opening corresponding stage bodies and reading the operator
and tail therefore suffices to compare the weights. The comparison
descends on the left term's size. Specifically a whole mark is
impossible on a stage with no abstraction reduct. The pending
operator cannot be a wrapper by the stage head. The last argument
of a visible operator is headed by its free variable and so cannot
be a marked cell, which must be an abstraction. The tail split
distinguishes the variable or a reducible operator from a nonempty
tail headed by a stage, by replay and absence of an abstraction
reduct for that stage. Consequently the comparison requires equal
weights only at *smaller* compared reducts of sources.

For those smaller comparisons use the following cases.

* On two pending programs a whole mark would require the last
  argument to convert to a label, impossible for its numeral.
  Otherwise compare the last arguments. Their normal numerals
  coincide by replay since a slot shape is never normal. This
  gives the same address. A box cannot be a slot shape, so a
  pending application cannot compare to an exposed tag.
* Two exposed tags have equal indices by the same normal form
  test. Read the compared inner values by stripping the Church
  box. At D₀ the two coordinates are related by ≡. At K the inner
  witnesses give the same j and the two arguments are related by
  ≡. In both cases the definition of ∼ gives equal weight.
* At A or B, compare two data shapes. A whole mark would put
  the mixed input or its reverse in D, impossible by §4 and
  closure of D under L. In a pending body a mark requiring an
  open slot variable to be an abstraction is also impossible.
  Stripping the shapes therefore gives corresponding slots with
  smaller compared reducts on the left. Apply induction to the
  first for A and the second for B.

This proves equality of the indicator at t,u. It gives t ∼ u
because t ∼ t. No step transferred the E-kernel to ≡.

Now suppose H takes the three values in assertion 4 of §1.
Marking the input gives matches from H X(p,q) to H Z(p) and to
H Z(q). Conversion on the two sides gives matches of c(t) to
c(p) and to c(q). Thus t ∼ p and t ∼ q. Transitivity of **∼**
gives p ∼ q, a contradiction. This excludes every H, even if
the joint range condition were weakened to returning just one
label on this one other input. By [necessity in C016](../research/claims/C016.md)
it excludes all retractions onto this D.

For a concrete test, take the diagonal and (I,δ). Each is fixed
by reversal. The input with the first of these labels and the
second is outside D. Another test uses (Ω,I) and (I,Ω), where
Ω = δ δ. These are distinct because Ω never reaches an abstraction.
The mixed input then has identical slots and is fixed by L
despite being outside D. With a single probe a constant first
label works at every input.

## 6. Counting feedback solutions

Take the system (2). The functions carrying out the right sides on
data are the Rⱼ of §1, followed by L if the bit is one. Feed the
unpacked components of a Church k-tuple into each Hᵢ, apply the
specified maps, and pack the results again. Self-application to
the resulting closed tuple function supplies a closed fixed point.
Each projection converts to an output, so is a datum. Choosing
representatives gives a solution of (2) by exactness and recovery.
Test 6 already proved uniqueness up to E. Conversely each solution
gives a fixed tuple. Even an input that was not given as a tuple
must equal the packed output if fixed.

For k = 1 the map on Y itself already outputs a datum. Any fixed
Y therefore equals Z(p) and supplies a solution. Existence follows
directly by self-application. This counts all closed fixed classes
for each of the stated maps, in either orientation. In particular
each listed total rule gets exactly one datum right for its
specified orientation and H. For a constant rule this is the
constant datum. Including both the projection rule and constant
rules is harmless. Changing both return maps through an earlier
rule gives the joint range law everywhere, but cannot give the
data law even on two different data. This last conclusion also
follows from §5.

## 7. Counting the direct proposal

The original M,N work on the data. Conversely if M X is a label,
take the first nontrivial step of the extracted chain from A(X)
to a D₀ tag as in [A071 §5](literal-return.md). A(X) is an
abstraction, so the step must be a smaller join to another
vertex. Only a program exposing A can do this. The extra tags
have indices 3 or 4, so no new alternative arises. Hence X is
a datum, proving the claimed exact success set. In particular
Ω itself fails since every T reaches an abstraction.

On the data the direct F acts by L, hence has exactly the two
classes Z(I,I) and Z(I,δ) there. For the count outside, write

    P(x) = T(J(B(x)),J(A(x))),
    d = λw t.P(w w t),     Yᵢ = d d eᵢ.

Here t is the bound tag in the indicated substitution into P.
These are the [tagged fixed points](../formal/FrontierResearch/LiteralReturn/Escapes.lean).
Each Yᵢ converts to P(Yᵢ), hence is fixed by F. Any reduct either
ends in the unchanged last argument eᵢ or is reached from the
literal P(Yᵢ). A slot shape with second slot a reduct of J cannot
have a pending last argument eᵢ since no J reduces to that normal
form. At a common reduct with a datum, reading the first slot
therefore gives a smaller join from J(B(Yᵢ)) to a label. The
first-edge argument now at index 2 yields a strictly smaller join
of Yᵢ with some datum. Descent rules this out. In a comparison
of Yᵢ and Yₖ at different indices, pending last arguments cannot
agree. In the exposed case the same first-edge argument gives
either a join with a datum or a smaller join of Yᵢ and Yₖ.
Both are impossible. This proves the countable lower bound
outside D. Finite syntax supplies the upper bound.

## 8. A different classifier passes every mixed test

The failure at X(p,q) in §5 **does not follow from exactness**.
Here is a control with a larger success set than the original
literal construction. Keep the two D₀ families 1 and 2. In place
of rows 3 to 7 use just the following two families with a free
choice of the closed b.

    A(T(c(p),b))  to  D₀(p),
    B(T(c(p),b))  to  D₀(p*).

Use the same literal J template for c(p) on the left.
Enumerate triples of closed syntax up to conversion, decoding
the third entry only inside the tag. As in §3 keep the last
argument and use both link orders with repetition. This list
does not need an index fixed point. Use the Θ expression of
§3 with the selector reading the kind, order and side from
the numerical address as in A071. At every address take the
normal Church numeral as marker and take the indicated pair
on the D₀ side. At the two displayed left sides use the raw
arguments of the literal c(p) in forward and reverse order
respectively. As in §4 these assignments determine one pair
per literal source. In the notation of [First](../formal/FrontierResearch/SuffixReturn/First.lean)
take the domain to consist of those programs and all D₀ tags.
Extend the assignment arbitrarily to the rest of the syntax.
The stop alternatives follow by the same selector argument.
This supplies `Schedule`. The two families give `Wide` and
their specializations b = c(p*) also give the needed data links
of `Covers`.

Write C,M,N now for the operations of this second list. Then
for **all p,b** we have

    M T(c(p),b) = c(p),    N T(c(p),b) = c(p*).

In particular this handles every X(p,q) and also b = Ω.
It need not commute with L there. For example on the two
orders of the mix of the diagonal and (I,δ) it returns the
two different fixed data.

**Exactness and the remaining failure.** Use the two tests
of [A071 §3](literal-return.md#3-the-kernel-and-the-test-for-all-return-maps)
with the original marks having an I,I column. In either test
the first slot comparison at two exposed A tags is strictly
smaller, and a whole mark is impossible because neither first
slot can reduce to I. This also holds at two B tags. The second
slot can be ignored. In the B case apply induction with the
score g(v,u) in place of g(u,v). Thus induct on the left size
simultaneously for all scores. Pulling a score back by reversal
preserves both requirements on scores by reversal of E and
exchange of the two coordinate comparisons. The other cases
are unchanged. Indicators of E-classes in the equality test
give reflection, and links 1 and 2 give preservation.

In the marked test use the indicator of (I,eⱼ) for j > 1.
This class is a singleton up to coordinatewise conversion, and
a term matched to a normal form converts to it by replay. The
score is therefore allowed. If H gets the first label at that
datum right and H T(I,I) = c(u,v), then v = eⱼ by marking the
input and comparing the labels. Taking j = 2 and 3 gives a
contradiction. Even a replacement cannot work everywhere.

**Count for the direct F of this list.** By the first-edge
argument with index 1 the joint law holds exactly on inputs
equal to T(c(p),b) for some p,b. Fixed points of F among them
must be data because the output is Z(p*). Thus there are
exactly two there. The same Yᵢ from §7, using this list, give
countably infinitely many fixed classes outside. The one
extra case to check is a join of Yᵢ with T(c(p),b) for arbitrary
b. If the Yᵢ side is pending, the last argument is eᵢ, so
the slot shapes on the other side give b = eᵢ. Yet Yᵢ = P(Yᵢ)
and slot recovery give b = J(A(Yᵢ)), which cannot equal eᵢ.
If exposed, comparing first slots and taking the first edge
at B gives a strictly smaller join with some T(c(p′),b′).
Use literal J labels throughout this descent, after one initial
conversion. This rules out all such joins. Comparing two Yᵢ
then works exactly as in §7, with the new alternative already
excluded. The first-edge and count arguments for this second
list are ordinary proofs.

## 9. What the construction leaves open

For the first construction the rule family can include an
arbitrary effective sequence of earlier classifiers whose kernels are known to be exact, all
the suffix tests of §2 for chosen separating towers, and all
closed precompositions. The mixed test still defeats every
replacement on the new classifier, including unlisted programs.

The order of the quantifiers matters. There cannot be one
uniform enumeration of valid rules covering even the partial
inverse relations of all exact classifiers. Apply §1 to such a
list and use the row for its own new classifier with H the
identity in (2). Every p is a solution, contradicting uniqueness.
For any *given* exact classifier the partial inverse is enumerable
by searching for Y = Z(p). It extends to a total rule on
syntax by §2. This supplies no λ-term acting on Y. If a full
return exists, its own rule can be enumerated from its terms
by searching the two output equations. The present construction
can then defeat that rule on a **different** classifier.

In particular, dropping tests 6 and 7 leaves no proof of (3).
Adding a rule for the classifier being built requires (1)
before the proof of reflection. For that rule (1) would itself
use reflection. The collapse in [A017](../research/approaches/A017.md)
shows the danger of assuming a fixed index resolves this circularity.
The [two-input test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/ff3e34b9a993322dad428b9f6b835b668cbd89db/notes/raw-change.md)
also concerns a different question. It blocks recovery of original
waiting inputs at two positions. Here the mixed test prevents
returning even one label at a specified third input.

For the first C, (3) and the matched-label implication of §5
follow from separate parts of the construction. At the second C
the two properties cannot hold together for any distinct pair
of data with the same mixed test, since every such test passes.
Can a different third input be found for every C, with a
corresponding proof of both properties?

## 10. Evidence and checks

The [scoped Lean files](../formal/FrontierResearch/SuffixReturn/)
at [40e9091](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/40e90915705c027d9c73beafacd815615b97405b)
use Lean 4.33.1. The two list constructions, computability and
totalization arguments, and packing for the simultaneous existence
proof are ordinary mathematics. In particular Lean does not construct
a `ListData`, `Schedule`, or recursion theorem index.

* [Rules](../formal/FrontierResearch/SuffixReturn/Rules.lean) checks
  `safe` under `Requests` for test 6 and `walkE` under `Close`
  for test 7. Neither needs the new kernel. Both use `Family.agrees`
  for the given graph. `mixedOutside` works for any exact classifier.
* [Table](../formal/FrontierResearch/SuffixReturn/Table.lean)
  checks `exactKernel` under `ListData`, `Close`, `Requests` and
  `Covers`. `ListData` has the printed tags, the dispatch premises,
  stop alternatives, address uniqueness and the three permitted
  reasons for an assigned pair of endpoints. The companion link
  requirements in `Close` and `Requests` concern **different** tests.
* [Maps](../formal/FrontierResearch/SuffixReturn/Maps.lean)
  checks `joint` with `Incoming` and `Total`. `chosen` supplies
  `Follows` for the displayed closed composition. `unique` checks
  the single-output count under `Follows` and the four kernel
  hypotheses above. [Tail](../formal/FrontierResearch/SuffixReturn/Tail.lean)
  verifies suffix compatibility under `Stream`, the one-entry
  prefix control, sending accepted inputs under the stated row
  extension and coverage, and `noTwo` for such an extension.
* [Mark](../formal/FrontierResearch/SuffixReturn/Mark.lean),
  [Read](../formal/FrontierResearch/SuffixReturn/Read.lean)
  and [Compare](../formal/FrontierResearch/SuffixReturn/Compare.lean)
  adapt the indicated PairedReturn and LiteralReturn proofs to
  the new marks. [Bridge](../formal/FrontierResearch/SuffixReturn/Bridge.lean)
  checks `changed`, `hit` and `input`.
  [Descent](../formal/FrontierResearch/SuffixReturn/Descent.lean)
  and [Conflict](../formal/FrontierResearch/SuffixReturn/Conflict.lean)
  check the indicator proof and `mixedTest`, `noLaws` and
  `noRetraction`. In addition to the kernel hypotheses they use
  `Numbers` for normality and separation of address markers from
  labels. No hypothesis lists the proposed H in the family.
* [Controls](../formal/FrontierResearch/SuffixReturn/Controls.lean)
  checks `onImage` under the kernel hypotheses, `succeeds`
  under `ListData` and `Covers`, and `infiniteOutside` under
  `ListData` alone.
* [First](../formal/FrontierResearch/SuffixReturn/First.lean)
  checks `visible` from `Wide` for the **second list**.
  `kernel` needs `Schedule` and `Covers`, while `forced` and
  `noLaws` only need `Schedule`. The exact success set and count
  for that list use the ordinary argument of §8.

All twelve modules passed a fresh one-worker build and individual
kernel replay. The 123 theorem names matched the type and axiom
reports. Thirteen used no axioms, five only `propext`, 69 only
`propext` and `Quot.sound`, and 36 those two with `Classical.choice`.
The files also have 44 definitions, three abbreviations, seven
structures and five inductive declarations. No shared imports
or audit entries were changed.

Repeat the scoped check in `formal/` of a clean checkout.

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.SuffixReturn.First
for unit in Rules Table Maps Mark Read Compare Bridge Descent Conflict Controls Tail First
do
  mod="FrontierResearch.SuffixReturn.$unit"
  lake env leanchecker "$mod"
  {
    printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/SuffixReturn/$unit.lean"
  } | lake env lean --stdin
  printf 'Verified %s\n' "$unit"
done
```

See the [issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/108)
for the final branch SHA and clean source reproduction. Bounded
search failures are UNKNOWN. No exclusion in this note relies on one.
