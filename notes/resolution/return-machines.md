# A returning term can run a tape machine

24 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8037820941)
and [stronger test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8038080627).
Base b851be777f441a79c71ee44ff7f5545763dc8b7c. Ordinary argument, with
limited checks in §7. The two-coordinate example, the use of actual
moving configurations and the projection test were developed in joint
work with the parallel investigation of fixed point generators.

Start a reading at U, expose λh.h e v by weak head reduction and take
the two arguments literally. Output e and repeat on v. Write E,T for
these operations. If a binder variable occurs in an output, replace it
by I. This last operation will be vacuous. All terms are finite and
untyped. Use pure β and identify terms up to renaming bound variables.
Write j for the least total number of parallel β rounds to a common
reduct, with value ∞ when there is no join. Idling is allowed.

For example, there is a U with a supplied join between U and T(U)
for which a finite observation of successive outputs gives

    0 1 0 0 1 0 0 0 0 1 ...

There are 1, 2, 4, 8, ... zeros between successive end tests,
counting the initial block too. Both the reading and the observation
are fixed. [Directed returns](return-readers.md) cannot do this.
The key is to store **two** words. When we finish reading the first
word, the second becomes the next input.

## 1. What fails

Put eₙ = E(Tⁿ(U)), c = e₀. Suppose the data include a checked join
U =β T(U), a successful first reading, and a bound r such that
eₙ reduces to eₙ₊₁ within r ordinary contractions at every n.

* No total computable function of the whole data bounds j(c,I)
  conditional on some eₙ being literally I.
* In particular, even allowing **two** computable functions W and R
  of the data, there is no guarantee that some j(eₘ,I) ≤ R with
  m ≤ W whenever there is a literal hit. Such a guarantee gives
  the first bound rW + R by the parallel rectangle inequality.
* The same obstruction applies to the actual residual sequence of
  [Retained key (7)](retained-key.md#4-a-recurrence-on-actual-terms),
  including its decidable approval test. For its target K use the
  archived tester premise of §6 and a fixed finite hit radius at K.

For the last statement the computation must come from **one written
comparison**, with no new choices of paths at later times. This is
why literal syntax, including the origin of the old argument, matters.
First test for a reversal error in composing two words and for an
unevaluated program left in a printed marker. Then test the projection
of the very same comparison. A bound that also uses the minimizing
comparison with P is a different question. No example below asserts
a merger of P with the default. TLCA 25 remains open.

## 2. Passing a tape between two words

Let Σ be a nonempty finite alphabet. There are finitely many controls,
with an absorbing halt control H. For each q fix a control τ(q) and
for each q,a fix a control δ(q,a) and a finite word u(q,a). A step Φ
on configurations is

    (q, ε, v)   ↦ (τ(q), v, ε)
    (q, a w, v) ↦ (δ(q,a), w, u(q,a) v).

Take every destination at H to be H. Concatenation is literal, with
the first letter at the left. Start at (q₀,w₀,ε). Whether H is ever
reached is undecidable.

Here are details of the simulation of an ordinary one-tape machine.
Encode a finite stretch of tape with the state attached to the scanned
letter and at least one unscanned blank at each end. Cells outside
are blank. The updated centre of three cells is a function of that
triple. It knows whether its symbol changes and whether a head enters,
leaves or stays. On seeing a halting state go to H. Otherwise scan
left to right. At the first cell emit a new blank and save the first
cell with a virtual blank to its left. On each later cell emit the
updated previous centre and retain the last two cells. A last cell
has to be flushed before the empty-word switch, which emits nothing
in this model. Use end delimiters, with distinct start and end letters.
On the start delimiter emit a start delimiter. On the end delimiter
emit the updated last centre using the virtual right blank, a new
blank and an end delimiter. The head can move only one cell, so
the margins suffice. All buffers and the emitting table are finite.
Define unused cases arbitrarily.

To emit a chunk, prepend its **reverse** to v. The resulting word at
the switch is the reversed new tape with delimiters. A second scan
simply copies one letter per step, then switches back. This reverses
it again. Initialize with the finite delimited starting tape. Thus a
pair of scans simulates a step unless a halt is detected. This uses
only the usual [undecidability of halting](https://cs.uwaterloo.ca/~eblais/cs365/w25/undecidability).
One may code the alphabet into equal-length binary blocks. Buffer a
block in the finite control and prepend the concatenated block codes
of u at its last bit. The empty switch occurs at a block boundary.

## 3. Printing a configuration, with its own reductions

Use I = λx.x and [x,y] = λh.h x y. A tuple of any positive arity is
written ⟨x₁,...,xₘ⟩ = λh.h x₁ ... xₘ. A projection applies the tuple
to the corresponding selector λx₁ ... xₘ.xᵢ. With k letters and s
controls, use Scott words and selectors q̄ for controls.

    ε       = λe b₁ ... bₖ.e
    aᵢ w    = λe b₁ ... bₖ.bᵢ w
    q̄       = λx₁ ... xₛ.x_q

All displayed constructors are templates, with capture avoided.
In particular u v is a **word with suffix v inserted**, never an
application awaiting reduction. For a self parameter d define

    call(d,q,y,z) = d d q̄ y z    if q ≠ H
                  = I            if q = H.

In the following text d in each B is bound by the surrounding L.

    L = λd q y z.q B₁ ... Bₛ y z
    B_i = λw v.w (call(d,τ(i),v,ε))
                 (λt.call(d,δ(i,1),t,u(i,1) v)) ...
                 (λt.call(d,δ(i,k),t,u(i,k) v))
    B_H = λw v.I
    C_q(y,z) = call(L,q,y,z).

Use the B_i formula only for i ≠ H. The literal C terms have the
following deterministic weak head prefixes, even at free w,v.

    C_q(ε,v)   →* C_{τ(q)}(v,ε)
    C_q(a w,v) →* C_{δ(q,a)}(w,u(q,a) v).                            (1)

Supply four arguments to L, s to the control, two to B, k+1 to
the word, and at most one more to the chosen branch. At H use zero
steps. For other controls these paths take s+k+7 steps at ε and
s+k+8 at a letter. Take r = s+k+8. No suffix is inspected during (1).
If the run never reaches H, the initial C has an infinite weak head
computation, making strictly positive progress on every step. By
weak head factorization it cannot reduce to I, hence cannot equal I
in β. At a halt the displayed term is literally I.

## 4. A join that works before running the machine

Make Node(t;y₁,...,yₖ) the tuple with these k+1 fields. Denote the
first projection by P, the subsequent ones by S_a and the projections
from a control tuple by Π_q. Write x_q = Π_q x, with the application
left in place. Put S_ε t = t and S_{a w} t = S_w (S_a t). Use

    J = λd h.Node(h ε ; (d d (λt.h (a t)))_{a∈Σ})
    Tree(h) = J J h
    Box(m) = [m,I].

The indices in parentheses mean one field per letter in order.
A deterministic weak head prefix gives

    P (S_w (Tree(h))) →* h w.                                         (2)

Indeed a first selection a exposes Tree(λt.h (a t)) to the remaining
selectors. Induction and one more supply give the result. In
particular, w on the right is the literal word in §3. Also for
nonempty u the term S_u (Tree(h)) reduces to Tree(λv.h (u v)) by
contracting the composed handlers under their binders. For empty
u leave Tree(h) unchanged. No η is used.

Construct

    Z_q(w) = Tree(λv.Box(C_q(w,v)))
    X₀ = ⟨ (λg.Tree(λw.g (Z_q(w))))_q ⟩
    G  = λx.⟨ (λg.Node(g (x_{τ(q)} P) ;
                 (x_{δ(q,a)} (λr.g (S_{u(q,a)} r)))_{a∈Σ}))_q ⟩
    Xₙ₊₁ = G Xₙ.

Write Xₙ,q for Π_q Xₙ with parentheses around the application
where appropriate.

Here is a **computable finite join** ℓ : X₀ →* W and ρ : G X₀ →* W.
In each component, under λg, take W to have a Node with root and
children as follows. In the child formula put j = δ(q,a), u = u(q,a).

    root     g (Tree(λv.Box(C_{τ(q)}(v,ε))))
    child a  Tree(λt.g (Tree(λv.Box(C_j(t,u v))))).

On ℓ unfold the first Tree once. The root becomes g (Z_q(ε)) and
the children become Tree(λt.g (Z_q(a t))) after contracting the
prefix actions. Finish by (1) under the binders in every field.
On ρ the root argument X₀,τ(q) P reduces to Tree(λw.P (Z_{τ(q)}(w))).
Apply (2) at the empty word under the binder, then supply ε. In
each child project the component and supply its handler. Under
Tree this gives λt.g (S_u (Z_j(t))). Use the reduction after (2)
and supply the prefix to the abstraction in Z_j. With u empty it
is already correct. **No step of (1) occurs on ρ.** This is a join
of finite terms at open suffixes, independent of how long the run
lasts or whether it terminates.

## 5. What the fixed reading sees

Define literal terms by

    R₀(q,w)       = Z_q(w)
    Rₙ₊₁(q,ε)     = Xₙ,τ(q) P
    Rₙ₊₁(q,a w)   = S_{u(q,a)} (Rₙ(δ(q,a),w)).

Then there are deterministic weak head prefixes

    P (S_w (Xₙ,q g))    →* g Rₙ(q,w)
    P (S_v (Rₙ(q,w)))   →* Box(C_j(y,z)),   (j,y,z) = Φⁿ(q,w,v).       (3)

For the first line at zero, use (2) and supply w. At a successor
and ε use the root of the Node. At a w use the selected child,
the induction hypothesis with handler λr.g (S_u r), and one supply.
For the second line at zero, use (2) and supply v. At a successor
and ε the first line at row v with handler P hands the problem to
the preceding n with empty column. At a w use S_v (S_u t) = S_{u v} t
literally. In particular no reduction in a displayed C is needed.

Take the closed driver and its returns

    A = λd x.(P (S_{w₀} (x_{q₀} P))) (λm z.[m,d d (G x)])
    Uₙ = A A Xₙ.

The join of §4 in the argument gives U₀ =β U₁. Supply d,x, apply
both lines of (3) at v = ε and consume the Box. The weak head
result is exactly [C_j(y,z),Uₙ₊₁] for (j,y,z) = Φⁿ(q₀,w₀,ε).
The reading of the variable head under the binder needs no step.
This proves E(Uₙ) = C_j(y,z), T(Uₙ) = Uₙ₊₁ as raw syntax. In
particular (1) supplies the adjacent bound.

Any computable price bound in §1 would decide halting. Construct
the whole instance, apply the bound and enumerate the finitely
many parallel reducts of c within it looking for I, which is normal.
At a halt the search succeeds, and on a nonhalt it never finds I
within that finite search. This argument also allows a bound
algorithm only promised total on the indicated class of instances.

For the example at the start, take one nonhalting control, one
letter and an unused H. Start with one letter, emit two for one,
and keep the same control at each switch. The exterior marker has
shape L L q̄ w v. Test whether w is empty. This is a finite syntax
algebra in the sense of [Short joins §2](late-reductions.md#2-a-finite-algebra-can-look-through-a-full-development).
Keep the tree of binder and application nodes through depth five,
truncating deeper nodes. Use one fixed leaf value for variables,
and at a binder use the function at that leaf value before adjoining
the binder. The first word is the right child of the left child.
Under its two binders the body is a variable at ε and an application
otherwise. This gives exactly the stated unbounded gaps, hence
failure of ultimate periodicity in a single finite algebra.

## 6. Projecting one comparison

The question at the end of [Retained key](retained-key.md) concerns
the keys kₙ of a specific iteration of residuals. Here is why the
same obstruction occurs there. P still denotes the tree projection,
L the interpreter, and the Bᵢ the machine branches. Write P₀ for
the special term called P in Retained key. Here D will be a key
template, independent of the name of the decoder inside P₀. Take
the fixed literal template of Retained key

    F_c(z) = o c V(c,z) P₀.

Only the syntax is needed. The old z is inserted once. The receiver
below will do no work inside F. More generally the calculation works
with a fixed template exposing c and having a designated single
place for z. First take D(m) = m. Later D is another fixed template.

Replace [m,d d (G x)] in the driver by F_{D(m)}(d d (G x)).
Call this driver A′. Set u = A′ A′ X₀, c = D(C_{q₀}(w₀,ε)).
The written comparison is

    u →* F_c(A′ A′ (G X₀)) →* F_c(A′ A′ W) ←* F_c(u).                  (4)

Use the reading of §5 up to and including the supplies to the new
receiver, then ρ inside the old position. The other arm uses ℓ
only there. Count one parallel round for each ordinary contraction,
giving budgets p,q. These are computable for the whole instance.

### Following the old argument

Write a/b for the residual of a across b in a common-source
rectangle. Use the usual β residuals. Keep roots outside the
contracted redex, including enclosing ones. Cancel coincident
roots, carry a root in the body through substitution, and carry a
root in the argument to all uses of the bound variable, possibly
none.
Develop surviving copies in their own original round. Set

    V₀ = X₀,   V₁ = W,   d₀ = ℓ,   p₀ = ρ
    dᵢ : Vᵢ →* Vᵢ₊₁,                  pᵢ : G Vᵢ →* Vᵢ₊₁
    dᵢ₊₁ = (G dᵢ) / pᵢ,              pᵢ₊₁ = pᵢ / (G dᵢ).              (5)

Here G dᵢ means the path in the operand of the application. The
rectangle defines the next common endpoint Vᵢ₊₂. These Vᵢ are
states, separate from the list V(c,z).

The uᵢ of (7) there are A′ A′ Vᵢ. Indeed its b₀ is ℓ in the final
argument. Projecting over the two driver supplies copies that
argument path into the query and into the operand of G in the
receiver. These positions are disjoint. The query goes only to
the marker, the G copy only to the old position. The supplies to
the receiver do not inspect either copy. The residual left in the
old argument after pᵢ is therefore exactly dᵢ₊₁ of (5). The other
residual in that position is pᵢ₊₁. The remaining part of the forward
arm is the projected query with the same outer supplies. This
proves the assertion by induction, with idle rounds if needed.
In particular the query subpath can be tracked up to its Box
*before* the receiver supplies, even though its marker subsequently
has several copies.

### Why the projected queries still print literally

For clarity work temporarily with **inert** symbols χ_j in place
of L L j̄, so that a configuration is χ_j y z. At H put a single
inert symbol instead of I and omit its fields. Expansion back to
ordinary terms substitutes L L j̄, or I respectively. Call ordinary
β steps on the inert syntax administrative. Treat (1) on an inert
configuration as a marked move to the next inert configuration,
doing nothing at H. It abbreviates exactly the given finite path
on expansion. All other parts, including words, are ordinary
lambda syntax. A mixed path expands administrative steps and
whole marked moves. Steps on disjoint occurrences can interleave
by round. Grouped at their own occurrences, the steps implementing
moves must still be complete runs of (1). In particular, expanding
the halted marker to I can create a redex, as in D(m) = m m.
Such a newly created redex is not a residual of any written step.
It is never contracted in these projections.

The following projection fact is needed. Across an administrative
path, a path of administrative steps and whole marked moves still
consists of those two kinds of work. In the opposite direction
the administrative path stays administrative. Here the claim is
about the projections **after expansion**. Check one marked move
against one administrative redex.

* Disjoint actions commute. A redex properly outside the occurrence
  can copy it, erase it or substitute into it. Project the whole
  finite path (1) through that contraction. Each surviving copy
  is the same path with its free suffixes instantiated. This holds
  for each contraction of (1) because β contraction commutes with
  substitution at the specified redex. The outside root persists
  throughout the strip.
* At the occurrence itself χ_j has no administrative redex. The
  Scott prefix tested by the move has a variable head below its
  binders. Any administrative action within the occurrence is
  therefore in a suffix. The open calculation (1) never uses a
  suffix as an operator. A contraction there projects to exactly
  the surviving uses of that suffix, as seen by marking the free
  variable throughout (1). In the successor each supplied suffix
  is used once, or discarded at H. Conversely the move with a
  changed suffix is the same calculation with that substitution.
  At an empty word only the other suffix is present.

For administrative against administrative use ordinary β projection.
These checks tile strips and then rectangles. Copies in disjoint
places may be interleaved by round, or grouped by occurrence in
checking the strip. The checks apply also under binders. In
particular no computational step inside L has silently been
counted as administrative. The ℓ of §4 starts with administrative
steps followed by marked moves in separate fields, and ρ is
administrative. The proof uses only a mixed ℓ and an administrative
ρ with the indicated sources and common endpoint. It also works
with their administrative steps grouped into parallel developments.
Consequently by (5) all pᵢ are administrative and all dᵢ are made
of the indicated mixed work. The projected query paths up to their
Boxes are administrative too.

Now Vᵢ is an administrative reduct of Xᵢ, by induction using
G Vᵢ →* Vᵢ₊₁. In the inert syntax the query on Xᵢ reduces by
(3) to a **normal form**, the Box of a single inert configuration
with concrete Scott words. Hence the query on Vᵢ has that same
normal form. Its actual projected path ends at a reduct of the
preceding Box across the mixed path. Starting with a Box of one
concrete inert configuration, the only such changes are whole
moves on that configuration. Each again gives a Box of a concrete
inert configuration, administratively normal. This proves by
induction and confluence that the projected path has *already*
reached the required Box. The two normal forms in the inert
syntax agree regardless of how many whole moves took place at
the marker. There is no inference of syntactic equality from
mere β equality of the expanded markers.

Expanding and supplying the receiver therefore gives, literally,

    kᵢ = D(C_j(y,z)),       (j,y,z) = Φⁱ(q₀,w₀,ε).                    (6)

In particular this realizes the obstruction with the residuals
of (4), without reading a new proof of fixedness at each step.

### The specified K and approval

For I and identity D the same decision argument as in §5 applies.
For the target K of Retained key use its stipulated closed tester
for equality to I. In the notation of [Nested lists §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/nested-lists.md#2-changing-parameters-simultaneously)
write E₀ for its closed tester, distinct from the reading
operation E of §5. Take D(m) = E₀(m,I), leaving the application
in place, so
D(m) =β K exactly when m =β I. This part uses that archived
tester premise. Choose once a finite witness of price h for
D(I) =β K by enumeration. This h depends only on E₀ and K.
At a halt (6) gives j(kᵢ,K) ≤ h. On a nonhalt c is not β-equal
to K. Thus no total computable function of the whole script
bounds j(c,K) on every script for which some n has j(kₙ,K) ≤ h.
It would decide halting by finite enumeration on both sides.
Here c is literally k₀. As in the second assertion of §1, a
computable window W and enlarged radius R would give the
forbidden bound qW + R, by k₀ ⇒ᑫ ... ⇒ᑫ kₙ and the rectangle
inequality.

This still works if a proposed algorithm is required to succeed
only for approved scripts. Construct the actual script and an
index for it in the effective enumeration of all written trials.
Evaluate its total computable rejection test j(c,K) ≤ s. If it is
rejected the machine must halt. Otherwise run the promised
algorithm on the approved script and use its price bound. This
requires the approval rule of Retained key, with no additional
rejection of valid scripts. It tolerates any total computable
choice of that finite threshold.

**Scope.** We have not shown that any of these scripts minimizes
the weighted distance to P₀, nor that any uᵢ approaches an ancestor
of P₀. Equation (8) of Retained key is one-way. The question now
is whether the minimizing comparison forces a bounded approach
to that particular term, or gives another reason for separation.
A bound for all late cheap keys using the written square alone
cannot do this.

## 7. Checks and limits

The [temporary Lean test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8038302602)
has SHA-256
`7e397cf1fd92025cc02377ddbeefdae3d364ec80d49856e5ac936ec05faf0b87`.
From `formal/` build `lake build FrontierResearch.WeakHead` then use
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
PASS in Lean 4.33.1. The four axiom reports list propext and
Quot.sound. TapeRead.lookup checks (2) at the actual binary Scott
and tree constructors. TapeRead.Code.rows, columns and readAt
check (3) for arbitrary length, controls, binary words and a body
under both word binders, given Code.zero and Code.next. Those
hypotheses are the two weak head laws for supplying g to a
projected component. The finite tuple implementation of those laws,
the join, the residual proof and the undecidability arguments are
ordinary arguments, outside this Lean test.

Run `python3.12 experiments/resolution/return_machine.py` from the
repository root without -O. No seed or input. This
[finite experiment](../../experiments/resolution/return_machine.py)
compares direct transitions with deterministic weak head reduction
of the literal terms. For projection it uses the small receiver
o m [m,y] I in place of F_m(y). It builds both paths to the given
join and checks successive projections by transporting addresses
and bound occurrences, replaying the paths on ordinary de Bruijn
terms. It checks both the key and the whole remaining expression.
On the two-letter table the word 01 has budgets 168 and 91,
12 readings and four squares. For 100 these are 176 and 91,
eight readings and three squares, including a move to I. The
two-control doubling test has budgets 121 and 58, 22 readings and
six squares. A separate test uses the single running control of §5.
Among the first 40 readings the finite observation of an empty first
word succeeds exactly at 1, 4, 9, 18 and 35 (starting at zero).
All passed under Python 3.12.5. The first implementation storing
every intermediate tile was interrupted for memory use. A longer
projection run was also interrupted. Neither is counted as a pass.
The experiment uses identity D. The general tape simulation,
tester, listing program and minimizing condition are outside it.

An [independent review of §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8044373535)
checked the normal form inference in Lean and tested 138 squares,
including altered schedules and templates using the marker as
an operator. Each run covered at most six successive squares.
Only the normal form inference among these projection steps has
been checked in Lean. The argument for arbitrary runs is ordinary.
