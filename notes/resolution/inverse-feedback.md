# Trying to force fixed points to be invertible

24 December 2026. [Continuation on #150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8025976747)
at draft e206d6b. Use pure beta on finite closed terms.
Use [the unit construction](invertible-words.md), in particular
its literal recursive calls with the final numerical tag. Products
of unary programs are composition at a free last argument.

## Question and first tests

Take a finite group G. Can we fix every one of the corresponding
units and have *every* fixed input acquire a one-sided inverse?
If both steps work simultaneously, the total count is |G| by
the one-sided inverse theorem. One must count fixed terms even
if the program never reaches their data by head reduction.

First install the table on the **actual unit spellings**. Test
circular separation by descending to the body of a shared binder
in a common reduct. Then try to generate infinitely many solutions
outside the table. Rather than supply a literal implementation of
the desired units at all stages of a computation, allow their data
arguments to be arbitrary closed programs giving the appropriate
numerals. Compare this with adding the inverse constraints for
*all* inputs with a proof of fixedness. Test whether the latter
really establishes the same bound on the number of units. If
these fail, isolate any necessary property of a successful proof
that a solution must be invertible.

## 1. Any prescribed dynamics on all the units

Let G have names as in the unit construction. Let f be **any**
self-map of G computed on names, so equal group values are sent
to equal group values. All choices of f for a finite group work.

There are P and F as in that construction with exactly G as the
group of units, such that

* F(U(g)) = U(f(g)) for all g.
* F sends every other closed class, including classes outside M,
  to a nonunit of M, injectively on those inputs.
* For **each** n ≥ 1 there is a closed injection of all the
  closed classes into pairwise disjoint orbits of least period n
  consisting of nonunits. In particular with f the identity there
  are infinitely many other fixed points.

We need to prove the first two claims without assuming that
the U(g) at the actual installation are distinct. We also
want to know whether the proof survives a delayed supply of a
numerical name. Use the same Cᵢ,Lᵢ,Rᵢ and loads as in
[§3](invertible-words.md#3-keeping-the-weight-visible-until-the-binder).
Write D for their generator as there. For each numerical name a
the only keys to be installed are the **literal abstractions**

    K(a) = λb.C C Aₐ C C b

in composition notation, i.e. the body is
C(C(Aₐ(C(C b)))). Give W_K(a) weight f(g(a)). For example
an instruction whose first letter is W_K(a) uses the displayed
expression for K in its template. All calls to C there are
realized by p p d t as before, where p receives D. Permit any
name computation a convertible to its numeral, also in the
literal tag of Aₐ. The required lists of total weight 1 are c.e.
without testing equality of any keys. No program has to see
its own eventual solution set. The expression for F is unchanged,

    F x = λb.C(C(W_x(C(C b)))).

### Checking the supply and escaping all of it at once

In fact a single closed program T works simultaneously for every
closed unary program h. For k,l ≥ 0,

    Fᵏ(T(h,u)) = Fˡ(T(h′,v))
       iff  h = h′ and h^(m−k) u = h^(m−l) v for some m ≥ k,l.            (1)

There is no restriction on u,v. In particular for injective h
this is a copy of the reverse action of h, with all missing
forward iterates of F adjoined. On each slice for fixed h, write
u ~ v if hʲ u = hʲ v for some j ≥ 0. This is an equivalence since
a comparison advances to any larger j. The action u ↦ h u on
these classes is injective by definition.

Use a literal pair ⟨x,y⟩ = λz.z x y with the two usual
projections fst and snd. Set

    T(h,u) = J J ⟨h,u⟩
    J = λj r b.C(C(W_(j j ⟨fst r,(fst r)(snd r)⟩)(C(C b)))).

The pair is the last operand right up to consumption,
immediately followed by the binder on b. Hence

    T(h,u) = F(T(h,h u)).                                                (2)

For the first comparison allow only the programmed letters and
the extra W_T(h,u). Take weights in the direct product of G and
a free monoid with distinct generators ([h]β,[u]~), and give the
extra letters these generators as weights. These weights are
for *displayed spellings* until the comparison is proved.

Run the common-reduct induction of
[§4](invertible-words.md#4-every-cut-and-every-comparison).
The only new case is a meeting of W-letters. At the rigid Ω
and literal pair the labels have a common reduct strictly
inside the comparison. Two K's expose binders with a smaller
common reduct of their bodies. These are words, so by induction
the two group values g(a) agree. Their f-values agree too.
One K and one T cannot meet. A common binder would have in
its body a smaller comparison of a group word and a word with
one extra free generator. For two T's, factor both paths to the
specified common reduct of the keys. Before exposure the last
operand reads h and u up to beta by pair cancellation. After exposure,
induction on the shared body gives

    ([h]β,[h u]~) = ([h′]β,[h′ v]~),

which also gives the two original labels, by the injection on ~ classes.
This closes the induction. Even for h = I there is still
strict descent in the body comparison, even though the same
two keys can be requested again.

In particular the assignment to K is consistent. The unit
construction now applies without any extra T letters in its
instructions. It proves the first two assertions, since K(a)
represents precisely U(g(a)). The T's cannot equal any unit and
can meet one another only with equal labels, by exactly the same
comparison. Conversely, equal labels give equal T's by
iterating (2). For (1), choose d ≥ k,l and use (2) to write
both sides with d copies of F applied to two T's. Cancel them
by injectivity on nonunits, which are preserved, and use the
label calculation. The witness m on the right can be increased
as necessary, so the implication goes both ways.

For least period n ≥ 1 use h acting by cyclic successor on
the first coordinate of ⟨i,u⟩ and preserving the second, with i
a numeral modulo n. Take u ↦ T(h,⟨0,u⟩). Equation (1) gives
exactly the claimed periods and disjointness. In particular
taking h = I directly gives a closed injection into fixed
points with no inverse. Neither T nor the action of h is part
of the installed table.

## 2. Granting an inverse to every certified solution

Here is the opposite test. Use **no** unit table from §1.
For each finite proof of X = F X create a name, and impose an
involution law for its key. It is possible to implement this
without identifying different certified solutions, even in the
presence of all the word instructions. But the order of the
group is no longer controlled.

More precisely there are P,F with these properties. Write S for
the actual set of fixed classes of F.

* F is injective on the entire closed quotient and has its image
  in M. The preimage of the group of units is exactly S.
* The group of **all** units of M is the direct sum of copies
  of the order-two group indexed by S. Its distinguished basis
  is precisely S as a set of elements of M. In particular P is
  not fixed. Every fixed X has composition square P.
* A periodic point outside S has no unit anywhere on its orbit.

Indeed for any proposed text f₀ use the free vector space over
the two-element field on its fixed classes. Names can be finite
lists of closed terms with finite certificates x = f₀ x, sending
invalid codes to the empty list. A sum is zero exactly when,
after concatenating lists, there is a pairing with a beta proof
at every pair. This is c.e. uniformly in the text, including
the empty list. Assign to each certified X the name with its
one certificate. This assignment is automatically consistent
by the definition of the vector space, without knowing which
proofs represent the same class. Apply the unit construction to
these data. Choose the numerical index of the instruction
program so the proposed text is its own actual F. As in
[Own row](own-row.md#the-construction), this is numerical
self-reference on the finite templates. Each instruction is
selected by a bounded trial on a proof, without any evaluation
of the proposed operator. In particular this is not an oracle
for equality of the basis vectors.

The result follows from the unit theorem. Each fixed X equals
its own image, the basis unit for [X]. All basis elements
occur since they are indexed by actual fixed classes. All other
inputs give nonunits, injectively there, and no nonfixed input
can map to a fixed point by injectivity. This proves the claims
including the periodic assertion. For finite |S| = k the order
of the unit group here would be 2ᵏ, with **k still unknown**.
The same reasoning works with a free abelian group by pairing
opposite signs. The two tests in §§1 and 2 have different P's.
They give no reason for the order from the first to bound the
order from the second.

## 3. What is impossible with an abstract fixed-point equation

There is a restriction on **any** proof that x must be a unit,
independent of how the units are programmed. Adjoin a fresh
constant c, and impose c = H c for H in a family of closed unary
programs. Use finite equational reasoning by beta and these
equations, allowing rewriting inside arbitrary terms, including
under binders. There is no rule substituting for c in the axioms.

Let D be the monoid of words in H, including identity. Assume
common right multiples **openly**. For p,q in D there are r,s in
D with p(r z) = q(s z) in ordinary beta at fresh z. This covers
a single operator F, and also commuting families with open laws.

**Constant consequence.** For any T(c) and any Y without c,

    T(c) = Y in the extension
      iff   T(p z) = Y in beta at fresh z, for some p in D.             (3)

Other free variables are allowed. The right side is invariant
under ordinary beta conversion. For a change of one occurrence
it suffices to compare

    T₁(c) = B(c,c),               T₂(c) = B(c,H c)

for any two-hole expression B. If B(p z,p z) = Y, then
B(p x,p y) = Y at independent fresh x,y. To see it, lift a
reduction from the diagonal to a common reduct with Y. Splitting
a free name cannot affect any contracted redex. The common reduct
has no such name and is unchanged. Choose r,s with

    p(r z) = H(p(s z)).

Use x = s z and y = r z on the split calculation to get
T₂(p(s z)) = Y. Conversely, split B(p z,H(p z)) = Y in
exactly the same way, using x = r z and y = s z to get
T₁(p(r z)) = Y. Both directions allow other unchanged c's by
putting all of them in the first hole. Starting at Y proves
necessity in (3). For sufficiency substitute c for z and use
the word equations.

In particular, suppose the original family has two different
common fixed classes A,B. Take a monoid M of closed terms with
a closed multiplication and identity P. Assume the multiplication
is associative on **all** closed inputs and A,B are in M.
There can be **no** term J(c) for which equational proofs
in this extension give both

    c · J(c) = P,          J(c) · c = P.                                (4)

No group-size assumption is needed. Of the identity laws we
need only A · P = A and P · B = B. For a multiplication only
associative on M one must additionally be able to put the
instances used below in M. For composition on actual abstractions,
associativity holds on all inputs. The same applies to a
multiplication obtained by first mapping inputs into a retract.

Indeed (3) and a common right multiple give one p for both
conclusions. At arbitrary closed t set m = p t, w = J(p t),
so m · w = w · m = P. The closed program

    E(x,y) = (p x · w) · p y

satisfies E(A,t) = A and E(t,B) = B. This contradicts the
[two adjacent tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/diagonal-chains.md#1-the-two-adjacent-tests).
For completeness, if such programs exist at every t, prepare
two terms t,s waiting for certificates of those equations and
also D(B,s) = B and D(s,A) = A. The latter pair is available by
interchanging arguments. On success use the original finite
texts of both waits to prescribe

    U = E t,   V = D s,
    x = Θ(λz.E(A,V z)),              y = Θ(λz.U(D(B,z))),
    t = V x,                         s = y,

with a single fixed-point combinator Θ. Numerical self-reference
implements the joint search and these replies. Unfolding gives
x = A and y = B, so t = A and s = B. Both abstractions supplied
to Θ now equal λz.U(V z), forcing A = B.

Thus even a **nonuniform** method assigning a two-sided inverse
to some p t for every t, allowing the word p to vary with t,
is impossible under the same conditions. For the monoid of §1
a one-sided inverse inside M also suffices by the unit theorem.
This last application to (3) would require membership in M on
the resulting instances, for example by projecting both factors
in the claimed equation. It is not legitimate to transfer an
inequality, an arbitrary membership condition or an equation
with c on both sides by (3).

## Checks and boundary

Lean 4.33.1 from formal/ at draft e206d6b, using
`lake env lean --stdin` on temporary files outside the repository.

* LoadKeys.lean, SHA-256
  `6354b88be0404065495796db3282a35f7f94457ff8a818dc64c8869570412dc8`.
  PASS. LoadKeys.read permits the comparison of rigid letters to
  assume uniqueness of word weights only inside their common
  endpoint. LoadKeys.readKeys checks the comparison of pending
  pairs or exposed binders given the head shapes and a functional
  rule from body weight to key weight. The function can be
  partial as in the inverse on the range of the shift on ~ classes.
* BackOrbit.lean, SHA-256
  `e2ed60cf91181ead938281e6d6393c973318a18fbf06612b42c89de2ddd82ebc`.
  PASS. BackOrbit.exactOrbit derives the orbit test from (2),
  injectivity on a preserved set and reading common labels up
  to a common iterate. Use pairs (h,u) for its label space.
  Both files report propext and Quot.sound.
* OreChange.lean, SHA-256
  `9106d67273e81424eba9f1099beb276801249994f78871f2831d1f6aaca239c6`.
  PASS. OreChange.change checks the two choices of right multiple
  under an explicit diagonal-splitting hypothesis. OreChange.two
  checks the program at the adjacent tests. Neither uses axioms.
  The abstract split hypothesis is justified only for the open
  equalities in (3), not from equality on the closed diagonal.

These are checks of particular inferences. The programs, strict
weight reading for the specific letters, numerical self-reference
and the application to whole equational proofs are ordinary proofs.

The route that forces an inverse from the formal equation alone
stops at (3). In contrast §2 uses **concrete certificates** and
thus can force inverses. Does a successful finite construction
have a way to control the new generators by using those proofs
without already having to separate the fixed classes? Neither
§1 nor §2 makes the two requirements hold together. The
[unrestricted question](../../research/problem.md) is open.
