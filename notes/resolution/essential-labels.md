# Removing the argument at every requested label

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
Base 3120138. Pure beta on finite terms, including divergent ones.

## Question and route

At a single σ, could **every** argument-carrying label in the
[earlier test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/argument-shift.md#replacing-a-buried-call-can-remove-the-argument)
admit an actual erasing replacement? In
[the preceding example](all-shift-choices.md) the closed choices
supply observers but no such erasing replacement is possible.
Answering this would decide whether varying the labels alone
can always protect a shift from nesting. It would leave the
problem of giving a general separation argument if changing a
nested call really can destroy the last copy of the input.

Use a sequence R_i of successive applications, the ith carrying
a label computed on its **own operand** R_{i+1}. To recover the
desired h b from that operand, first reconstruct the entire
prefix, including the ith application. The resulting definition
is recursive but all uses in the reconstruction are finite
unfoldings. The first possible failure is accidental erasure
of b in the original infinite sequence. Test preservation by
following the last operand in an exact head factorization.
Check the prefix equations in temporary Lean. Then try
distinguishing actual fixed terms by examining the positions
at which two uses of their state have been consumed. Give a
full count independent of whether the marker test succeeds.

## Result

Yes. There is one closed argument update σ and one closed operator
F of the form

    F = λy a v.Ω (v K) (y (σ a) ⟨v K,a⟩),                                  (1)

with all of the properties below. Here Ω = δ δ, δ = λx.x x,
K = λu v.u, I = λx.x, and pairs are λk.k l r with fresh k.
Take the fixed point

    B = λd w.Ω w (d d w),                 X = λa v.B B (v K).

In fact X is fixed for **every** σ in (1). The recursive pair
projects back to v K, and X discards its first operand.

* Every closed input to σ has the same value. Every positive
  iterate on a fresh b needs b, which means that no reduct loses
  the free name. Let h = H H, H = λd a.d d (σ a), so h b = h (σ b).
* Use the bare calls of [§1 below](#1-the-terms) for this same
  F. Choose **any** expression m(b) with only b free, needing b,
  such that m(σ^j b) = m(b) for some j ≥ 1. Some reduct of
  σ^j b contains one actual bare call U(d) with m(b) →* d.
  Replacing just that site by X lets the entire result lose b.
  The same holds in a reduct of h b. This includes every finite
  number of label fields h b, every tag and every choice of fixed
  normal marker. One can choose them after seeing the entire
  operator. The statement even holds for nonperiodic labels if
  the requested m(b) is specified as any expression in σ^j b.
* There are also working sites for arbitrary uniform programs
  with a labelled periodicity proof, and for all the closed
  choices passing the two tests in the preceding note. The
  precise sense of matching those programs is given in §3.
* Even for this very family of bare calls, **different invariant
  labels give different fixed points**. There is a closed injection
  into the fixed points outside all productive choices and outside
  X. The total is aleph_0.

This separates a successful change at a buried call from an actual
collision of two fixed terms. The latter requires **one common
endpoint** fitting both histories, which does not follow from the
changes, even if they work for every proposed label. The proof of
separation in §4 uses the persistent Ω and is special to (1).

## 1. The terms

A closed normal G with G I reducing by **head steps** to F will
be installed below. Use

    L = λd q a v w r.q I
    C_g(d) = λs.s L g d (s s)
    U_g(d) = C_g(d) C_g(d),                 U = U_G.

Mixed calls C_G(d) C_G(e) reduce to F U(e). In fact their first
two head steps give C_G(e) L G d U(e) and then
L L G e (L L) G d U(e). Supplying the six arguments to L gives
G I U(e), as required. Thus U(d) is fixed even at an open d.

Use Church numerals with o for zero and s for successor.
Take programs e and E which together enumerate the following
pairs, allowing repetitions. The first entry e i is an arbitrary
closed unary program. The second E i is one of the following.

1. An arbitrary closed binary program Y such that Y f d is periodic
   under f with f,d free, witnessed by a finite positive return.
2. λf d.Y f for any eligible closed Y in
   [All shift choices](all-shift-choices.md#result).

Both lists of certificates are computably enumerable, and one
can use the same total coding of candidates with finite proofs
as there, giving each pair an index. Only beta conversion to
the enumerated expressions is required. At every closed i equal
to a numeral, (E i) f d gives an infinite succession of unary
heads f with f,d free. In case 1 this follows by iterating the
witnessed equation and using exact head factorization to every
finite depth. In case 2 use the two-input test as before. In
particular, changing the representation of i does not change
this fact. Write J(b) for the literal normal-generator classifier
of all pairs of closed terms in the preceding example. It agrees
on all closed inputs, and J(b) needs b by the wrapper argument
there.

The following are literal, finite templates. For a closed index i
and a prefix function k, put

    P(g,i,k) = M M,     M = λp w.U_g(e i (k (p p w))) w
    T(g,i,k) = N N,     N = λp w.(E i) (g I) (e i (k (p p w))) w
    k ∘₁ p = λx.k (p x).

Define D_g by the following **textual** abbreviations inside
the body, with no free references to D_g.

    D_g = λr i k b.p (t (r r (s i) l b))
          p = P(g,i,k),         k' = k ∘₁ p,
          t = T(g,i,k'),        l = k' ∘₁ t.
    R(g,i,k,b) = D_g D_g i k b
    S = λg b.R(g,o,I,J(b)).

The order of these definitions is important. The label in P uses
its own application p p w **as data**. Neither its unfolding
nor any call on the prefix k has to terminate. The same holds
for T. The prefix uses only closed programs when g,i,k are closed.

### Supplying the normal code

Let S# = λj.Ŝ. In the hat replace every application m n recursively
by j m̂ n̂, with j fresh. Then S# is normal and S# I reduces to S.
Define

    A = λr d c y a v.(d d) (v K)
             (y ((c I) (λi.i r r δ c) a) ⟨v K,a⟩)
    G = λi.i A A δ S#                    σ = (S# I) G.

Here A,G are normal. The head steps from G I reach A A δ S#
and then **exactly** (1), with (S# I) G as the shift. The
additional code argument avoids a normalization assumption on
the body of the exposed F. In particular P and T really do
install the same G and the same shift used in (1).

## 2. Why the unedited argument survives

All closed σ inputs agree by the inner J. We prove that every
iterate on free b needs b. In particular no amount of duplication
inside the prefix calculations can dispose of the last copy.

Here is a size detail concerning S# I. A decoration is the insertion
of finitely many identity applications I u around subexpressions u,
including below binders. Any reduct v of a decoration of t reduces
further to a reduct of t with at most as many nodes as v. Track
the extra I's. Their own contraction simply forgets an insertion.
An ordinary redex still contracts in the undecorated reading,
copying or discarding insertions as appropriate. This gives
the assertion by removing surviving insertions at the end.
The assertion including the size bound is checked in Lean below.

Take expressions p of either of the two kinds below.

* U(d) for **arbitrary** d.
* An expression productive at f, with possible additional free
  parameters, with G I supplied for f and arbitrary terms supplied
  for the other parameters. In particular this covers the operator
  in T after taking w.

Every p has a deterministic weak head prefix reaching F p'
for a p' of one of these kinds. For U take p' = U(d).
In the other case specialize the head steps to the displayed
substitution and use the exact head steps of G I. No label d
is tested in this prefix.

Start at b or J(b). Close under the following constructions, with
u a member, i closed convertible to a numeral, k closed, and
w arbitrary. All are literal applications.

    p u,        p u w,       P(G,i,k) u,       T(G,i,k) u,
    R(G,i,k,u),              S G u,            σ u.

In S G u the argument goes into J(u), so also close under J(u)
at every u. The old-wrapper proof applies unchanged to all u
with fresh names. Neither p nor any label needs to be closed.

Every reduct of a member contains b. Induct on the size of the
endpoint, using the following order **within one size**.

1. For b this is immediate. For J(u), mark its input below the
   wrapper. A reduct retains at least one such copy, by continuing
   the exterior on a fresh letter to a finished forest. Use the
   induction hypothesis at that smaller copy. See
   [the preceding wrapper proof](all-shift-choices.md#a-test-on-actual-changes).
2. For p u and p u w, until u is consumed, the exact weak head
   factorization leaves a smaller reduct of u in its own operand
   position. After consuming it we have

       λv.Ω (v K) (p' (σ u) ⟨v K,u⟩),                                  (2)

   possibly with w waiting or just supplied. In all three cases
   the final operand of Ω in the body supplies a strictly smaller
   reduct of p' (σ u) z for some z. The operator Ω cannot expose
   a binder. For w supplied use the substituted z, without
   requiring anything of that term.
3. For P and T at u the last operand is available before consumption.
   On consumption use case 2 at the same endpoint, with the
   displayed label, which may contain the input u many times.
4. For R the last operand again remains until consumption. The
   first step of the sequence then gives

       p (t (R(G,s i,l,u)))

   with the abbreviations of D_G. Use case 3 for the outside P.
   The argument t (R(G,s i,l,u)) is itself a member.
5. For S G u the same reasoning gives case 4 with input J(u).
   For (S# I) G u, before the head contraction of S# I we
   have u as a separate operand. Immediately after that contraction
   this is a decoration of S G u. By the size observation the
   endpoint reduces to one covered by case 5 for S G u at no
   larger size. A reduct cannot recover a lost free name.

The induction includes reductions beneath every waiting binder.
In particular it does not depend on comparing the length of the
sequence to the length of any path to a common reduct. It proves
the required assertion for all iterates at b. Also h b needs b by
the last-operand calculation for h in the preceding note, now
using ordinary σ applications throughout.

## 3. Where to make the change

For a fixed j ≥ 1 first take the shift at σ^(j-1) b to

    r₀ = R(G,o,I,J(σ^(j-1) b)).

Write p₀,p₁,… for the closed P,T operators occurring successively.
After each operator update the prefix k₀ = I by
k_{n+1} = k_n ∘₁ p_n. The even r_n are the remaining R
terms with the same input. The odd r_n are the intermediate
T applications to the next R term. In particular

    r_n →* p_n r_{n+1},
    k_n (p_n r_{n+1}) = p₀ (… (p_n r_{n+1}) …) = r₀.                    (3)

These are finite calculations at each n. The first arrow uses
one sequence step for even n and no step for odd n. The closed
prefix functions k_n are fixed before opening any selected p_n.

Choose a closed d₀ with d₀(σ^j b) = m(b). For an invariant
label use d₀ = λb.m(b). Choose an even n corresponding to an
index i with e i = d₀. Keep all earlier operators uncontracted
while exposing p_n r_{n+1} by (3). The two head steps of P at
that input give

    U(e i (k_n (p_n r_{n+1}))) r_{n+1}.

**Including p_n itself** inside this label is what makes (3)
apply. The label is equal to m(b), so reduce its copies under
the two halves to one common reduct d with m(b) →* d. Do not
open the call. In particular both halves still contain b when
m(b) needs it. Change this **one** U(d) to X. The remaining
operand r_{n+1} is discarded by X and no b occurs anywhere in
the earlier operators. Thus the whole expression now loses b.
For h b first take j of its two-step head blocks. These place
the calculation just given in the sole argument of the closed h.

For an odd n use a prescribed binary Y from the enumeration
together with d₀. Then T at this input gives a functional site

    (E i) (G I) (e i (k_n (p_n r_{n+1})))

in the very same position. It is convertible to Y F m(b).
Advance just the site to **a common reduct** with that term.
Changing the result to X again allows loss. There is no claim
of a literal pair of halves for an arbitrary Y. For an eligible
closed unary choice in particular the site can be brought to
a common reduct with Y F. In this case one also gets the whole
closed observer of the preceding note at j = 1. Abstract over
the site and b in the displayed expression with earlier operators
still uncontracted. At Y F the result is λb.σ b. At X it is a
constant abstraction. It is harmless that this kind of site
itself might have no b.

## 4. Why these changes do not identify the terms

There is a stronger statement which does not require the special
sequence. For **any** equation (1) with a normal G and the stated
head path G I to F, consider all expressions m(b) on one free name
(allowed not to use it). Put

    Y_m = λb.U(m(b)) b.

Then, with equality of labels taken at the free b,

    Y_m = Y_n   iff   m(b) = n(b),             F Y_m = Y_{m ∘ σ}.         (4)

The second equality follows from the open reduction U(d) →* F U(d)
and (1) under the binder. Thus precomposition by σ on these open
expressions is embedded as an action, including all return times.
In particular any distinct labels invariant under **one** shift
give distinct fixed points.

Here are the details of the cancellation. Take two fixed inequivalent
labels d,e, allowing free variables. Suppose there is a common reduct
of U(d),U(e), or of U(d) u w and U(e) u' w' at **any** operands.
Choose a smallest such endpoint, taking both kinds together and
allowing extra free names to open binders.

* For the first kind, before the first head step we see the two
  halves with reducts of the labels. Two such stops would identify
  d with e. After the first step, until the recursive operand has
  been consumed by F, the last operand is a reduct of U(d).
  Two stops of this kind give a strictly smaller common reduct.
  The two kinds cannot meet. A half has just one leading binder
  with a variable head, whereas U(d) reaches two leading binders
  and an Ω head. This also covers all waiting stops of G I.
  After F consumes its recursive operand we have a binder over a,v
  with body Ω (v K) (U(d) (σ a) ⟨v K,a⟩). Such a stop requires
  the corresponding binder on the other side. Its last operand
  in the body yields a smaller comparison of the second kind.
* For the second kind use the exact head calculation (2). Before
  taking u we have M r z, with M a reduct of U(d). With only w
  pending we have a single application to an abstraction whose
  body has Ω head. After taking both we have Ω r z. The middle
  stop has an abstraction as operator of the last application,
  the others have applications. The first and last stops cannot
  agree since M exposes a binder and Ω cannot. Matching first
  stops yields a smaller comparison on the pure operators. At
  either of the other two matching stops descend to the last
  operand of Ω, under the binder when necessary. In both cases
  it gives a smaller comparison of the second kind.

Internal steps in a head binder or a spine operand here are exactly
those permitted by weak head factorization. The Ω retains its two
operands and every further reduction of it alone is reflexive.
All possibilities contradict minimality. Apply a putative equality
of Y_m and Y_n to b and one more argument to prove the first
equivalence of (4). The reverse direction is by congruence.

Now take d = m(b) needing b. First U(d) itself needs b.
Indeed track the mixed call as in the preceding note. Any surviving
call keeps a reduct of d in both halves. If none survives, for N
above all encountered generations read the marks of generation i
as F^(N-i) x for a fresh x. At each opening the new reading under
F agrees with the previous one. Thus F^N x is convertible to an
expression with no free x. This is impossible by expanding (1)
to N levels. Inside the Ω heads a variable-headed application
of x persists. This argument does not assert that F^N x b
retains b for arbitrary σ.

No Y_m of this kind is Y F for productive Y f. Run the second
comparison above after supplying b and one more variable, now
between U(d) and the closed operator Y F with operands. On the
closed side each head iteration leaves some P'[f := F] with P'
productive, hence another closed operator exposing a binder.
Minimize over these operators, all operands and all extra free
names. The before-consumption comparison would give a reduct
of U(d) equal to a reduct of a closed term, which is impossible
by the preceding paragraph. Every other case descends strictly
as before. This also applies when Y is only known to satisfy
the two periodicity tests.

For the special σ take m_t(b) = λk.k t (h b) for every closed t.
These labels need b and are invariant since h advances the state
by one shift. By (4) they give an injection of all closed beta
classes into fixed points by one closed program. By §2 these
points applied to b still need b, so none equals X. They all
admit the actual single-site changes in §3. Yet by the preceding
argument none is even the result of a productive choice at F.
The upper bound aleph_0 is by countability of all finite syntax.

## Checks and scope

From formal/ at 3120138, Lean 4.33.1, lake env lean --stdin with
each temporary source, PASS. Both printed axiom reports give
propext and Quot.sound.

* MovingPrefix.lean, SHA-256
  `a8065dae7b1a400f3543b1e9b2977ea42e6ea313c0431b82429cc8dc1ce374e4`.
  Theorem site checks (3) and the cut on the actual beta syntax.
  It takes the successive forward steps, the local opening with its
  label equation, the comparison of the requested label with the
  program applied to r₀, transport of reductions through the call
  template, and erasure of the remaining argument by X. It gives a
  reduct of the requested label at the right position and a path
  after the change to the same prefix at the erased value. The
  initial attempt used a reserved word as a theorem name.
* CleanCode.lean, SHA-256
  `e7ffbc1f49cc3f0fff67ba868f8aec4d1ba55e7ad58d27173392cbb25b230211`.
  Theorem clean verifies the projection of all reducts through
  arbitrary identity insertions, including copying, steps below
  binders and the inequality on nodes of the endpoint.

The proof of (2) also uses the exact split checked in PendingState
in the preceding note. These are local tests. The result on
arbitrarily many labels, separation and the count are ordinary
proofs. This settles the question about one common shift in
[Argument shift §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/argument-shift.md#4-tests-and-limitations).
It neither solves Q001 nor supplies a finite-count candidate.
The remaining issue is to extract **compatible** changes from one
joint endpoint when the recursive call is no longer protected by
a permanent Ω with a known number of operands.
