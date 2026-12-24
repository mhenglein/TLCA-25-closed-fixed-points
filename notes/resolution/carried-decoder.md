# Which copy pays for a back expansion?

24 December 2026. [Question and first test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8035277618).
Started at ab4f0c0 and committed over 8918e3c. In the
[exceptional row construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/level-proof.md)
a cheap proof can use a print at a terminal which disappears in the
other proof. A [modified first back](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/first-back.md)
can even be the entire reason for a merger. Can we recover the actual
control from its last retained copy, at a price paid by the short proof?

The intended route is to take the program from the **retained** copy,
force the parameter of its output within the short comparison, rule out
the first change of ancestry even along an unbounded recurrence, then
use the exceptional row test on every closed solution. Only implications
proved below may be used. In particular, paying for the control and
bounding the first change of ancestry are different requirements.

## A bound independent of the number of copies

Use pure β and work in any fixed ambient set of free names. Write ⇒ᵏ
for exactly k parallel rounds, with idle rounds allowed. A weak head
step contracts the first redex on the left spine, leaving all arguments
unreduced, and stops at a binder or variable head. Write ↠ₕ for any
finite sequence of these steps. A zero is a term with no binder reduct.
This property is invariant under β by confluence.

Fix a β-normal abstraction

    A = λx. B(x) (x x)

where H = B(A) is a zero. The choice of x is fresh. The head of B(x)
is a variable. It may be x or an ambient name. Put G = A A. A **tail** is G or
U V with U a zero and V a tail. This definition puts no condition on
a zero except the absence of a binder reduct. A weak head step preserves
tails. At G the first step yields H G. At a nonempty tail the right
operand cannot be consumed.

**Retention.** If U →* A and V →* A and U V ⇒ᵏ W for a tail W, then
V ⇒ᵏ A. This holds even if U and V have different spellings. In particular
the cost bound does not use either of the given normalizations, nor the
number of nonempty layers of W.

Two facts used in the proof are worth separating.

1. If X ↠ₕ Y and X ⇒ᵏ Z, then Z ↠ₕ Z′ and Y ⇒ᵏ Z′ for some Z′. For one
   head step and one round the chosen redex is consumed or remains the
   head redex. The common corner follows by parallel substitution.
   Iterate first on the head path, then on the rounds. If Z is a binder
   or variable-headed, Z′ is Z itself.
2. If R →* x in the open syntax, then R[V/x] ↠ₕ V. If R →* x x, then
   R[V/x] ↠ₕ V (S[V/x]) for an S →* x. Use weak head factorization
   before substituting. In the second case the operand need not be
   literally V.

**Proof by induction on k.** With no step, U cannot be a zero so the
tail is G and V is A. If the first round preserves the outer application,
apply induction to the new operands. They still reduce to A by confluence
and normality.

Otherwise U = λx.L and the first round leaves L′[V′/x], with
L ⇒ L′ and V ⇒ V′. In open syntax L′ →* B(x) (x x). Factor this
reduction into an initial weak head path and reductions within the
spine. This gives

    L′ ↠ₕ C(x) R(x),        C(x) →* B(x),        R(x) →* x x.

Here B(x) has a variable head, since it is normal and B(A) is a zero.
At V′ the operator C(V′) is a zero by C(V′) →* H. Project this head
path over the remaining k−1 rounds by fact 1. The target is still a
tail. It cannot be G because the left operator stays a zero. No step
can consume the outer application. Thus R(V′) reaches a tail in k−1
rounds.

Now project the head path of fact 2 for R(V′) over these same k−1
rounds. Its target is again a tail. The source after the head path is
V′ (S[V′/x]), and both operands reduce to A. Induction at k−1 gives
S[V′/x] ⇒ᵏ⁻¹ A. Fact 2 and projection onto the stopped A give
V′ ⇒ᵏ⁻¹ A. Prepend the first round on V. This finishes the proof.

## Forcing a computation from the second copy

Choose any normal D and any zero Z with the following property, for
arbitrary arguments r,s,t,u.

    D I r s t u ↠ₕ Z,        I = λx.x.

For example, to build any particular zero H₀, replace every application
P Q of H₀ recursively by j P′ Q′ using a fresh variable j, obtaining
the normal expression H₀ʲ. Put D = λj r s t u.H₀ʲ and Z = H₀ᴵ. Then
Z →* H₀ by removing the inserted identities. One can use the same
construction with a program for H₀ instead of its literal spelling.
Use fresh names for all binders.

    M = λi j d.d
    B(x) = x M x D I
    A = λx.x M x D I (x x)
    G = A A.

The normal A has the property used above. In fact **for every open
C(x) →* B(x)** one has C(A) ↠ₕ Z. Factor the open reduction. The first
variable-head form is x m s t u with m →* M. Nothing needs to be known
about the concrete values of s,t,u. After substitution the head path
continues as follows, writing the names s,t,u for the instantiated
terms too.

    A m s t u → m M m D I (m m) s t u
              ↠ₕ D I (m m) s t u ↠ₕ Z.

To justify the selection at m, apply m to three fresh variables.
The result reduces to the third variable, so fact 2 applies with all
three arguments substituted. The D and I in the computation are the
ones in the newly exposed A. The D and I which could have been slow
to normalize in the emitting copy are discarded.

**Emission bound.** Let T be arbitrary with T →* G. Suppose also

    T ⇒ᵏ U V,        U a zero,        V a tail.

There exist L,R,S with

    U ↠ₕ L ⇒ᵏ R ↠ₕ S,              Z ⇒ᵏ S.                         (1)

The first hypothesis has **no cost bound**. The two weak head paths in
(1) may also be arbitrarily long. They carry a specific benefit in the
list application below. This is not a bound of 2k on the join of U and Z.

**Proof.** Factor the path T →* G at a weak head stop X Y with
X →* A and Y →* A. Project the prefix over the other path. Any head
path from U V changes only U. We have X Y ⇒ᵏ U′ V with U ↠ₕ U′.
Some round must contract the outer application or the left operand
would be both a zero and reducible to A.

At that first contraction we have exactly the situation in the
retention proof, with j < k rounds left. Write N for the new argument
used in the substitution and L′ for the new open body. We have
N →* A and

    L′[N/x] ⇒ʲ U′ V,             L′ ↠ₕ C(x) R₀(x),
    C(x) →* B(x),                R₀(x) →* x x.

Project the second path across the first. Since C(N) is a zero,
the application remains split. For some L with U′ ↠ₕ L,

    C(N) ⇒ʲ L,                    R₀(N) ⇒ʲ V.

As in the retention proof, factor R₀ openly, project over the j rounds,
and use retention on the resulting two operands. This gives N ⇒ʲ A.
Hence C(N) ⇒ʲ C(A) by congruence. A parallel rectangle supplies
L ⇒ʲ R and C(A) ⇒ʲ R. Project C(A) ↠ₕ Z over this last path.
We have R ↠ₕ S and Z ⇒ʲ S. Pad with idle rounds to k.

**One initial prefix suffices.** Suppose Z ⇒ᵈ P. There are L′ and W
such that

    U ↠ₕ L′ ⇒ᵏ⁺ᵈ W ⇐ᵏ P.                                          (2)

To see this, commute L ⇒ᵏ R ↠ₕ S in (1) into a head prefix followed
by k rounds to the very same S. For one round, use
[weak head factorization and postponement](../../formal/FrontierResearch/WeakHead.lean)
to split off its head prefix and move the remaining inside step past
the subsequent head path. For k rounds start with the last. Finally use
a rectangle on Z ⇒ᵏ S and Z ⇒ᵈ P. The result is (2).

## Reading an address-zero packet

This application is an **ordinary argument**. Use
[normal list generators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#2-normal-generators)
at positive addresses, with the same fresh free wrapper variable a on
both sides. At a positive address all new prints have a first field
β-distinct from t₀. They may print arbitrarily many other fields.
Let P be the one-node forest B₁(Q) with

    Q = ⟨t₀, K, R₁(K,p)⟩,

where packets are right-nested Church pairs, K and p are closed, and
R₁ denotes the level-one call in the exceptional row construction.
Only the tag and the second field matter for this argument. Take
a fixed decoder as above with Z ⇒ᵈ P. The forest P is a zero, even
though it can make arbitrarily many front expansions.

Suppose **T →* G** and T ⇒ᵏ U V with U a zero and V a tail, as in
the emission bound. Assume U is a finished forest at address one.
This means the source form of the ordered projection below, using
the positive-address generators. Each node has all its arguments,
with the prescribed literal index and a wrapper a M. Its tail is a
finite sequence of finished children at the next address ending at
the literal terminal for the current address. No pending exterior
blocks are allowed in U. One current M, possibly deep inside U, is
a literal right-nested pair ⟨t,c,Y⟩ with t =β t₀. Then it is the
only token with this tag and c and K have a join with respective
budgets k+d and k.

Indeed, use the [ordered expansion projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions)
on (2). This premise is in the archived dce106a history, outside
the main branch at 8918e3c. It permits a weak head prefix before the charged
rounds, allows children in the starting forest and tracks each existing
token through unfinished contractions. The selected token of U must
face the original token of P. A new print on that side cannot match
its tag, as common reducts of the packets give common reducts of the
first fields. The projection preserves both budgets on the two packet
sources. Reading through the two pair binders and their variable heads
preserves the budgets again. This gives the assertion at the second
field. If the starting second field is already a reduct of c reached
in e rounds, add e on that side.

Each old token is matched once, so two such tags would both require
the same single original token of P. There is also a computable bound
on the free prefix in this application. Let m be the largest size of
any k-round reduct of P. Each complete front on the root spine of U
adds one token. All of these tokens have disjoint representatives in
the common target by the projection, so there are at most m such
fronts. The head prefix has length at most 5m+4 for the five-supply
generator. This counts sequential head steps in that prefix only.

Thus a trial which depends on hiding K *just in the first emitting
copy* must still pay for the comparison with K in the above situation.
The argument did not require a separate alignment of every node of
the K program. Neither arm of (2) alone gives the conclusion.

### Why conversion does not suffice

Take K = I in this local assertion. Form U by changing just the K
in the second field of Q in P to the left-associated application of
d+2 copies of I. Put T = U G. Then T =β G because U =β P =β H and
G → H G. We have T ⇒⁰ U G. Nevertheless the changed field needs
d+1 rounds to meet I, since only its leftmost pair can contract in
each round. In fact T cannot reduce to G as U is a zero.

Even a literal trailing G need not come from the intended selector.
With binders fresh for an arbitrary U, take

    m = λi l d j r s t u.U,          A′ = λx.x m x D I (x x).

Then A′ A reduces to U G. The computation A m A D I reaches
m M m D I (m m) A D I and m returns U. The selector in the emitting
copy is executed, although that copy's D and I were dispensable
with the original selector. This is another reason to check the
forward reduction hypothesis on the source itself.

## Checks and boundaries

The [exact external Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8035868156)
has SHA-256
`78a6126fcbc696041801aeae8bf96b67cf8d16e5d52ef6dc66c40cde5b4b40d4`.
It was checked with Lean 4.33.1 on the formal sources at ab4f0c0,
unchanged at 8918e3c. With the imports built, from `formal/` run
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
The axiom reports for `CarriedHead.retained`, `release` and
`extracted` list propext and Quot.sound. The first is retention for
a normal carrier, the second is the open selection argument for the
concrete carrier, and the last proves (2), assuming normality of that
carrier, the specified decoding path and zero conditions. This tests
the actual weak head and parallel relations, including reductions under
binders. It does not formalize the ordered list projection or a global
separation.

The test uses a changed address-zero terminal. It does not establish
the same bound for the older literal first-back program. It requires a
display of U V on the charged side and a reduction to G on the other
side. An unfinished child or a decoding intermediate is not yet a
finished forest. The argument does not provide an address-zero
projection for arbitrary competing terminals. For a different use
of retention with just one list, see [the key comparison](retained-key.md).
There is still a global issue. When a comparison is passed down
a long chain of recursive packets before reaching this situation, one
needs either a computable bound on the depth or a price bound that
does not grow with it. An implementation must also handle the literal
self-referential dispatch and its costs. No finite count above one
has been obtained.
