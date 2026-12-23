# Which divergent arguments can hide a recursive call?

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
Draft f71f1f6. Use finite untyped terms up to beta only. Include
divergent arguments. A zero is a term with no abstraction reduct.

## Target and tests

Suppose an operation preserves functions of a tuple of arguments
D(n). Can a finite fixed set also contain a function using n more
generally? The test with one normal argument in
[Nested state §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/nested-state.md#3-a-power-test-for-an-applied-argument)
leaves the case of divergent arguments open. For example, a single
redex of the recursion can also be a subterm of an argument. Cutting
it may destroy the entire presentation. Ordinary omission of n
does not have this difficulty. The special case F x b = M x (x b)
already falls under [Erasing arguments §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#3-simultaneous-equations-with-arguments)
with an empty retained tuple. A separate proof for composition
words alone would not bypass the obstruction.

Use arbitrary zero arguments, including tuples with common
subterms, unbounded copying and different exposed variables.
First try the old counterexample with n Ω. Change the recursive
implementation, retaining a prescribed normal code at every
live recursion site. Test the last step by joining a supposed
factorization to a reduct of each given argument. Try to make
a site persist even under further reductions. Test the cutting
calculation on open terms in temporary Lean. Then try removing
the open preservation assumption at a closed coefficient that
cannot supply a binder. For the unrestricted question one must
still produce such a presentation or handle operators that have
none.

## 1. Statement

Let n be a nonempty finite vector of distinct names. Write D(n)
for a finite list of expressions Dᵢ(n) with no other free names.
Assume these expressions are zeros. The empty list is allowed.
Use

    J(a) = λn.a D(n),

where the arguments are passed one by one. Say a term factors
if it equals J(a) for some coefficient independent of n. Extra
free names are permitted in the coefficient when testing open
terms. For the empty list read J(a) as λn.a.

For a closed normal term M use the following literal syntax

    I = λx.x
    h = λr d f.f (r r (r I M I) f)
    T_M = h h.

Call the test at M successful for D if from **every** reduct of
each Dᵢ(n) there is a further reduct containing no literal T_M.
The test is a mathematical condition, with no decision procedure
claimed. One M must work for the whole list.

**Theorem.** Suppose F is closed, and F(J(a)) factors at free a.
Then either some positive power Fᵏ(p) factors openly at fresh p,
or the following conclusion holds for **every** closed normal M.

* There is a closed beta-injection of all closed classes into the
  fixed classes of F, or some Dᵢ(n) has a reduct **all** of whose
  further reducts contain T_M.

In particular, one successful test suffices to get the power or
an injection. The power would put every point at unbounded finite
backward depth in the image of J. This includes every periodic
point. No restriction is placed on the coefficients of those
points. The two alternatives need not be exclusive.

For a finite fixed set in the absence of the power there must be
**one index** i such that every reduct of Dᵢ(n) can generate
every closed term literally. Indeed, otherwise choose for each
index a reduct and a closed term it cannot generate. Encode a
single application tree containing all the forbidden terms by a
closed normal M with M I reducing to that tree. For example,
prefix each application in the tree recursively by the same
fresh variable and abstract that variable. At T_M contract the
root, then inside the resulting term reduce

    h I M I →* I (I I (I I M I) I).

This can expose M I as a subterm. Hence each selected reduct
permanently excludes T_M. By confluence the test succeeds. An
empty list succeeds already. This argument also allows a finite
list of forbidden terms for each index. It does not exchange
the index and code quantifiers in the stronger literal
persistence assertion.

A recurrent reduct of each Dᵢ suffices as well. Choose h longer
than all those recurrent terms. Another example is D(n)=n Ω,
where Ω=(λx.x x)(λx.x x). Every reduct equals the same term and
contains no T_M. In this example replacing a designated Ω with
I could change the template. The proof below never uses that
replacement inside the template.

## 2. Passing the extra argument

For expressions in n call a site covered when it is inside a
marked copy of a reduct of one of the Dᵢ(n). Surrounding binders
do not capture n. A body factors through D exactly when it can
reduce to an expression with **all** free n occurrences covered
by disjoint marks. To see the forward direction, join the body
to the indicated expression in D, following copies of these
zeros. An inside step advances a copy. Exterior steps keep,
copy or erase entire marks since no mark supplies a binder.
Conversely replace the marked subterms by the corresponding
fresh names and abstract. The same proof allows extra names in
the body and coefficient.

Use a parameter t and put

    Pₜ(n) = λk.t(k n)
    Eₜ(X) = λn.X D(n) (Pₜ(n)).

There is an expression Hₜ with

    F(Eₜ(X)) = Eₜ(Hₜ X)                                                 (1)

at free X and t. Here is the full lifting argument, since a
divergent D may compute after a change of input.

In F(J(a)) write each displayed a D(n) as a constructor R(V,W)
with V initially D(n) and W initially the list n. All fields
are subject to substitutions. The first reading of a constructor
is a V and the second is X V (Pₜ(W)), with fields read recursively
in the respective reading. In following a reduction of the first
reading one may contract inside V but never needs to reduce any
hidden W field. The head a is fresh, so it cannot make a redex
across a constructor boundary. Steps elsewhere update the syntax
with all fields by substitution, and replay in the second reading.
This works for nested constructors and for occurrences moved
inside binders.

Join the first reading to a presentation of F(J(a)) as J of a
coefficient. The result has the outer binders n and a disjoint
cover of the visible n occurrences. No cover mark can contain
a constructor in the visible syntax since the mark has no free
a. A mark inside a constructor is inside one visible field. Use
only the marks needed to cover occurrences of n.

Abstract now over a list d replacing those marks and a name w.
Translate ordinary syntax recursively, replacing marks by dᵢ.
Translate a constructor to

    X V* (λk.w(λn.k W′)),

where V* is translated recursively and W′ is the unmodified
second reading of the hidden list W. Bind exactly its references
to the outer n using the new λn. This uses fresh names wherever
needed. No other change to W′ is made. Abstracting also over X
gives Hₜ. Putting D(n) for d restores each visible mark up to
beta. Putting Pₜ(n) for w restores Pₜ(W′) by two applications.
This proves (1). In particular we did not assume D of a
substituted argument a zero, only D of the original free names.

## 3. A recursion with a prescribed normal code

Fix an M for which the test succeeds. Use the same T_M from §1
and write

    U(s) = λd f.f (s (h I M I) f).

The only redex in T_M is at its root. Its contraction gives
U(T_M), leaving a single designated T_M. Mark that new
site and increase its generation by one from an initial zero.
Do not mark the other h. At any finite endpoint one can read
marks of generation g as

    U^(N−g)(L)

for a common N at least as large as every generation reached,
and any one terminal L, with fresh free names kept free.
The resulting reading is beta-equal to reading the initial
mark as Uᴺ(L). Indeed at the marked contraction this is exactly
the definition of U. Other contractions transport marks by
ordinary substitution, since an uncontracted T_M cannot be
the abstraction of a crossing redex. The reading applies even
when computations inside an h I M I have started.

For every k ≥ 0,

    Uᵏ(λd f.B) q H = Hᵏ(B)                                               (2)

when B is independent of d,f. This holds for every q by induction,
using h I M I as the next ignored operand. One consequence is
that every reduct of the **isolated** T_M contains a T_M.
Otherwise take a path to such a reduct and read with terminal
λd f.z at fresh z. On applying to I,I the result is z by (2),
but the endpoint with no marks cannot contain z. Confluence
excludes this. This assertion about an isolated term is not
being made about its use as a function at arbitrary arguments.

## 4. A power or distinct solutions

Put

    Zₜ = T_M I Hₜ
    Yₜ = Eₜ(Zₜ).

We have Zₜ = Hₜ Zₜ since T_M ignores its first argument.
By (1) every Yₜ is fixed. Y at t=λv.I factors, since the argument
Pₜ(n) then loses n. Suppose Y at t=I factors too.

Follow the body Z_I D(n) (P_I(n)) to a covered reduct. Mark
only the recursion in Z_I as in §3. Advance each of the disjoint
D marks to a reduct avoiding T_M by the test. Transport the
recursion marks throughout. Only D marks with a free n are
needed. No such mark can be inside a closed T_M, and no recursion
mark can be inside one of the chosen reducts. Reading the
remaining recursion marks by §3 thus leaves the cover intact.
Use B=λd w.w p in (2), where d is a list of the length of D
and p is fresh. For all sufficiently large N the resulting
factoring function is

    E_I(H_Iᴺ B) = Fᴺ(E_I(B)) = Fᴺ(λn.p n).                              (3)

The last step uses P_I(n) p = p n, not eta.

To remove the initial abstraction over n, use
[Erasing arguments §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#4-forcing-a-display)
for just the finite list of leading binders of the fixed Y_I.
Either there is already a closed injection into fixed points,
or Fʲ(q) reaches that many binders at fresh q for some positive
j. Substitute this term for p in (3). Its eta expansion equals
it by beta because of the actual binders. This proves the claimed
power. If F already supplies the binders one can just use j=1.

Consequently, in the remaining case Y_I does not factor. The
two closed specializations give different values of a closed
program on t. The [range theorem](../../formal/FrontierResearch/Flexible.lean#L145)
already proves infinitude of the full fixed set.

## 5. Injection with arbitrary labels

We give details for the stronger assertion. Write the body
of Yₜ as N(t,n). Its n occurrences are all inside initial Dᵢ(n)
or in the operand of t. There is no n in Zₜ. Let

    B₀ = Ω T_M.

Then N(B₀,n) cannot factor through D. Otherwise track the
substituted B₀ copies to a covered reduct and again advance
the relevant D marks to avoid T_M. A copy of B₀ is closed,
is a zero and always contains T_M by §3. It cannot overlap
one of those marks. Replay with I at the substituted positions,
dropping internal steps. This contradicts nonfactorization at I.
Here replacing just Ω without the extra argument would not
be justified.

Take the [clean waiting program](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection)
V with extra equation

    V = λq v r.I.                                                        (4)

Let it search at its own text for a proof that N(B₀,n) equals
a context in D in the lambda theory with (4). Search finite
proofs, with coefficients independent of n, and return the
right side of (4) on success. A success would make that proof
valid in beta, which was excluded. Thus V is a zero with
cofinal stages having no proper closed zero, and each stage
has an immediate operator reaching a binder.

Use the closed map v ↦ Y at t = V T_M v. Suppose the results
at inequivalent closed v,w agree. Join the two bodies with n
free, marking the whole inserted terms. In either history these
are disjoint closed zeros. A v and w mark cannot coincide by
cancellation of the last operand. In the v history, all free n
still lie in the D marks or inside arguments of the v marks.
Indeed none of these guarding applications can contract.

First make the relevant D marks avoid T_M. This excludes every
overlap with a w mark as in the B₀ argument. Next advance the V
parts of the v marks to clean stages, transporting the w marks.
This is disjoint from the indicated D marks. No w mark can be
inside a cleaned V, or equal to that V, since its operator is
a zero. It also cannot coincide with the partial application
V T_M, since at the operator of that application the same
stage test would identify a cleaned V with an application of
a zero. Nesting inside the T_M or the label v is allowed.

Replace the w marks by B₀. By the w history this gives a reduct
of N(B₀,n). Each relevant D mark is unchanged. For any free n
outside them the guarding v mark cannot itself be inside a w
mark. Otherwise the latter would have to contain the whole
guarding application with its free n, impossible for a closed
term. So the guarding V is intact. Use (4) on the outermost
such applications to remove their arguments, irrespective of
changes to the other two operands. Any n still present are
covered by the original D marks. This gives the forbidden
equational proof, proving the injection.

## 6. Starting from a single fixed function

Suppose now that the full fixed count is finite above one. Let

    X = λn.C D(n)

be just one fixed point, where C is a **closed zero**, and for
each zero Dᵢ(n) at least one of the following holds.

* Some reduct cannot generate a particular closed term, which
  can depend on i.
* Some reduct is recurrent, meaning every further reduct of it
  can reduce back to it.

**Then some positive open power factors through D.** There is
no hypothesis about F on other inputs. In particular every other
fixed point factors through the same list. Both bullets permit
arbitrary divergence. One may replace the second bullet by a
cofinal bound on size, meaning that every reduct can reach a
term of size at most a fixed bound.

Here is why it is legitimate to abstract C out of a comparison.
Use [C005](../../research/claims/C005.md) with the compilation
trick of [C006](../../research/claims/C006.md). We spell out the
choice of one literal redex R. Package all forbidden terms from
the first bullet into one closed application tree Z, using I
for the empty tree. Compile (λv.F) Z with v fresh. By C006 each
indexed redex of the resulting construction can expose Z
literally. Choose the index high enough that the redex R is
larger than every recurrent representative or size bound in the
second bullet, and is unavailable in the sense of C005. This
last choice is possible since the positive fixed count above
one is preserved and finite. For each Dᵢ, **any** reduct can
reach a term without R, by confluence for the first bullet
and the bound for the second.

By C005, λy.y X has a reduct in which R is unavoidable under
all further reductions. Its outer wrapper cannot supply the
redex. The lambdas of X cannot supply it either. In the body
the entire outer application spine persists, since the closed
C cannot become a binder. Even at an application on this spine
the left child cannot be a literal abstraction. Thus C has
a reduct C* in which R is unavoidable. Otherwise one could
advance C and all the Dᵢ to remove R at once. This use of
persistence matters even for a recurrent argument that can
generate every closed term.

Join F(J(C*)) to X, tracking copies of C* on the first side.
The zero C* cannot supply a binder. On the X side further advance
the arguments of its outer spine to avoid R. Now none of the
C* copies can be inside such an argument, even as the whole
argument. Each argument still using n is also not inside a
closed C* copy. Replace the first history's surviving C* copies
by a, skipping all steps internal to those marks. This gives
an outer λn with all n occurrences in unchanged argument marks.
It proves the open premise of §1. The test at a single M succeeds
by the choices of §1, putting all forbidden terms in one code
and padding it to exceed all size bounds. Hence we have the
claimed open power.

**Two presentations.** Take also a fixed

    X′ = λn.C′ D′(n)

under the same conditions. The two lists generate exactly the
same expressions in n by application of closed programs. In
particular they identify the same substitutions, even open
ones. To prove this use one R chosen for the union of the lists.
As just proved, C′ has a reduct C′* with unavoidable R. Join
the presentation with C′* to the factorization through D,
tracking the D copies. Advance the latter to avoid R. A D mark
covering any n cannot contain the C′* copy. Hence it cannot
straddle two arguments on this spine, and within each argument
all n occurrences are covered internally by D marks. Abstract
these to get a coefficient for this D′ entry. Reverse roles
for the converse. Different list lengths and empty lists
are allowed.

For example, consider any F having both

    λn.C (n Ω)             and             λn.C′ (n (Ω I))

as fixed points with C,C′ closed zeros. All finite head
observations agree. Nevertheless F has countably infinitely
many fixed classes. Indeed neither argument can factor through
the other. In the first argument the sole n always has immediate
operand Ω, in the second Ω I, and all their reductions preserve
these operands literally. Both arguments are recurrent. The
fixed functions are distinct by the same comparison at their
last argument, even if the two closed operators are identical.
This is a test of a pair of arbitrary fixed points, with no
assumption that they came from the fixed-point theorem.

## 7. Checks and limits

From formal/ at draft f71f1f6 with Lean 4.33.1 use
`lake env lean --stdin` on external OpaqueCut.lean, SHA-256
cea55d6a9d6e0e18556f89d4f7242f75646cca7416e01e79153b2b230b67bd86.
OpaqueCut.price checks (2), endpoint tracks the cut through arbitrary
parallel reduction to a specified endpoint and cutCover transports
a cover avoiding the chosen marker through the cut. In the last
lemma the permitted whole arguments are an arbitrary predicate
on syntax. Freshness excludes the covered name in all readings
of a marked site. These three axiom reports contain only propext
and Quot.sound. The lifting, protected equation, count and use of
the earlier results are ordinary arguments.

For arbitrary divergent D, the proof leaves the case of unavoidable
markers. Even a single fixed zero with no leading binder need
not supply a nontrivial D test. A power can also factor without
being constant. In particular this is not a reduction of the
unrestricted count to the power test. Can one separate a pair by
some such argument when a computation is allowed to pass the
bound name on through a universal generator?
