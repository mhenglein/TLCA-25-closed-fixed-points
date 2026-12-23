# Invariant projections with closed sections

23 December 2026. #149. Starting draft d82b13a. All equations use
pure beta. A component of F is an equivalence class for meeting
after possibly different nonnegative numbers of applications of F.

## Target and early test

Take an arbitrary closed F fixing at least two closed classes. Can a
nonconstant closed idempotent E both distinguish them and satisfy
E(F z) = E z at a **free** z? The [earlier invariant](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/open-invariants.md)
separates components, without providing a retraction. The
[shared projection](common-retraction.md) returns after F on its
own image, without saying it is invariant on all inputs. Try to
combine the two.

The suggested route to infinitude would put a fixed point in each
of many fibres of E by taking a section and following F, or use
the same construction on all the maps fixing a given pair. First
test the **single** retraction statement even for an operator with
only one periodic point. A failure there would require more than
the retraction. Check strict descent at the actual orbit codes
including their pending binders, and the difference between
control of an arbitrary input and control on the image. Test
the peeling and fibre calculation with temporary Lean.

## 1. A common image

Let A be any **finite** set of at least two distinct closed classes.
Let M consist of **all** closed operators fixing A pointwise.
There are a closed P and a closed family E f x (with E_F x
abbreviating E F x) with the following properties. Use F,G,H in M,
a,b in A.

    P (P z) = P z                E_F (F z) = E_F z
    E_F (H (P z)) = P z         E_F (H (E_G z)) = E_G z.             (1)

These are open equations at z. In particular every E_F is an
idempotent with exactly the same image as P. That image is infinite.
Every H applied to it stays outside A. Nevertheless

    E_F a = E_G b   iff   a = b and F r = G r at a fresh r.           (2)

The common image can carry the **outputs** of many different tests.
E_F need not distinguish arbitrary F-components.

### Orbit codes at an actual join

Use the first code of [Open invariants §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/open-invariants.md#1-two-exact-invariants),
written here

    d_f = λd x.d d (f x),         J_f x = d_f d_f x.

Thus J_f(f x) = J_f x by two steps backwards. Every reduct of J_f x
is an application m v. Its operator m is **live**, meaning it has
an abstraction reduct. The argument v is a reduct of fⁱ x for some
i ≥ 0. Indeed factor to the actual endpoint. The weak head stops
have operator d_f d_f or λx.d_f d_f (f x) with argument fⁱ x.
The remaining reductions respect the split and liveness persists by
confluence. We will use the resulting strict subjoin of two iterates.
We also use the cited change-of-operator test. Equality of J_f x and
J_g y implies open agreement of f and g on an applied fresh variable.
The converse holds if the states agree, by conversion in the halves.

### A template for the programs

Let Z = Ω = (λx.x x)(λx.x x). Choose a closed zero T, a term with
no abstraction reduct. Use the [word construction](common-retraction.md#3-words-and-a-boundary)
with Q₀ = C, the other instructions of the form

    Qᵢ = λv.Z (ℓᵢ[v]),       ℓᵢ[v] = Kᵢ[T v]                         (3)

for unary contexts Kᵢ, including the empty context. With composition
notation D = C C we have D Qᵢ D = D at a free last argument. Thus

    P = λz.T (D (Z z)),      P (Kᵢ[P z]) = P z.                       (4)

In particular P is idempotent. In (3) use the literal templates
below, selecting the case by weak head steps **before** consuming v.
There are just finitely many kinds, repeated in a cycle after index
zero. Use the [finite implementation](composition-links.md#3-finite-implementation),
testing zero first and rotating projections on the index, with the
quotient supplying the enumerated parameters. The program computing
a parameter occurs only in that parameter's place. In particular
there is no pending decoder around the whole body of (3).

Recall the strict reading needed for P. A word is Z s with a finite
prefix of letters Cᵢ,Lᵢ,Rᵢ,Qᵢ applied in succession. A head stop is
an application of a live operator to another such word, Z s itself,
or Z (ℓᵢ[w]) with w such a word. This follows by the literal
word expansions and (3). All words are zeros. Suppose that

* a common reduct of ℓᵢ[w] and ℓⱼ[w′] gives a **strictly smaller**
  common reduct of w,w′, and
* the chosen inputs s cannot equal any ℓᵢ[w] on any word.

Then P is injective on the chosen inputs. Cancel the outer zero T
in (4). Induct on the size of the actual common reduct of two
words, as in the cited construction. Live and Z operators cannot
meet. In the live case use induction on the operand. At two Z
operators use the second condition to exclude just one insertion,
the first condition for two insertions, and otherwise compare the
two inputs directly. Mere cancellation up to conversion in the
first condition would be insufficient.

### Realizing (1) and (2)

Use the permanent wait T of [Shared projection §2](common-retraction.md#2-a-strict-reading-at-a-wait)
for A. In the strict reading there we can use **contexts** B[r],C[r]
fixing A, in place of applications of closed operators. Indeed
the displayed T in B[T u] is still protected as operator of the
application T u. In the case of disjoint surviving marks the
forbidden equations are up to conversion, so one can abstract the
contexts as λr.B[r], λr.C[r] there. This does not add any steps
to the given endpoint. Thus common reducts of B[T u] and C[T v]
contain a strict subjoin of u,v, and neither expression can belong
to A.

Use these literal insertions, enumerating F,H in M by finite
proofs, with identity as default.

    T v,                  J_F (H (T v)).

Here J_F is written out as d_F d_F, with the same spelling of F
in both halves. A mixed comparison fails by zero versus live at
the immediate operator. Two first insertions cancel. Two second
insertions give a smaller join of Fⁱ(H(T w)) and Gʲ(H′(T w′)).
The two contexts fix A for every i,j including zero. The strict
reading of T now applies.

All inputs J_F a with a in A are safe. A comparison with T w fails
at the operator. A comparison with a second insertion would give
a = Gʲ(H′(T w)), impossible. So are all inputs T (λr.x) for closed
x, since the argument cannot meet a word and the operator cannot
meet a live one. These give the claimed infinite range. The T
reading ensures exclusion of A after H. Taking

    E = λf x.P (J_f x)

gives (1) by (4), since E_G z has form P u. It gives (2) by safety,
the strict orbit reading at fixed points and the change-of-operator
test. This uses no extensionality rule.

## 2. A control with just one periodic class

There exist a closed injection F, a closed idempotent E with
E (F z) = E z openly, and closed programs for the following data.

* F has just one periodic class p, fixed.
* The image of E contains a copy of the entire closed quotient by
  a closed injection. For **every** y in the image, its fibre
  contains all pairs ⟨y,k⟩ = λr.r y k, for arbitrary closed k.
  These pairs form a retract, even of the whole universe, via
  x ↦ ⟨y,x (λs t.t)⟩. They start pairwise disjoint forward
  trajectories with no predecessor under F.
* Also in this same fibre, for every k there is a trajectory
  indexed by **all integers**, with F taking one step forward.
  All its places are distinct. These trajectories are pairwise
  disjoint over y,k and miss all the previous trajectories. There
  is one program for the entries, taking the time by numeral and
  sign, y and k.

Thus the fibres are invariant, and all but one have **no** fixed
class. The retraction onto pairs need not respect the dynamics.

### A list with a strict reading away from p

Use the [normal generators of A123 §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#2-normal-generators).
Write L[x] for its literal inlined list abstraction, with old field
a x under λa. Use fresh b, and put

    F = λx b.L[x],             p = (λr.F (r r)) (λr.F (r r)).

Print the pairs (u,p) for every finite proof of Fⁿ u = u with u
closed and n ≥ 1. On a failed trial print (p,p). These are programs
for **raw** prints with the indicated values up to beta. There is
no test for absence of proofs. For precision, from two indices
for endpoint functions, build the literal list with interpreters
for those indices and the guard on its index variable from A123.
This gives syntax for F and p effectively. The endpoint routines
use those same indices as data to construct the syntax and check
the finite trial numbered by the input. Simultaneous recursion on
the two indices supplies the required programs. One can equivalently
use one index returning the requested side of a pair. This needs
only a fixed point of the computed functions on numbers. The list
syntax is constructed by the same builder inside and outside.

The link equations of the list give F u = F p = p for every
periodic u. Thus u = p, and **every** raw print is in p's class.
Now apply [projection at arbitrary joins](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions).
In a common reduct of F u and F v at least one of the following
holds.

1. Both inputs equal p.
2. There is a strict subjoin of u and v.

Indeed a common application endpoint leaves both final operands
available, since the first head step produces a binder. At a binder
strip the unused b. Either the old tokens match inside the endpoint,
or both old tokens match prints. Use the actual-endpoint version of
projection for the former conclusion. This proves injectivity as
well. No zero or pair lies in the image of F since its values reach
two binders.

### Arbitrarily long pasts, with strict descent

Use Z = Ω. For a sequence Uᵢ of unary programs, the bad test is
a proof of

    Fʳ(U₀ u) = Fˢ(U₀ v),        u,v closed, r,s ≥ 0, r ≠ s.           (5)

At slot i test the first i proof codes, returning λx.Z if any
succeeds and otherwise λx.F (Uᵢ₊₁ x). The latter body must be
**literal** when its binder acts by weak head reduction. Here is
one way to arrange that. Write n₀ for a Scott zero, nᵢ₊₁ for
s nᵢ with s Scott successor. Use

    B = λd n.(test n) (λx.Z) (λx.F (d d (s n) x)),
    Uᵢ = B B nᵢ.

Use a machine computing one of the two literal binary projections
on the head path. For example take a two-stack machine as in the
[stack simulation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/proof-bounds.md#2-a-machine-that-keeps-the-invariant),
with unary input stack. Here no protection of inner reductions is
needed. Use ordinary case selectors for states, empty and two
push constructors. Thus a dispatcher d d q l r, with a state q,
can go by head steps to q C₁ … Cₘ d l r and then to Cⱼ d l r.
A push handler calls d d with new state and a constructor on the
chosen stack. A pop handler cases on that stack, calling d d with
the specified state and the tail or empty. Read the unary input
by the same Scott empty/successor case (or use the empty and first
push constructors for n₀ and s directly). A halt handler simply
ignores d,l,r and returns the desired **literal** projection. The
two alternatives applied to the result are untouched throughout.
As for the printers, use recursion on the machine index with a
fixed interpreter to test the actual U₀ spelling in (5).

If any test succeeds, let i be the first slot to do so. Then
U₀ x = Fⁱ Z for **every** x. This refutes the successful proof,
since Z is outside the image and F is injective. Hence no test
succeeds. It follows that

    Uᵢ x = F (Uᵢ₊₁ x),
    Fʳ(Uᵢ u) = Fˢ(Uⱼ v)  implies  r+j = s+i.                         (6)

For the second assertion advance both sides by i+j and use the
absence of (5). In particular none of the Uᵢ values is p.

Take x,x′ literal pairs. At any common reduct of Uᵢ x, Uᵢ x′
there is a strict subjoin of x,x′. Induct on the endpoint size.
At an application endpoint the only possible final operands after
weak head factorization descend either from the original argument
or from Uᵢ₊₁ applied to it. Indeed the successful ordinary path runs
to the literal binder of B's second alternative, then to
F (Uᵢ₊₁ x), then immediately to an abstraction. The two operand
types cannot meet by the number of binders. If both are the second
type use induction at the smaller operand. At a binder endpoint
we have a join of F (Uᵢ₊₁ x) and F (Uᵢ₊₁ x′) there. The strict
reading of F applies by (6), and induction finishes. This argument
does not assert strict descent through an arbitrary expansion of
an operator equal to Uᵢ.

### Putting the trajectories in the fibres

Use (3) and (4) anew with T = Z. Use the following insertions,
enumerating k over all closed terms by interpreting numerals
**only** at k.

    T v,                  J_F (T v),
    J_F (⟨T v,k⟩),        J_F (U₀ ⟨T v,k⟩).

In the last template U₀ is literal. The first insertion is separate
from the others by the immediate operator. Among orbit codes the
three types of starting states are in disjoint components across
types. Indeed zeros and pairs have no predecessor, are disjoint
from each other and cannot meet a state with arbitrarily long
pasts in an injection. Within any one type, a meeting requires
equal exponents, by no predecessor in the first two cases and (5)
in the last. The iterates are all different from p. Thus in the
strict subjoin of the iterates from §1, cancel the common number
of F steps by the strict reading. Use the preceding U₀ argument
if needed, then read pairs where present and cancel the zero T.
All these operations take place inside the endpoint. They give
the smaller join of the words, as required. Again T (λr.x) is a
safe input for arbitrary closed x.

Set E x = P (J_F x). The first two insertions give P² = P and
E (P z) = P z. Thus E is an idempotent onto the image of P. The last
two insertions give, for y in that image,

    E ⟨y,k⟩ = y,         E (U₀ ⟨y,k⟩) = y.

Invariance under F puts the entire indicated trajectories in the
fibre. Take time −i to be Uᵢ ⟨y,k⟩ and positive time r to be
Fʳ(U₀ ⟨y,k⟩). Formula (6), injectivity and the strict pair reading
give all asserted distinctions, also for labels that diverge.

## 3. Checks and scope

These are ordinary arguments. From formal/ on d82b13a with Lean
4.33.1, lake env lean --stdin on two temporary inputs passed.

* OrbitRetract.lean, SHA-256
  da4990a381c9682eb8df6189a5825b2d78e91898374fe1470b9a45969dcd89aa,
  checks the two exact head steps, liveness and strictly smaller
  join of the literal orbit iterates (visits, propext and Quot.sound).
  It checks the common-image calculation abstractly given the
  reset equations (fibres, no axioms).
* LiftHistory.lean, SHA-256
  0bca7296868e0928a2e3622eaf17d63ae50a0fbed1be3c05e84887cb7039e89b,
  checks the integer time comparison and impossibility of a stop
  given its semantic consequence (disjoint, noStop, propext).

They do not certify the wait, list reading, program installation or
the full examples. The singleton example lacks the given two
anchors in §1. It rules out producing fixed points just from a
retraction with large invariant fibres, even with these additional
histories. It leaves open how to exploit the simultaneous equations
for **all** maps fixing A, or how to get a fixed point in a new
fibre when two others already contain one. TLCA 25 remains open.
