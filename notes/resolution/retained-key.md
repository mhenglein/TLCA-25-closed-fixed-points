# A single recursive slot and a retained copy

24 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8036662859).
[Path](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8037089463).
Base e489899bbea75da8e000c7cd1246c7eaa622f409. Work in finite untyped λβ,
including all closed solutions. Write ⇒ᵖ for p parallel rounds with
idling, →* for any forward reduction, and j for the least total
number of rounds to a common reduct, or infinity if none.

In the [one-level-per-trial construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/level-proof.md)
the argument has to find a key among moving list positions *before*
following an arbitrary number of recursive level calls. Neither step
is needed here. There is one ordinary application for the key and one
list for all the trials. The extra last argument pays for a comparison
even if its spelling has changed. The new obstacle can be stated using
one fixed comparison and its successive residuals.

The goal is separation from the default, then the
[exceptional row argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction)
for all finite sizes. This note proves coverage away from the key and
two necessary conditions for a merger. **It does not prove separation.**

The linked list generators, ordered projection, sparse dispatch and
tester are [archived premises](integration/historical.md) at dce106a.
They lie outside main at 8918e3c. The new comparison uses those
results as stated. It does not reverify their full proofs.

## 1. The terms

Use I = λx.x, δ = λx.x x, o = δ δ and ⟨x,y⟩ = λh.h x y. A zero is a
term having no abstraction reduct. A reduct of o is literally o. With
a zero as operator, reductions preserve an application and act on its
operands separately, with the original parallel budgets.

Take a closed K which can test every c.e. saturated predicate by
equality, as in [Nested lists §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/nested-lists.md#2-changing-parameters-simultaneously).
Use a separate [list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-without-return.md#2-normal-generators)
L with the normal generators and [sparse dispatch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md#forcing-both-charged-prefixes).
L(v) always denotes the inlined binder with v in its old wrapper. Put

    V(c,x) = L(⟨c,x⟩)
    F_c(x) = o c V(c,x) P
    b(c) = R_c R_c,         R_c = λx.F_c(x x).

All notation is literal insertion with fresh binders. In particular
b(c) reduces to F_c(b(c)) in one step. The binary operator is obtained
by abstracting c and x in the expression for F. Here is the full
definition of P. It does not use a fixed point combinator to obtain P
or need an interpreter for its own spelling inside its first output.

For any term N let Nʲ be the normal expression obtained by replacing
every application U V by j Uʲ Vʲ, with j fresh. At j = I, a single
parallel round restores N by induction, including under binders. In
the expression V(K,□), treat the hole as an atom for this translation.
Write Vʲ(K,s s) for the result with s s inserted, left unguarded. Use

    M = λi l d.d
    D = λj r s t u. j δ δ Kʲ Vʲ(K,s s)
    B = λx.x M x D I (x x)
    P = B B.

D and B are normal. In particular the unguarded s s is normal before
s is supplied. Parenthesize j δ δ to the left. Set H = B M B D I.
The weak head path is

    P → H P
    H → M M M D I (M M) B D I
      ↠ₕ D I (M M) B D I
      ↠ₕ I δ δ Kᴵ Vᴵ(K,B B) = Z(B).

Here Z(s) = I δ δ Kᴵ Vᴵ(K,s s) by insertion for s. In one parallel
round Z(s) ⇒ o K V(K,s s), leaving s s untouched. Thus P →* F_K(P).
Both H and P are zeros. Every reduct of P is P itself or a finite
nonempty chain of the form H₁ (H₂ (... (Hₙ P))) with Hᵢ reducts of H.
Indeed P has only its root redex and no Hᵢ can consume its operand.
We call either case a tail.

### Trials and coverage

Enumerate scripts i ≥ 1 including literal closed cᵢ,uᵢ and paths

    uᵢ ⇒(pᵢ) Nᵢ ⇐(qᵢ) F_{cᵢ}(uᵢ).

Here pᵢ and qᵢ are the two budgets. Reject malformed scripts.
For definiteness choose total computable thresholds on valid scripts satisfying

    sᵢ ≥ i + 2pᵢ + qᵢ + 1,           Wᵢ > pᵢ + qᵢ.

The stronger choice of Wᵢ puts the whole written price below the
threshold in (3). Positivity alone suffices to exclude a minimizing
default in §2. Approve if
j(cᵢ,K) > sᵢ. This is a finite test, since from fixed terms every
bounded number of parallel rounds has finite, effectively enumerable
outcomes. For each approval put exactly this instruction into L at
one sparse address with saving at least Wᵢ on either print.

    ⟨cᵢ,uᵢ⟩    linked with    ⟨cᵢ,b(cᵢ)⟩

All remaining addresses link I with I. No pair can match I by
comparison at the fresh head h. The construction uses the
[literal dispatch procedure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md#literal-dispatch-and-sparse-addresses).
A template on its own index constructs the text of L, hence D, B, P,
F and b, without executing the dispatch contained in that text. It
can then check the script and finite test. The bound from each first
binder to its literal packet depends only on the packet texts. Pick
the first padding large enough for both savings, using disjoint
computable sets of possible addresses for different scripts. Testing
a given padding only needs the finitely many smaller candidates for
that script. These uses of syntax do not inspect a live argument.

Every approved uᵢ equals b(cᵢ) in β. Indeed the link gives equality
of the V fields, hence of the F outputs, and both inputs are fixed.
Consequently all the printed pairs of ends are already β-equal. The
[ordered tree criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/ordered-links.md#1-where-the-old-input-can-go)
then makes L injective on β-classes. No injectivity assumption was
needed to obtain the equalities. At every c not β-equal to K, every
closed fixed input has a valid approved script at that spelling, by
confluence. This proves uniqueness in every such row, including
divergent inputs.

If P differs from b(K), the two equations at K and this uniqueness
give all positive finite counts by [Nested lists §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/nested-lists.md#1-from-the-proposed-count-to-the-first-obstruction)
and [C027](../../research/claims/C027.md). Specifically take q with
q(u,z) =β K exactly when (u =β P and z =β P), or z =β b(K), or
z =β b(q(u,z)). It exists by the tester and ordinary recursion.
A solution of z =β F_{q(u,z)}(z) must have q(u,z) =β K by uniqueness
elsewhere and the last test. At u = P the solutions are exactly
P and b(K), at u = b(K) only b(K). This is conditional on separation.

## 2. A forced comparison

Define

    D*(c,x) = min { Wᵢ + j(x,v) | i approved, cᵢ =β c,
                                  v = uᵢ or v = b(cᵢ) },

with minimum of the empty set infinite. For arbitrary closed d,y,

    j(V(c,x),V(d,y)) ≥ min(D*(c,x), j(x,y)).                           (1)

Use the [actual ordered projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions)
on the old token ⟨c,x⟩. At old against old project the pair. Otherwise
it meets a raw print, necessarily from an approved address since a
filler is impossible. By the [forced prefix estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md#forcing-both-charged-prefixes)
this gives a comparison with the intended pair at a saving at least
Wᵢ. Projection gives cᵢ =β c and the remaining budget covers j(x,v).
Only this one comparison is charged. Thus (1) holds even though many
links can have the same endpoints.

The particular spelling of P gives

    j(P,F_d(y)) ≥ 2 + min(D*(K,P), j(P,y)).                             (2)

To see the saving, look at any join with p rounds from P and q from
F_d(y). Its endpoint has the exact shape o d′ V′ P′. Since B is normal,
the P arm must spend at least one round to get H P. The operator
comparison H against o d V(d,y) is now separate. H must contract B M
and then the first M M on its new left spine. Before the first
contraction there is no other redex in H. Before the second the only
other possible work is in the discarded operand M M. Neither contraction
can be omitted. The immediate operator of each earlier stop, with the
final I removed, reaches a binder, whereas o d′ is a zero. The new
occurrence on the spine is created by the first contraction and cannot
be contracted in the same round.

After these three charged rounds or more, the deterministic weak head
path still reaches Z(B), regardless of the discarded operand. Factor
the remaining rounds to the very same endpoint o d′ V′ into head
steps and restricted rounds by [Budget.factor](../../formal/FrontierResearch/Directed/Budget.lean).
No stop before Z(B) can be used. Up to the consumption of the final I
the immediate operator still has a binder reduct. During the decoder
supplies the same holds up to the consumption of u. At Z(B) itself
the head I has four operands, while δ in o d′ V′ has three. All
later head steps act only in I δ δ. Thus the raw Vᴵ field reaches V′ with at most
p−3 rounds. Its one-round path to V(K,P) adds at most one round on
the opposite side by the parallel rectangle. We obtain a join for
V(K,P), V(d,y) of total price at most p+q−2. Apply (1).

Suppose now P =β b(K). Then D*(K,P) is finite. Otherwise (2) for
d = K, y = b(K) contradicts the one-step return of b(K) by the triangle
inequality for j. At any attaining trial i, write D* = Wᵢ + j(P,v).
The same argument at d = cᵢ, y = v excludes v = b(cᵢ), since
D* > j(P,v). Hence the minimizing end is uᵢ. Also

    D*(cᵢ,uᵢ) ≥ Wᵢ.                                                     (3)

For each candidate ℓ,w in this minimum, use
D* ≤ Wℓ + j(P,w) ≤ Wℓ + j(P,uᵢ) + j(uᵢ,w). In particular no
comparison of V(cᵢ,uᵢ) to any V(d,y) of total price below Wᵢ can
match its old slot to a print. This is a restriction on such a
comparison. An arbitrary reduct of uᵢ need not itself be in V form.

## 3. What an unbounded reduction to P buys

For any X, assume

    X →* P,        X ⇒ᵖ o c′ R T,       c ⇒ᑫ c′,       P →* T.            (4)

There is **no** condition on R and neither unpriced path has a length
limit. Then

    c ⇒(q+p+1) U ⇐ᵖ K       for some U.                                  (5)

Here is why the retained control still works when the output depends
on the recursive argument. Use [Retention](carried-decoder.md#a-bound-independent-of-the-number-of-copies)
with the normal B of §1, B B = P, and the zero H. The proof of
[the emission bound](carried-decoder.md#forcing-a-computation-from-the-second-copy)
only uses a fixed decoded target once, at the final selection. For
every open C(x) →* x M x D I, weak head factorization exposes
x m s t u with m →* M. Instantiating at B and using the selector at m
now gives

    C(B) ↠ₕ D I (m′ m′) s′ t′ u′ ↠ₕ Z(s′),

where primes mean instantiation at B. In particular s′ need not
literally be B. The last operand T in (4) is a tail, so retention
provides the copy of B within the paid rounds. In the emission
argument take this actual Z(s′) at the selection and apply the same
two rectangles, using Z(s′) ⇒ o K V(K,s′ s′). This gives a weak
head prefix from o c′ R followed by at most p+1 rounds to a common
reduct with o K V(K,s′ s′) at cost at most p on that side. The
prefix cannot change c′. Projecting twice through the permanent
applications and prepending the q rounds proves (5).

For any approved script at c,u with budgets p,q, **u cannot reduce
to P**. Its written join provides exactly the other parts of (4).
Equation (5) contradicts the test, even if the remaining copy of P
was reduced arbitrarily far. More generally, if Y →* P then

    2 j(Y,u) > sᵢ − (2p + q + 1).                                     (6)

Indeed for Y ⇒ʳ Z ⇐ᵗ u use a rectangle with u ⇒ᵖ Nᵢ. Now Y reaches
a display in p+r rounds. Its key is a reduct of c in q+t rounds and
the last operand is still a tail reached from P. Apply (5), obtaining
sᵢ < 2p+q+1+2r+t. This proves (6) at the best join. Even when t is
large, only the cost of the steps in the key needs to be counted
in place of t, by (4).

The [external Lean input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8037003779)
has SHA-256
`3078cbc4e69cb21b21119e45fb0e2b6331dd942b6dd9ccbc8467c3533aae48b5`.
On the stated base, from `formal/` build
`lake build FrontierResearch.Directed.Budget FrontierResearch.LiteralReturn.Dispatch`,
then use `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
PASS in Lean 4.33.1. The axiom reports for NeutralPrint.rootTest and
NeutralPrint.keyOnly list propext and Quot.sound. These check (5)
under the carrier rigidity, zero head and decoder hypotheses, including
an arbitrary extra field and the closure of tails for the full join.
The instantiation, (1)–(3), (6)–(8) and the coverage proof are ordinary
arguments. No new formal library declaration is claimed.

## 4. A recurrence on actual terms

Take any approved script at c,u with written budgets p,q. Its single
join supplies a whole grid. There are one-hole contexts Cₙ, terms
u₀ = u, u₁, ... and paths

    aₙ : uₙ ⇒ᵖ Cₙ[uₙ₊₁]           bₙ : uₙ ⇒ᑫ uₙ₊₁
    Cₙ[z] ⇒ᑫ Cₙ₊₁[z]             Cₙ[z] = o kₙ Rₙ[z] Tₙ                   (7)

with c ⇒ᑫ k₀, kₙ ⇒ᑫ kₙ₊₁ and P →* Tₙ. The contexts are reducts
of F_c(z) with z fresh. The grid uses the indicated occurrence of
the old slot. No new proof of fixedness has to be found.

Indeed from F_c(u) to the endpoint, its old wrapper in the list
is used once even in a partial block. The wrapper has a bound
variable as head and the pair below it has a permanent binder with
a variable head in its body. The list binder is never supplied.
Thus the old u is only reduced internally. All other steps can be
performed with a fresh variable there, and any number of further
steps preserves this description. For partial blocks this is the
[exterior argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/stopped-products.md#finishing-the-exterior-of-a-reduct)
with just the old wrapper marked. Directly, the y argument is used
once in the front body, in the same wrapper position of the new
child. The terminal does not receive it, and the intervening supplies
neither apply nor copy it. Any surrounding substitution entering the
closed inserted term is vacuous. Restriction therefore preserves the
round count, padding with idle rounds. This gives a₀ and b₀ by
splitting the written join at its old u. For the next square project
aₙ over bₙ. Split the q-round residual out of Cₙ[uₙ₊₁] at that
same slot. This gives the next context and bₙ₊₁, while the p-round
residual is aₙ₊₁. Induction proves (7).

If Y →* P and Y ⇒ʳ Z ⇐ᵗ uₙ then, as in (6),

    j(kₙ,K) ≤ 2(p+r)+t+1.                                               (8)

In particular a late approach to such an ancestor at bounded price
forces a late short join for the monotone sequence of actual
parameters. Combining (8) with k₀ ⇒(nq) kₙ loses nq rounds. There is
no reason from (7) alone to drop them. In fact (8) and c ⇒ᑫ k₀
give j(c,K) ≤ q + nq + 2p + 2r + t + 1. Thus on script i we must
have nq + 2r + t > i by §1. Larger computable windows can be
included in the test.

The unproved step is to force an approach covered by (4) or (8)
**within a computable window**, or to bound the price of getting
from c to the relevant kₙ independently of n. A comparison with P
can unfold P instead of reducing to P. The last operand remaining a
tail does not identify which old position was chosen in two different
proofs. In particular (3) and (7) do not license a global choice of
slot for arbitrary reducts. Stop the local terminal argument here.
Resumption needs a global bound or a way of avoiding it. Is a first
short comparison with K on this residual sequence controlled by
the original finite square?

**Follow-up.** [Return machines §6](return-machines.md#6-projecting-one-comparison)
answers the last question in the negative for general approved
squares. The implication from an approach to a particular ancestor
in (8) and the restriction on minimizing trials in (3) still stand.
The construction there does not establish that either applies to
its simulated runs.
