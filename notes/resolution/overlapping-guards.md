# Removing a power with no ordered reading

24 December 2026. [Question on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8032147618).
Draft base f433dff. Finite untyped lambda terms, beta only,
including arbitrary divergent inputs.

## Question and route

[The word proof](lifting-word-equations.md) uses a very special
spelling, with a unique ordered reading of certain generic
labels. Can one protect the input of **some power** of F and
pass to protected equations for **F itself**, with arbitrary
copying, forgetting and permutation outside the protected
terms? The main tests are an old term enclosing several new
ones, and two occurrences arising from the same source but
having incompatible subsequent histories. Using arbitrary
common reducts can exchange occurrences even at the same
endpoint. We need a coherent family of comparisons.

The route is to take all overlapping copies of **one proof**
on a string of 2n−1 copies of F. Use the outermost of their
marked sites. Moving the string one place drops a comparison
at one end and adds a comparison at the other. The first is
wholly inside the sites of the second, even after the intervening
comparisons. The transfer between these cuts should compose.
After 2n−1 moves the strings are disjoint, giving the other
composite without any cancellation.

## 1. Statement

Call a term **divergent at the head** here if it has no weak
head normal form, meaning no reduct starting with a lambda
or headed by a variable with any number of arguments. Use this
test also for terms with free variables. It is beta invariant
and stable under arbitrary substitutions. For instance run
weak head reduction at free names. If it never reaches a bare
lambda or a variable head, no substitution changes this infinite
sequence of head contractions. Use the ordinary weak head
factorization theorem for completeness of that reduction.
A term of this kind and every reduct is a zero, i.e. has no
abstraction reduct. Some zeros, such as a free variable, are
not of this kind.

Let F be closed and suppose that for some n ≥ 1 and free x

    Fⁿ(x) = E(A₁(x),…,Aₖ(x))                                         (1)

openly, where E is a closed context and each Aᵢ is divergent
at the head. All dependence on x goes through these indicated
occurrences. An Aᵢ has at most x free, with **no** references
to binders of E. There are no other conditions on E, including
how it uses the entries. In particular E can itself diverge or
enumerate closed terms. Closed constants satisfy (1) with k = 0.

**Claim.** On finite tuples there are closed term operations
B from tuples, D to tuples and T on tuples such that, for
L = 2n−1,

    F B = B T,        T D = D F,        B D = Fᴸ,        D B = Tᴸ.      (2)

The equations are open in the respective input or list of
independent inputs. Every row of D is divergent at the head.
In particular all closed solutions at any given least period
correspond, by [the inverse maps in §4](lifting-word-equations.md#4-recovering-the-other-composite).

For the fixed count alone we can pass further to a finite
system of equations whose right sides are **all divergent at
the head even at independent free inputs**. For the special
case where each Aᵢ is of the form W(aᵢ(x)), with either

    W(u) = Ω u        or        W(u) = Ω (λk.k 1 u)

fixed throughout, the final equations can all be taken to be

    uᵢ = Hᵢ(W(u₁),…,W(uᵣ))                                          (3)

with no condition on the closed Hᵢ. Here 1 is the Church
numeral, Ω = (λx.x x)(λx.x x). Thus (3) includes the case of
the word proof without using its ordered reading, once the
open power there has been obtained.

This is a reduction. We do not know that every candidate for
a finite nonunique count satisfies (1), or that the resulting
systems have only singleton and infinite counts.

## 2. Comparing cuts along specified paths

Use the [finite residual rectangles and cubes of §2 here](universal-loops.md#2-interchanging-histories).
Recall the conventions. A path is a finite sequence of
developments of selected redexes. Write q/p for what remains
of q after p by residual projection, removing empty rounds.
The join p ∨ q is p followed by q/p or q followed by p/q.
Paths p ≤ q have p/q empty. We identify paths mutually ≤.
Finite joins are associative and commutative this way. For
example r/(p ∨ q) = (r/p)/(q/p) = (r/q)/(p/q) by the cube.
From p to any extending history h use the transition h/p.
For p ≤ q ≤ h this agrees, up to path equivalence, with
going by q. Indeed p ; (q/p) is equivalent to q, and
projection over a concatenation is successive projection.
All this concerns paths from a **common syntactic source**.
Identical endpoint terms alone do not equate paths.

A **cut** P of an expression in x consists of a path p from
it and, at the endpoint, disjoint numbered occurrences
of terms divergent at the head, each with at most x free,
covering every x. They need not all contain x. Decompose
the endpoint as Bₚ(Dₚ(x)) by putting one different hole at
each occurrence, and letting Dₚ list the **whole** terms.
This is occurrence numbering even for equal terms. A cut
can have no occurrences.

Transport marked occurrences along extensions of the path.
An internal step changes one marked term into a reduct. An
exterior contraction copies, erases or carries it whole.
No marked term can supply the lambda for such a contraction.
It contains no locally bound name of its surroundings. Thus
one may put an independent variable in place of each marked
term, replay exterior steps and omit internal steps. This
gives exactly the new endpoint with all descendants replaced
by the respective variables. In particular every remaining
x stays covered.

Here and below internal includes contractions **at the root**
of a marked term. We use four facts about this tracking.

1. Transfers agree around residual rectangles. For a round,
   label the selected old redexes as in the cited proof. In a
   marked term develop its own redexes by the same rule, keeping
   the mark around the result. In an exterior substitution its
   result is transported unchanged, up to weakening. Developing
   two selections in either order with residuals therefore
   transfers the same marks to the same places. Passing to
   paths proves the assertion, including marks first introduced
   at an intermediate path. To compare transfers from there
   use the projections from **that** path. In particular a
   join containing p gives a definite marking from P.
2. Marks nested within other marks stay there under a further
   path. Whole coincident marks remain coincident on each
   descendant. If the outer mark is erased, so are all the
   inner marks in that copy. Thus transporting just the
   outermost marks of a union gives the outermost marks of
   the transported union. Disjoint positions stay disjoint
   apart from copying and erasure.
3. Projecting a path internal to a marked list over any path
   leaves only internal steps at descendants of that list.
   This follows at one square by tracking each selected
   redex within its marked term, and then along the grid.
   Projecting an arbitrary path over an internal path leaves
   its exterior computation unchanged when marks are read as
   variables. In a square no contraction inside a marked term
   can remove or change the address of an exterior redex.
   The terms in exterior substitutions at marked sites can
   change only internally. Apply the same observation to the
   projected internal path for the next square.
4. Substituting for the common free x preserves the grids
   with the same choices of old redexes. A substituted term
   may enable additional redexes, but these are not selected.
   Development of the old labels commutes with substitution.
   Divergence at the head keeps every substituted mark a zero.
   Placing the whole grid in one syntactic operand of a closed
   context, leaving the rest untouched, works in the same way.

## 3. A transfer that composes

For cuts P,Q from the same source, say P precedes Q if
there is an extension h ≥ p,q with

* h/q internal to the Q marks, and
* all P marks at h contained in Q marks, allowing equality.

There is exactly one copy of each Q mark at h. Replace the
P marks there by independent variables v according to their
original numbers. The contents of the Q marks after this
replacement are a tuple M(P,Q)(v). A coincident mark gives
the variable itself. There are no other free names in the
rows. All x were covered, and the old Q terms did not depend
on exterior binders.

This definition is independent of h up to **rowwise beta**.
For two witnesses join them. Both transitions to the join
are internal to Q, by fact 3 applied over q. Both lead to
the same transported P marking, by fact 1 over p. After the
replacements both transitions still give reductions internal
to the respective Q sites, skipping steps inside P. This is
why no cancellation of B in an equation of closed values is
needed. We have, openly,

    Bₚ(v) = B_q(M(P,Q)(v)),         M(P,Q)(Dₚ(x)) = D_q(x).              (4)

For the first equality replay h/p after replacement. For
the second restore the original terms at the surviving
occurrences, reducing each to its actual descendant. Then
use that h/q is internal to Q. Row numbers distinguish
multiple occurrences of the same original expression.

**Composition.** If P precedes Q and Q precedes R, then P
precedes R and

    M(P,R) = M(Q,R) ∘ M(P,Q).                                          (5)

Take witnesses h for P,Q and j for Q,R and form h ∨ j. Work
over q with α = h/q and γ = j/q. Then α is internal to Q.
The transition α/γ from j is internal to Q descendants by
fact 3 and so is internal to R. From h every P occurrence
stays within a Q occurrence by fact 2. At the join all such
Q occurrences are within R, by the other path. This proves
precedence.

To see (5), take each Q occurrence at j, replace it by the
row of M(P,Q)(v) with that number, and read the R contents.
This gives the right hand side. It reduces within those R
sites to the left hand side read at the join. Here is why
the substitutions are valid even if γ copies one Q site and
reduces the copies differently. Run γ/α from h. Outside Q
the computation is exactly γ read with Q variables by fact
3. Thus there are the same Q descendants at the same sites
as in j, each with its original number. Inside each copy
the starting Q term from h has undergone a reduction, which
can be replayed after replacing the P terms and skipping
their internal steps. This gives exactly the P replacements
at the join. The argument also covers an R position which
coincides with a Q descendant and the case where a Q site
has no descendants. No inverse to a copying operation is used.

## 4. Overlapping copies of one proof

Choose a concrete path ρ from Fⁿ(x) to a cut as in (1). If
given only equality, take a common reduct and mark from the
right hand side. Reducts of the Aᵢ are still divergent at the
head. In the W case they still have the specified W form.

In a term Fᵐ(x) index the n-blocks by their number i of copies
of F to the **inside**, 0 ≤ i ≤ m−n. Keep F unexpanded in the
starting syntax, with one operand in F(−). Let ρᵢ mean the
path ρ with Fⁱ(x) substituted for x, inside m−n−i copies of
F, and take along its designated marks. All paths here have
common source Fᵐ(x).

For m = L = 2n−1 form σ, the join of the n paths

    ρ₀, ρ₁, …, ρₙ₋₁.

At σ take the outermost occurrences of the union of their
transported markings. Count coincident positions once.
Number them once and keep this numbering for all shifted
copies of σ. Denote the resulting cut by K, its context by
B and the list of **whole marked terms** by D. This gives
B D = Fᴸ. There is no need to test whether an individual
occurrence could later be erased.

Now m = L+1 = 2n. Compare these two cuts:

    P = F(K(x)),              path join of ρ₀,…,ρₙ₋₁,
    Q = K(F(x)),              path join of ρ₁,…,ρₙ.

The indicated shifts of σ are indeed the indicated joins,
by fact 4. **P precedes Q.** In the join of all n+1 paths,
the transition from Q is just the projection of ρ₀. First
compare ρ₀ with ρₙ alone. These two n-blocks are disjoint.
After the outside block ρₙ, every occurrence of its operand
Fⁿ(x) is inside a ρₙ mark. Thus ρ₀/ρₙ is internal to those
marks. Its own resulting marks lie inside them as well.
Formally, the comparison square is the substitution of
the inside reduction into the outside one, developing the
inside path in all surviving copies. Exterior contractions
can use the outside block's free name as an operator, but the
chosen contractions never use a lambda supplied by that name.

Project next over all intervening paths. By the cube and fact
3, the remaining transition from Q is still internal to
descendants of ρₙ marks, hence to Q. At the total join, every
ρ₀ mark is inside a ρₙ mark by fact 2. The marks from
ρ₁,…,ρₙ₋₁ are shared by both lists, with **the same transfers**
from their own paths. Thus every P mark is within a Q mark.
This works for n = 1 as well, with no intervening paths.
Taking T = M(P,Q) gives the first two equations of (2) by
(4). The use of outermost positions, and keeping marks which
have lost x, both matter for this argument.

## 5. The missing composite

In F^(2L)(x) consider the L+1 cuts

    Kⱼ = F^(L−j)(K(Fʲ(x)))                (0 ≤ j ≤ L).

Each consecutive pair is the comparison of §4 with a
substitution for x and extra outside copies of F. It still
has transfer T, by fact 4. Substitution changes the marked
terms, but **all the old x were in P marks** and hence
disappear upon replacement by the independent variables.
No new contraction was chosen. By (5) the transfer from
K₀ to the last cut (j = L) is Tᴸ.

The endpoint blocks of length L are disjoint. Use the same
substitution square as in §4, now for σ against σ. The
outside computation has endpoint B(D(y)) at free y. Inside
every y put the result B(D(x)) of the inside computation.
The transition from the outside cut is internal to its D
sites. Replacing the inside D sites by v leaves **D(B(v))**
in those outside positions. Thus precisely the same transfer
is D B. This proves (2), even on inputs where B identifies
different tuples.

## 6. Getting the equations for fixed points

At free v a row Tᵢ cannot have an abstraction reduct. Otherwise
Tᵢ(D(x)) would have one, contrary to Dᵢ(F x) in (2). For
each row which is not divergent at the head take a reduct
vⱼ a₁ … aₚ, allowing p = 0, and draw i → j. A path of length
L would give a row of Tᴸ with a free head, by repeatedly
substituting into these head expressions. The pending arguments
remain on the right. This contradicts D B, each of whose rows
is divergent at the head under any substitution. Thus every
path ends at a divergent row in fewer than L edges.

One must still take account of the **arguments** a₁,…,aₚ.
Merely following arrows as for pure projections ignores possible
self-references in those arguments. Use the fixed equations to
replace just the leading vⱼ by Tⱼ(v), recursively following
the selected heads until reaching a divergent row. Do this
in order of increasing distance from the terminal rows,
leaving all arguments alone. The terminal equations are
unchanged. If the preceding equations at smaller distances
hold, the new equation at distance d is equivalent to the
old one. Induction therefore gives the same solution tuples
in both directions. A divergent head with extra arguments
is still divergent at the head, also at free inputs.

In the W case we can say more. At the comparison in §4 each
Q mark remains W with a possibly reduced payload. Every
P mark inside it is either coincident or wholly in its
payload. For the first spelling Ω contains no W subterm.
For the second, the additional skeleton has no W subterm,
and the only parts crossing into the payload are the pair
abstraction and its variable-headed body. No P mark uses
the pair binder. Thus Tᵢ(v) is either a projection or a
term W(Hᵢ(v)). We can eliminate the projection rows by
following their arrows, including substituting the terminal
variables in all the surviving contexts, as in
[§5 here](lifting-word-equations.md#5-removing-projection-rows-for-the-fixed-count).
We have wᵢ = W(Hᵢ(w)) on the remaining variables. Put
uᵢ = Hᵢ(w). The maps w ↦ H(w) and u ↦ W(u) componentwise
are inverse between these solutions and (3), directly by
their fixed equations. Neither an unwrapping operator for W
nor a cancellation law for B is assumed.

Empty tuples throughout have one possible value. In that case
(2) already forces the count to be one. Each nonempty system
is a single closed fixed-point question by returning the
Church tuple of its rows applied to the projections from an
input, as in the word proof. All the correspondences here
hold for actual closed beta classes.

## 7. Examples, checks and limit

Take Church pairs and selectors and write x₁,x₂ for x applied
to the respective selectors. For any closed G put

    g(a,b) = G(W(a),W(b)),        F(x) = ⟨x₂,g(x₁,x₂)⟩.

The first component of F at free x is x₂. It cannot be made
from closed contexts of terms divergent at the head at x.
Otherwise select that component and run weak head reduction
with those terms replaced by variables. It could diverge,
give a lambda or expose one of the variables with arguments.
After filling, these choices give divergence or a lambda,
never x₂. On the other hand

    F²(x) = ⟨g(x₁,x₂),g(x₂,g(x₁,x₂))⟩

does satisfy (1) with W. Directly its fixed equations for F
are a = b and b = g(a,b), which give the one equation
a = G(W(a),W(a)). Solving F² alone would allow both
a = g(a,b) and b = g(b,a), a different test. The overlap
argument works without access to the two selectors in a
general E. The example also shows what the theorem does
**not** do. It does not derive (1) at n = 1 from (1) at n = 2.
In fact the identity never satisfies (1), by the same weak
head argument at x.

Ordinary proof above, independent review pending. Tests using
Lean 4.33.1 from formal/ at f433dff with lake env lean --stdin
and temporary sources outside the repository:

* CutCube.lean, SHA-256
  dd9558aee897b8e389c11603df02550e86287ba1cfa7db2976fd1c24bbd77259.
  PASS. On labelled syntax with numbered slots, unionSteps
  checks the two orders of developing sets of old redexes.
  readFire checks that reading each whole slot as an atom
  commutes with development. outerSquare checks both orders
  with a second selection whose action on the read syntax
  is trivial. The syntax assumes a slot cannot supply the
  binder for an outside contraction.
* CutCopies.lean, SHA-256
  cc892d304cfb74c985fc48fc276d75962542d6d3a7a2781eb3e5898bee0557d8.
  PASS. On actual untyped terms, copies checks the reduction
  in (5) given the descendant numbering and individual
  reductions. It includes different reducts of the same
  source in one row, under arbitrary binders and substitutions.
  through checks the inference of the final composite from
  successive composition and the disjoint calculation.

Both use propext and Quot.sound. These are local tests.
The choice of markings, existence and composition of the
path witnesses, and passage from closed F to the equations
are ordinary arguments, not certified by these tests.

The unresolved questions are whether the protected systems
admit any finite nonunique count and how to handle powers in
which the input is always used across binders or outside the
protected sites. The proof uses the prohibition on references
to surrounding binders both to extract D and to ensure that
the transfer rows are actual terms in their listed variables.
