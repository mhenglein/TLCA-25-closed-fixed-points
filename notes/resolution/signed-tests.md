# Do finite signed counts distinguish the two intended solutions?

22 December 2026. Issue #150, base 94f6da4. In the approval list
we need a computable test on a proof x = F[x]. It suffices to assign
one of two answers to every *proved* solution and direct a link to
the selected anchor. Equality of anchors must still be disproved for
that very installation. A negative answer is useful if it identifies
a concrete restriction on any such test. This is separate from the
unrestricted count in #149.

Try assigning a change to each conversion. On applying the constructor
F multiply the change by 1/3. Require additivity, path independence
and values with denominator a power of three. A path x to F[x] then
gives a well-defined parity on the class by reducing modulo two.
The change at a distinguished unfolding can be 1 and at an ordinary
one 0. Check first whether counting just one direction of a special
link at every depth is consistent on finite loops. Next check actual
arbitrary substitutions and copying under binders. A proof restricted
to visible frames or to the syntax of an anchor cannot be used to
certify arbitrary fixed spellings. Stop if that extension is equivalent
to assuming the desired classifier or has a direct counterexample.

## The unfolding square

Write W(f) = λv.f(v v) with v fresh, D(f) = W(f) W(f).
Suppose f →* g is any reduction of closed terms. Then

    D(f)   →    f D(f)    →*    f D(g)
      ↓*                           ↓*
    D(g)   →    g D(g)    =     g D(g).

The first vertical arrow reduces both copies of f. In particular
the two D values are **the same closed fixed point of f**. This
square needs no property of f.

Write w(x,y) for an additive path-independent bit on conversions.
The proposed weighting in the introduction gives such a bit by
reducing modulo two, since 3 is odd. Suppose w(f X,f Y) = w(X,Y)
on all closed conversions. Comparing the paths around the square
gives

    w(f D(g),g D(g)) = w(D(f),f D(f)) + w(D(g),g D(g)).             (1)

Here and below + on bits is modulo two. In particular a rule that
gives the same bit to all the displayed self-applications forces
the left side to be zero. There is no assumption on the weight of
D(f) to D(g), nor a bound on the number of copies it visits.
Agreement just on the two self-applications in question suffices.

Here is the test on a specific list idea. Use the normal six- and
four-argument generators from
[Repeated assignments §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/repeated-assignments.md#1-the-list).
Use f for the **whole operator** λx.□(J[B(x)]) and p,q for the
installed generators. Here B(x) = λl r.r x and □(u) = λs.s u.
At address 0 put A = λl r.l I in front and B(P) at the back,
P = □(J[A]). Release the literal latter expression by the
normal branch of §4 of the same reference. This only uses p,q
free at template time. The ordinary list expansions give P = f P.
Possible later links would relate B(s) to B(x) for a default
fixed s and positively checked fixed x.

A first proposed bit counts one back expansion at address 0,
including at nested levels. Constants of integration or the
orientation of the expansion make no difference modulo two.
For g, inside f do one back expansion at the root, retaining
the new child and terminal. Stop before any further expansion.
Lift that calculation to f D(g) leaving the operand untouched.
If this calculation has weight one but both plain unfolding
steps have weight zero, (1) refutes the rule. This is a finite
comparison, with no pending test on the later links.

A second proposal counts the special back only in a field that
has no B entry at address zero yet. At the root the old B(x)
then suppresses the charge. But inside the just inserted child
release B(P), without further work in P. Call the resulting
operator g₁. In that literal P the sole root entry is A. Perform
its first back, giving g₂. Apply (1) to f →* g₁ and f →* g₂.
The comparison of the two conclusions must account for the
*different operands* D(g₁), D(g₂). Thus, for a rule giving a
fixed bit to this prefix of the operator independently of its
untouched operand and the same bit on the three unfoldings, the
extra first back must have bit zero too. The argument allows
any common charge for the release or the first insertion at
the outer field. It also excludes tracking a designated back at
a fixed finite further depth reached in the operator by such
insertions. It does not exclude global dependence on the
operand, nor a change in the charges for unfolding modified
texts. Those are exactly what a repair would need to examine.

**Scoped check.** In an external file `Square.lean`, SHA-256
`4ad6f1601b0337b1d3e1eee70ad6908c0a3ee4801ea1e4a5013a7c13915e1b72`,
run `lake env lean --stdin < "$file"` from formal on Lean 4.33.1,
base 94f6da4. PASS. `Signed.same` checks the reductions, also
with arbitrary free variables. `Signed.no_const` assumes the
additivity law on Beta, preservation just on the indicated
inclusion, and agreement on the two unfoldings. It gives the
zero conclusion. Both report only propext and Quot.sound.
The list application above is ordinary mathematics.

## Any finite table of context effects fails

There is a further restriction independent of the list. Let w be
as above with computable values on supplied closed proofs, with
w(x,f x) different on two closed fixed points. For a closed term
u, its response is the function

    Rᵤ(x,y) = w(u x,u y),         x =β y closed.

These are responses to all conversions, including under binders.
A computable bit on spellings p cannot give w(x,y) = p(x)+p(y).
Otherwise p(x)+p(f x) would be computable and invariant on all
closed terms by preservation, hence constant by the ordinary
waiting argument. This is the bit case of
[A014](../../research/approaches/A014.md).

If u =β v, the two responses differ by a computable potential,
namely x ↦ w(u x,v x), using a fixed proof u = v. This follows
by comparing the two paths around the application square.

**Simultaneous test.** On any finite list of conversions there
is a single response vector attained by a representative of
*every* closed class. Indeed the vector is a total computable
finite colouring of syntax. For each colour take the c.e.
invariant property of having a representative of that colour.
If each property missed a class, a program could wait for any
property at its own syntax, then return a representative missed
by that property. One must succeed, a contradiction. This
argument uses a finite list of missed classes as constants, not
an algorithm for finding misses.

It follows that any pair of closed operators having only
finitely many distinct responses **within each of their two
β-classes** have responses differing by a computable potential.
Take a finite test distinguishing all the finitely many distinct
functions across the two classes, using one witness per unequal
pair; then the simultaneous test gives a literal common response.
Transport to it within the two classes.

There are infinitely many operators with pairwise incompatible
responses modulo computable potentials. Take the projections
uᵢ on a Church-encoded list of arguments, using i second
projections and one first projection, indexed from zero.
For i ≠ j, put x in slot i and a closed constant in every
other slot of a fixed tuple long enough for both. If the two
responses differed by a computable potential, restrict it to
these tuples. Transport along the uniform projections using
the application square. Slot i gives w and slot j gives zero,
contradicting the absence of a potential for w. More generally
no nonempty finite sum of these responses is a computable
potential, by the same restriction at one summand. This uses
just ordinary nested pairs λc.c a b. No test on malformed
lists is needed.

Consequently, all but at most one of these projection classes
have infinitely many distinct responses **even within the
spellings of that one projection**. In each such class the
span over the two-element field has infinite dimension.
The same is true of the differences from any one response
there. In particular a finite-state rule in which application
acts on a finite summary of a proof by a table depending on
the enclosing operator cannot compute the required nonconstant
bit. The elementary square in (1) also rules out a raw count
without assuming a finite table for arbitrary applications.

These are obstructions to the proposed tests, not proofs of
the count. A014 obtains a possibly noncommutative group from
an *already* valid classifier. One may not assume there is
an additive bit with two values for every operator with two
inequivalent solutions. Freeze local insertion counts and
finite tables. The question is whether actual fixed-point
proofs, without a prior classification, admit a global
argument using the finite-size assumption.
