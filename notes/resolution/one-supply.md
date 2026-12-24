# A change at one supply in a recursive external test

24 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8023625029).
Draft base ed9cc30bb27913b77634fce9d9029f40f0d576f2.
Use pure beta on all finite closed lambda terms, allowing divergence.

## Target and tests

Can a positive test send every fixed input except one to a default
answer a? Take a selector returning b at b, and a on a computably
enumerable set E. In particular E can be given by proofs about the
very operator being installed. For a finite example we would have
to prove b outside E, then rule out all remaining fixed classes.
With no restriction on E this is the external feedback case left
out of [Projection tables §4](projection-tables.md#4-equations-and-arbitrary-solution-terms).

We test a literal supply of b to its own instruction. First try
moving the single initial letter used in the proof of F b = b.
Can the rest be kept exactly as written? Test whether one can
change it on every closed input, even if E looks for the changed
terms. The crucial comparison is between two computations **before**
consumption of the change. Check the calculation of the fixed
points and the colour comparisons in temporary Lean. If this
fails to make a finite example, distinguish a property of the
equations from one of the implementation.

## 1. Result

There is such an implementation with the following obstruction.
It works for **every** c.e. test E installed as below, without
testing its consistency. E is the set of beta classes of its
printed terms.

* F b = b. For every x in E, F x = a.
* The answers a and b are different if and only if b is outside E.
* Whenever they differ, a closed program injects the whole closed
  beta quotient into the fixed points of F **outside both answers**.

Thus even a test which recognizes a and uses arbitrary finite proofs
about this very installation either identifies the answers or misses
infinitely many fixed classes. We do not obtain a dichotomy for all
other implementations, or count the other classes when a = b.

The idea of changing one occurrence comes from
[First back §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/first-back.md).
Here the equation being solved stays the same throughout the
change. The obstruction gives an injection and need not assume any
statement about the other rows of a parameterized problem.

## 2. A closed installation

Write Z for Ω, I for λu.u, and T(e,v,w) for the literal tuple
λh.h e v w. Put s(i) = Z (λr.i) on the normal Church numerals.
Use fresh binders. In formulas for words use composition, with a
free last operand. In formulas with parentheses around operands
use application. Use the equations of
[Links §2](composition-links.md#2-a-programmable-equation-for-unary-compositions)

    Cᵢ = Lᵢ Rᵢ,       Rᵢ = Rᵢ Cᵢ₊₁,       Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ,
    C = C₀,           P = Z C C Z.

Here are the exact special cases, using application. These are
finite templates. In particular t in X(t) is a term, with no
evaluation prescription.

    L₀(v) ≡ D v I,               w = R₀(C(Z s(1))),
    X(t) ≡ Z (C (C (D w t))),    a ≡ P(s(0)),          b ≡ X(I),
    D v t →* C₁(Z T(X(t), a, Z(L₀(v)))),
    F x →* P(T(x,a,b)).

Write out P at every occurrence on the right, and use the literal
word for a too. The clause for D with t = I gives the ordinary L₀
equation with Q₀(v) = Z T(b,a,Z v). Take Q₁ = C, Q₂(v) = Z (Z v).
At subsequent positions print the entries e of E, using

    Qᵢ(v) = Z T(e, Z v, b).

A failed trial can give Q₂ instead. We may include a among the e's
to fix it. Only one right instruction, Q₀, is used.

For precision, take one recursive generator W with alternatives for
C, R₀, D and the three indexed letters at i ≥ 1. In W use d d
followed by the corresponding selector and any index in place of
each named operator, including the ones in w, a and X(t). Use
λv.D (R₀(v)) I for C, λv.R₀(C₁(v)) for R₀ and **λv t** followed
by the stated body for D. Thus D in X(t) inside that body is
exactly d d followed by the D selector. There is no recursive
substitution of the whole definition of X into itself. Use the
ordinary abstractions over v at the other letters. Supply d with
W in W W. For example selectors can take the six alternatives
literally and the indexed letters can take their index before v.
This gives the displayed reductions by weak head steps, leaving
all the indicated operands untouched.

Select Q at a positive index before consuming its last operand,
as in [the literal programming convention](projection-tables.md#literal-programming-convention).
In particular emit the indicated tuple with the v in the specified
place. The expression for e needs only to convert to the printed
term, with arbitrary behaviour before delivery. A test about F
itself can use [ordinary numerical self-reference](own-row.md#the-construction)
on the program which prepares syntax, checking finite trials and
interpreting the resulting e. This requires no evaluator deciding
fixedness. The two special occurrences involving D in the rule at
zero are literal, independently of this interpreter.

### The fixed points

By Links, C Qᵢ C = C², so C³ = C² using Q₁. Thus P P = P by Q₂,
and P(T(e,P(v),b)) = P(v) for every printed e, by the corresponding
Qᵢ. In particular F e = a. Now

    X(I) = Z C⁴ Z (s(1)) = P(s(1)),
    Z(L₀(w)) = P(s(1)),                 C C₁ = C.

The last identity follows by expanding the R₀ in C = L₀ R₀.
Expanding just the occurrence D w t between the two initial C's
and the suffix w therefore gives

    X(t) = Z (C (C (C₁(Z T(X(t), a, Z(L₀(w)))))))
         = P(T(X(t), a, b)) = F(X(t)).                               (1)

This holds even with t free. No test on t was performed. In
particular b is fixed, and if b belongs to E we have a = b.

## 3. A supply which escapes every approval

First use §4 below **without any changes**. If b is outside E,
that comparison proves a ≠ b. We may therefore assume a ≠ b in
this section.

Use a closed waiting program R, different notation from Rᵢ.
Put

    t(u) = R (λk.k u).

Wait for evidence of the following event, for **some** closed u.

    X(t(u)) = a.                                                        (2)

Upon success R gives λp.I, otherwise R has no abstraction reduct.
Use R = U I where U waits and on success gives λq p.I. This
ensures R cannot equal Z in the waiting case. Indeed a common
reduct with Z would have to be Z itself, since it only stutters.
Prior to success the last operand I cannot meet its right half.

For instance prepare the text of U from the index of a numerical
search. Its weak head computation simulates successive finite
stages and exposes the indicated binders only upon success. The
search uses the numerical recursion theorem to see the text
built with its own index. It dovetails the closed u and finite
proofs in (2), without running the object in (2) to completion.
In the divergent case weak head standardization excludes an
abstraction reduct. This construction needs only the already
installed syntax of X and a.

If (2) holds then t(v) = I for **all** v. At the witnessing u
we get a = X(I) = b, a contradiction. So R stays waiting. In
particular, by (1),

    X(t(u)) is outside E for every closed u.                            (3)

This avoids the left test independently of how slowly it enumerates
its inputs. It does not show by itself that the X(t(u)) are
different from b or from one another.

## 4. Reading the last operand and the keys

We give one proof with two options. In the first use no modified
supply and assume b outside E. In the second use all t(u) above,
assuming §3. We compare words up to fresh binder names.

Start with Z s(0), Z s(1) of colours 0,1. Prefix by any finite
sequence of ordinary letters Cᵢ, Lᵢ, Rᵢ, Qᵢ, retaining colour.
Include also the following clauses, including in the interior
of a word.

* D v p, for v a word, is an ordinary L₀ on v when p = I.
  Also allow a bare auxiliary variable for p and keep the colour
  of v. Write X(p) with this same convention.
* In the second option also allow D w t(u) of colour [u], a
  separate colour for every closed beta class. Here w is the
  literal fixed suffix of §2. Thus the word inside the leading Z
  of X(t(u)) has this colour.
* Include the right instruction Z T(X(p),a,Z v) on a word v
  with its original colour. For the changed supply include
  Z T(X(t(u)),a,Z(L₀(w))) of colour [u]. These are precisely the
  new instructions needed after opening D. Allow ordinary
  prefixes over them.

In particular the word inside a has colour 0, that inside b
has colour 1. In all right instructions with an auxiliary p the
key becomes b on substituting I for the auxiliary variables.
The keys are outside E after this substitution, by the assumption
or by (3). The e of a left instruction is closed.

**Claim.** At any particular common reduct of two words their
colours agree. Induct on the number of nodes of that reduct,
allowing fresh auxiliary variables throughout. Use
[weak head factorization](../../formal/FrontierResearch/WeakHead.lean)
to these exact endpoints. Here and below a comparison of the
arguments inside two leading Z's uses a strict subterm, as
Z only stutters.

### Stops

Every weak head stop is one of the following, with the original
colour.

1. m v with m admitting an abstraction reduct and v a word of
   that colour.
2. m p with m on the weak head preparation of D v up to and
   including its binder over p. Here the last operand is I, an
   auxiliary variable or t(u), according to the clause above.
3. Z s(i), Z (Z v) or Z on one of the two kinds of tuples.

Indeed, at the ordinary letters any preparation before consuming
v has the first form. At D the last operand is p, and after
consuming it there is the literal C₁ on the indicated instruction.
At a positive Q selecting a tuple we have used the convention of
§2. An identity insertion can give Z (Z v) and a C insertion just
resumes the word. No word can reach an abstraction or a variable.
This verification follows the weak head steps only. The internal
reductions after a stop can be arbitrary.

A third stop cannot meet a first or second, by the respective
operators and confluence. Two first stops agree in colour by
induction on the last operands. A second stop cannot meet a first.
Indeed I and a bare variable cannot meet a word. And t(u) has
operator R which cannot reach a binder and is different from Z.
Hence t(u) cannot meet **any** of the three stops of a word,
including a second stop. These statements use the waiting case
only when the modified words are included.

For two second stops, the modified last operand cannot meet I
or a bare variable. Two modified ones give u = u' by reading
inside λk.k u, since R cannot reach a binder. Thus their colours
agree. This leaves two ordinary preparations, with v and v'
not necessarily equal. Compare the operators m,m' at their
actual common reduct. Up to their first binder they have the
respective last operands v,v', then become literally

    λp.C₁(Z T(X(p),a,Z(L₀(v))))                                       (4)

and the version with v'. A stop prior to exposure is an
application, so cannot meet an exposed binder in the internal
suffix of the factorization. Two prior stops give the result by
induction on the last operand. At two exposed binders use the
common body with a fresh variable p. The bodies are words of
the original colours by the auxiliary clause. The common body
is strictly smaller. This is why the proof includes words on
free p. Actually substituting I in this induction could have
increased the size of the endpoint.

### Delivered instructions

At two third stops s(i) can meet only itself. Indeed it has no
binder reduct, and in a comparison with Z v its operand would
have to meet a word. For two double Z's read the inner words
and use induction. A tuple cannot meet Z v.

At two tuple stops a left and a right cannot agree in their
keys. A beta equality of the keys could be specialized at I
for every auxiliary variable, contradicting the preceding
exclusion from E. Two left tuples give agreement by induction
on the words under Z in their first answer slots. At two right
tuples inspect their keys, which are all of the form X(p).
The comparison inside the leading Z of those keys gives
agreement by induction of their key colours. Those colours are
1 for every ordinary supply, [u] for a changed supply. Thus if
one is changed both are, with equal colours [u]. The resulting
answer colours agree. If neither is changed, use induction on
the words under Z in the second answer slots to conclude.

This proves the claim without any assumption of uniqueness
of the presentations. All descents were to parts of the given
common endpoint. In particular we did not use an assumed
inequality of the X's in comparing two right keys.

Apply the first option inside the two outer Z's of a and b
to finish the separation needed in §3. Apply the second there
and to X(t(u)). We get a closed beta injection

    λu.X(R (λk.k u))

into fixed points missing a,b, by (1) and the colours.

## 5. Check and boundary

Temporary Lean 4.33.1 on ed9cc30, from formal/ with
`lake env lean --stdin < "$file"`, external SingleSupply.lean,
SHA-256 42fb5ea5e2f8ee3d5258008426c9395f7e3d0154d1fe2845e7fd690c6e972431.
PASS. Table.original and Table.fixed check the two computations
with the extra C's from the displayed equations. Row.compatible
checks the colour inference at two exposed tuples assuming the
comparisons on their three fields. The lemma avoid checks the
diagonal implication at (2). Only Row.compatible reports an
axiom, propext. An initial rewrite also expanded the X on the
right of (1). Restricting that rewrite to the left checks the
stated equation. The lambda implementation, waiting behaviour
and the subterm arguments are ordinary proofs.

The particular route to the second answer matters. In this
implementation the supply of the key X(I) can be changed at
**one** occurrence with all other recursion unchanged. If
instead a program at the right instruction computes b as
closed syntax and evaluates it, (4) is no longer given. Is
there a way to make the change using just a beta proof of the
right key, or to exploit the absence of that change to get
coverage? [TLCA 25](../../research/problem.md) stays open.
