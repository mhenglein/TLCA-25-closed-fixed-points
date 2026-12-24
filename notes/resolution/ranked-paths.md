# A decoder that rules out finite count

24 December 2026. #149 and #150, draft base 5953214. Ordinary proof
with partial Lean tests. All equalities are pure beta, including
under binders. Products in §4 only are unary composition at a
free last operand. A term needs z when no reduct omits free z.

## Question and first tests

The [two commutation tests](centralizer.md) isolate a pair A,Kk.
Their uses as actual fixed points give infinitely many others
when k is a zero. Could one change the representation, keeping a
decoder on just the two answers? The one-hit lemma used there has
a premise about the form of a fixed point itself. A decoder need
not commute with the operator and its range need not be invariant.

Try to bound a head arity on the way to a retained argument.
The first pitfalls are an arbitrary program printed under a binder
and self-application with a recursive type. The bound has to allow
both, including reduction inside them. Check preservation under
substitution and the comparison with recursive calls in temporary
Lean. In the actual example test the type assignments as well as
the untyped list transitions. The general question would still
require an observation of this kind or a treatment of unbounded
arities and equal erasure behavior.

## 1. Result

There exists a closed nonconstant idempotent A whose values A(v)
at **all closed inputs** v are the same zero k, with the following
property.

> If F fixes X and Y and some closed D satisfies D X = λb.k and
> D Y = A, there is a closed beta-injection of all closed classes
> into the fixed points of F.

Consequently even a different encoding of each of the two answers
in [Centralizer §4](centralizer.md#4-where-a-single-return-fails)
cannot work for this choice of A if there is a common closed decoder
on the two encodings. For the chain of m−1 entries in that section,
decode any coordinate at which two tuples differ. No computational
hypothesis on how the encodings were chosen is needed.

Here is the more general test proved first. Take any expression
H(v,z), allowing other free names, with H(X,z) losing z, H(Y,z)
needing z. A **guard** is a subterm

    (λx.M) R N₁ … Nⱼ,      j ≥ 1,

with free z of the full term occurring in some Nᵢ. Its size for
this test is the number of arguments on the application spine
of the literal body M. For instance x P Q T has size three
regardless of what P,Q,T contain. This is measured in the body
before the redex consumes R.

If **one spelling** of H(Y,z) has a uniform finite bound on the
size of all such guards in **all its reducts**, the same injection
conclusion holds. This includes the case of no guards. It is
enough to exclude guards with just the particular half below.

## 2. Arbitrary labels in a single collision

Use the construction in [Nested guards §2](nested-guards.md#2-a-source-of-changes-in-each-late-image)
with r extra dummy arguments, r ≥ 0. Write I for identity,
I… for r copies and Q for a closed normal code with Q I = F.
Such a code results from prefixing applications in F by a fresh
variable and abstracting it. Use fresh binders throughout.

    D = λd q t e₁…eᵣ w x y f₁…fᵣ.q I
    P(t) = λx.x D Q t I… (x x)
    U(t) = P(t) P(t).

For any closed a,b,

    P(a) P(b) → P(b) D Q a I… U(b)
              → D D Q b I… (D D) Q a I… U(b)
              →* Q I U(b) = F U(b).                                    (1)

Thus U(t) is fixed. Replacement of t under the first binder of
the closed map t ↦ U(t) is capture-avoiding. Choose r so that
r+4 exceeds the bound of §1. We show this map is injective.

Suppose two inequivalent tags give one result. Reduce their calls
to a common term R. Track whole marks as in the linked argument.
At the first step of (1) the new mark is the **last** operand U(b).
Before such a step only the labels inside a marked call can reduce.
Outside steps transport, copy or discard marks, and each side has
disjoint marks. Reading all marks on a given side as a fixed point
V instead gives V up to beta. At the succession step the new
reading reduces to Q I V = V.

Two opposite marks cannot coincide since their labels would join.
A strictly nested mark is inside a label of the outer one. Indeed
the root of the inner one is a redex and the remainder of either
half is normal outside the label. Retain the outermost marks in
the union, classifying them by side 1 or 2. There is **no** claim
that dropped inner marks are inessential to beta equality.

* Read all side 1 marks, including inner ones, as Y. This gives
  a representative of Y. Each retained side 2 mark is still
  of the form P(a) P(b) with closed labels, possibly changed
  by edits inside them. Call this term R₁.
* Instead read all side 2 marks as X, giving R₂ = X. The retained
  side 1 marks now have possibly changed closed labels. H(R₂,z)
  loses z. In this loss we may read **all retained side 1 calls
  as Y** and still have loss. Indeed follow the loss proof from
  these marked calls and read every descendant as Y. Each step
  respects beta by (1), even at a call with two different labels.
  The endpoint still omits z because each inserted Y is closed.

The term in the second item after this last edit is exactly
H(R₁,z) with all retained side 2 calls replaced by X. Both edits
at the outer sites swallow the opposing inner edits. Hence a
representative of H(Y,z) has disjoint marked calls of form (1)
whose joint replacement by X allows loss.

Join this representative with the proposed bounded spelling,
following the marks in the former. Reading surviving marks as X
still gives loss by (1) and confluence. Read them instead as one
fresh free variable u. Then u := X gives loss of z. By
[mask projection](nested-guards.md#3-all-the-guards-on-each-path)
there is an open reduct in which every z lies in an argument of
a u-headed spine. The same calculation works after splitting the
original u occurrences into fresh variables. No such variable
could have supplied a beta contraction. Each of the covering
heads is now one of those variables. Fill them by their original
respective whole calls, with their actual labels. We obtain a
further reduct of the bounded spelling. Some z survives by need,
and is guarded at size r+4, a contradiction.

The use of loss in the second item is important. A different
label inside an outer call need not preserve its beta class.
The argument also works for two different r or normal Q choices
for the same F, giving disjoint families whenever at least one
side exceeds the bound. Assign that one to side 2. If the halves
can never coincide, the tags themselves need not differ.

## 3. A certificate for a uniform bound

Use a finite graph of types. A node is a ground type of height
zero or an arrow with a domain, result and height **one plus
the height of the result**. Cycles through domains are allowed.
An arrow can accept only weight zero or any natural weight,
written → and ⊸ respectively. Give each free variable a type
and a natural weight. The mass of a term is the sum of weights
of its free occurrences. Use the following rules.

* A variable has its declared type. An application of a term
  of arrow type to a term of its domain type has the result type
  if the input mass is allowed.
* For an abstraction of arrow type, type its body at the result
  for every allowed weight k of its parameter, with the domain
  type. The total contributed by occurrences of that parameter
  must be k. Thus for ⊸ the parameter occurs exactly once.
* **Any term of mass zero** can be given any ground type.

This last rule can hide an arbitrary partially evaluated syntax
enumerator. To check a derivation for all weights it suffices to
use each ⊸ parameter once, keep all such names out of the
ground exceptions and ordinary-arrow arguments, and count only
the specified external names as positive. This sufficient check
will be used below.

These rules preserve the type and the exact mass under reduction.
Under substitution require the replacement of each variable to
have the same type and mass as that variable. Free mass is
preserved by counting the sites, also under a fresh binder.
Consequently substitution preserves the derivation, including
the arbitrary ground case. For a contraction take the actual
operand mass as k in the rule for its operator. The binder
condition gives equality of the masses. A reduction in a term
admitted by the ground rule cannot create a free positive name.
For a reduction under a binder, preservation for weight zero
gives preservation of outer mass. Subtracting from preservation
for weight k proves the binder condition again.

A term assigned positive height h and with l arguments on its
outer spine needs a type of height h+l at the head. Peel the
application rules, which are compulsory at positive height.
At a guard over an occurrence of a positive-weight free name the
ground exception cannot conceal the path to that occurrence. The
subterm (λx.M) R has a positive-height result type since at least
one operand follows it. Its lambda must be typed by the binder
rule. Thus M is typed at that positive result height, for example
taking k = 0. Its outer spine length is bounded by the maximum
height in the graph. Use weight one only at z and zero at all
other free names. By preservation this gives the bound of §1
and also ensures need if the initial mass is positive.

## 4. A typed idempotent with one closed value

Here are the details of the example, including the two sources
of recursion. Use two ground types o,r. Define

    tag = o ⊸ r,      pair = r ⊸ r ⊸ r,     out = tag → pair → r
    N = r → (N → r) → r,        Jtype = o ⊸ out
    Ftype = Ftype → Gtype → tag → pair → N → r ⊸ r ⊸ r
    Gtype = Ftype → Gtype → tag → pair → N → r.

The enumeration uses Scott zero 0 = λx y.x and s(t) = λx y.y t
of type N. Let E be a closed program enumerating all closed terms
up to beta on these numerals. For example convert to a natural,
decode closed combinatory syntax and fold it over S,K,I. The
expression E t at a weight-zero t, and I when used as a list
entry, receive ground type o by the last rule.

With p,q,a,h free write the following applicative macros. The
binary constructor h prevents an item from having to act as a
function on the next item.

    G(t) = q p q a h t
    L(t,w,v) = p p q a h t w v             B(t,w) = L(t,w,G(t))
    f = λp q a h t w v.L(t,a(E t),h (B(s(t),w)) v)
    g = λp q a h t.h (B(s(t),a I)) (G(t)).

Use p=f, q=g from now on. They have types Ftype,Gtype. Put

    Hᵢ(x) = B(i,a x),         J = λx a h.H₀(x)

at Scott numerals i. This J has type Jtype. The two reductions

    Hᵢ(x) →* L(i,a(E i),h (Hᵢ₊₁(x)) (G(i)))
    G(i)  →* h (Hᵢ₊₁(I)) (G(i))

give Hᵢ(I) = Hᵢ(E i) by taking the first expansion on the left
and expanding the tail on the right. Equality of Hᵢ₊₁(x) and
Hᵢ₊₁(y) implies equality of Hᵢ(x) and Hᵢ(y) by the first
expansion. This proves J(v) = J(I) for every closed v. At the
free name the argument is retained by §3. Only this direction
of the list argument is used.

To make an idempotent use the three rows of
[Links §2](composition-links.md#2-a-programmable-equation-for-unary-compositions)
cyclically, with indices modulo three. Write Ω = (λx.x x)(λx.x x).
Use the following instructions and equations in composition
notation, with each letter acting on the free last input.

    Q₀ = C₀,               Q₁ = Ω Ω,              Q₂ = Ω J Ω
    Cᵢ = Lᵢ Rᵢ,            Lᵢ = Cᵢ₊₁ Qᵢ Lᵢ,      Rᵢ = Rᵢ Cᵢ₊₁.

Here Ω Ω denotes λv.Ω(Ω v). Each Ω occurrence can be typed at
B = o ⊸ o or U = out ⊸ o as required. For either such result T
assign λx.x x the type Z = Z → T with x of weight zero. Use
U for the outer Ω of Q₂. All nine letters have type B.

For explicit implementation take the nine projections of type
S = B → … → B → B with nine inputs. Let W = λd j.j K₁ … K₉.
The K's in row order are the displayed right sides made literal
abstractions on a final argument. In their bodies replace each
letter by d d applied to its projection. Then W has recursive type
Wtype = Wtype → S → B. Take each letter to be W W applied to its
projection. The displayed equations follow by head steps at a
free input. No power of a universal enumerator has to terminate
to justify these steps.

For i = 0,1,2 we have C₀ = C₀ Cᵢ₊₁ = Cᵢ₊₁ Qᵢ C₀ by right and
left expansion of the successive end letters. Thus

    C₀ Qᵢ C₀ = C₀ Cᵢ₊₁ Qᵢ C₀ = C₀².

By Q₀, C₀³ = C₀². Set A = Ω C₀² Ω. By Q₁ and Q₂ this gives

    A A = A,                 A J A = A.

Therefore all A(v) for closed v are equal, and each is a zero
because of the outer Ω, which merely repeats at the head. A(b)
has ground type o and mass one for b of type o and weight one.
By §3 every reduct still has one such occurrence, and the guard
sizes are bounded. Apply §2 to H(v,b) = D v b for the decoder
in §1. This completes the claim.

## 5. No bounded observation in a second example

Changing A can defeat the **bound** for every observer at once,
even when the two answers still have an erasure difference.
For each n ≥ 0 take

    pₙ = λx.x x I…        (n copies),              Gₙ = pₙ pₙ.

Each Gₙ is a zero. Every reduct has the form Gₙ followed by a
string of I's, since both halves and I are normal. Use
[Simultaneous idempotents §2](simultaneous-idempotents.md#2-passing-through-arbitrary-operands)
with J and these Gₙ as instructions. Each needs its argument,
and the list is computable. Call the resulting nonconstant
idempotent B, and let c be its common value on all closed inputs.
Thus B b = B (Gₙ (B b)) openly, in application notation.

Take **any** H with H(λb.c,z) losing z and H(B,z) needing z.
The opposite direction of change is impossible here. If H(B,z)
loses z, use the presentation B b = Ω (D (Ω b)) of that
construction. Marks around Ω b never supply a binder, including
after substitution into b. Replacing b there by I at all the
initial sites gives H(λb.c,z) and still allows loss. More
explicitly, replay the exterior steps and discard internal
steps in each mark. Any surviving edited mark reduces to Ω I
and cannot contain z. The forward direction does occur by taking
H(v,z) = v z.

We show guard sizes are unbounded from **every** spelling of
H(B,z). Write c = B Ω. In the loss proof from H(λb.B Ω,z)
replace the displayed Ω sites by a free name u. This still
works since the inserted Ω cannot supply a binder. Now start
instead with the occurrence-specific replacements u := Gₙ (B b)
under the indicated binders, renaming them to avoid capture of
other variables. This input represents H(B,z). Replay the open
loss reduction on its outside, letting substitutions act also on
the insertions. This is possible because u never supplies a
binder in the open reduction. Every remaining z lies inside
the last operand of a Gₙ application, since outside the insertions
the endpoint has none. This cover persists in all further reducts.
The head may add I arguments but never consumes one. A join with
any proposed spelling still contains z by need and therefore
has a guard of size n+1.

This example disproves extraction of a bounded observation from
a bare erasure difference. It gives no finite count above one.
For instance both B and λb.c solve the square equation below B,
which has infinitely many solutions by the simultaneous theorem.
Bounds excluding a particular shape of guard could still be
stronger than a bound on all sizes.

## 6. Checks and limits

* From formal/ at base 5953214, Lean 4.33.1, lake env lean --stdin,
  external RankedPaths.lean, SHA-256
  ce1d881db6c38261da29309323f1e6258e0ae4c9b68e4a176cfdc9c37dd2c962.
  RankedPaths.subject checks preservation of the assignment
  and mass for parallel reduction. finalBound checks exact mass
  and exclusion of a guard larger than the cap in every reduct.
  This includes the unrestricted mass-zero ground rule. The
  reported axioms are propext, Classical.choice and Quot.sound.
* From the repository root, python3.12 -B experiments/resolution/ranked_paths.py
  checks the finite type certificate on the actual macros with
  E a parameter, then erases types for syntax tests. There are
  38 type nodes with maximum height 10. Each of nine word rules
  took 12 head steps. At each of the first five numerals the two
  open list transitions took 7 and 5. The probes for r = 0,1,10,64
  took 8,10,28,136 to reach the application of Q I to the next
  call. Script SHA-256
  6a4cbe584be364885a6761679f176f2c5248327521968408e4db45efc689f782,
  imported supply_windows.py
  8b6e774a1044a5e34dae3f86477b428b479f191ec462422abe62feb99712b820.
  These finite tests do not check arbitrary coefficients or
  all reductions by enumeration.

The collision proof and the research conclusions are ordinary
arguments pending independent review. This excludes a concrete
family of encodings of the two-test example. The next question is whether
a particular family of guards can be excluded even when sizes
are unbounded for every observation. An erasure difference itself
is also not known to follow from inequivalence of fixed points.
