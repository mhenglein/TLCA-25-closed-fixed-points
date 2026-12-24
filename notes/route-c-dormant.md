# Two normal operators suffice for the whole spectrum

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7913488704) · [Problem](../research/problem.md) · [Tests](../experiments/route-c/dormant.py)

**Ordinary reductions in pure λβ.** A word acts by composition, with
the first letter outermost. All points are closed, including divergent
ones. Periodic action means the map on all points of some positive period.

1. Two explicit closed β-normal letters suffice. Each has an openly
   constant power. Yet every closed operator has exactly its periodic
   action up to a computable change of names on a word in the letters.
   In particular the spectrum on words is the full TLCA 25 spectrum.
2. A second pair keeps this universality with a common, strictly
   increasing sequence of input kernels determined by word length.
   A third pair has **exactly the same kernels at every word** but
   every nonempty word has infinitely many fixed classes.

Part 2 uses one list with only finitely many accessible instructions
at each finite prefix of a free state. We classify arbitrary finite
cycles of changes to the state update. Compare [Growing prefix §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/growing-prefix.md#6-one-actual-class-infinitely-many-extra-ones)
and [Ordered links](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/ordered-links.md),
where one kernel serves every word. Neither reduction decides whether
any word in the first pair has finite count above one.

## Two normal letters

Use Church tuples with projections. Write I for identity and K,S for
the usual λa b.a and λa b c.a c (b c). Use these five instructions Mⱼ
on raw terms, defined by projections even on malformed inputs.

1. Send x to ⟨x,I⟩.
2. On ⟨x,t⟩ return ⟨x,⟨S,t⟩⟩.
3. Do the same with K.
4. On ⟨x,⟨v,⟨u,t⟩⟩⟩ return ⟨x,⟨u v,t⟩⟩.
5. On ⟨x,⟨u,t⟩⟩ return u x.

In seven coordinates A,B,C₁,…,C₅ write pᵢ for p applied to the
corresponding selector. Define

    D₀ p = ⟨p_B, I, M₁(p_A), …, M₅(p_A)⟩
    D₁ p = ⟨I, p_C₁, p_C₂, p_C₃, p_C₄, p_C₅, I⟩.

Inline the right sides with projections as successive selector
arguments on p. For instance the application in M₄ is headed by p.
The resulting abstractions are normal. D₀³ and D₁⁶ are openly
constant by following the coordinates. Each therefore has one periodic
class, fixed since it commutes with its constant power.

The block 0 1ʲ 0, j = 1,…,5, returns

    ⟨Mⱼ(p_A), I, M₁(I), …, M₅(I)⟩.

Indeed B reads Cⱼ across the j ones, while A dies at the first one.
The last five outputs need not be I. To compile a closed H use
bracket abstraction to a closed SK tree, with the full application
rule and I represented by SKK, avoiding η. Run instruction 1, then
the tree in postfix order using 2–4, then 5. Concatenate the blocks
in **reverse** execution order. The resulting word W satisfies openly

    W p = e(H(p_A)),          e(z) = ⟨z,I,M₁(I),…,M₅(I)⟩.

Every periodic p is in the image of e by its last step. First
projection and e are inverse on the periodic parts and intertwine
the actions. This includes every possible fixed point of W.

Replacing j by j+r in the block lengths and inserting r more shift
positions before C₁ forces every word of length < r+3 to have a
constant power. Indeed any surviving cycle of coordinate dependencies
must go A → B, take at least r+1 ones and return to A by a zero.
For an endlessly repeated shorter word containing a zero the runs of
ones are too short. Ones alone also die. Extra positions have output
I under zero. Thus even a chosen finite initial length of word tests
can give only singleton answers on a universal pair.

More precisely, outside cyclic rotations of concatenated blocks,
**every word has a constant power**. In the repeated word an
indefinitely surviving dependency would have to follow the specified
cycle, moving through A infinitely often. Two consecutive zeros
occur precisely across a block boundary on such a path. Hence
that boundary repeats after one word length, giving a rotation
parsed into complete blocks. Without survival all seven (or 7+r)
coordinates are constant after finitely many repetitions. This
argument follows dependence on the input, allowing Mⱼ of a constant
to be a different constant. Among length m words, at most

    m ∑_{1 ≤ h ≤ m/(r+3)} 5ʰ

can therefore have more than one fixed point. For any ε > 0 choose
r large enough and the bound is below (1+ε)ᵐ for all sufficiently
large m. The full spectrum persists in this sparse family.

## A state update test

Use s b = λh.h I b, τ b = b (λu v.v), so τ(s b) = b. Fix a closed
ω = s ω by self-application. Write P(x) for the middle projection of
x ω. There is a **single** closed list program J taking b and y, with
J_b injective on β-classes even with free parameters, for which

    G(H,T) x = λb.⟨b, H(P(x)), J_b(x(T b))⟩.

Here and below G denotes this displayed operator. We construct J and
classify the periodic action of nonempty words in G(Hᵢ,Tᵢ), with
arbitrary closed Hᵢ,Tᵢ. Number phases cyclically in outermost order.
From phase i and state b, move to i+1 and state Tᵢ b. Let tᵢ,l(b)
be the state after l moves. Call a schedule aligned if for some k
and **every** phase i, openly on fresh b,

    tᵢ,k+1(b) = s(tᵢ,k(b)).                                       (1)

This implies agreement at every later step by applying (1) at the
shifted starting phase and input. Earlier steps can disagree.

* On alignment P is a bijection of periodic parts onto the action
  of the corresponding word of Hᵢ.
* Otherwise, above each fixed point of that base word there is a
  closed injection of all β-classes into fixed points of the lifted
  word. In particular its count is ℵ₀.

## The list and the finite guards

Use the [seven-operand list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/bound-arguments.md#1-the-operator)
at parameter b. Its classifier C_b has kernel the equivalence generated
by the printed links at b and β. Use two disjoint tuple tags, base and
via, distinguished by normal numerals. Put

    J_b(y) = C_b(base(b,y)).

At index j check finite evidence of (1) for a finite cyclic list of
updates, and two cycles of closed terms Xᵢ,Yᵢ with the same closed
aᵢ at each phase, satisfying openly

    Xᵢ z = ⟨z,aᵢ,J_z(Xᵢ₊₁(Tᵢ z))⟩,
    Yᵢ z = ⟨z,aᵢ,J_z(Yᵢ₊₁(Tᵢ z))⟩.                              (2)

Use the version with outer abstractions on both sides, e.g.
Xᵢ = λz.… . Finite β conversions suffice. Enumerate every certificate,
using a finite block of two links per phase, with the same j throughout
that certificate. For failures use reflexive links on a third tag.
Put d = sʲ(τʲ b). For phase i print

    base(d,Xᵢ₊₁(s b))  ~  via(j,i,⟨tᵢ,l(b) | 1 ≤ l ≤ k⟩),
    base(d,Yᵢ₊₁(s b))  ~  via(j,i,⟨sˡ b   | 1 ≤ l ≤ k⟩).

Use I for an empty tuple. The via key (j,i) is shared by just
these two edges. Pairing and finite blocks can be coded by numerical
addresses. At b = sᵐ n for fresh n,
only j ≤ m can attach directly to a base input of J_b. For larger
j apply τ exactly m times to the proposed equality. Its left
side has an abstraction reduct from the remaining j−m cells, and
its right side reduces to the free variable n, contradicting
confluence.

For installation, compile the two endpoint programs on numerical
addresses to return the indicated syntax abstracted over b, then
apply to the supplied state. Use [the normal guards and syntax recursion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#5-a-computable-test-for-the-threshold).
From a proposed numerical program index write the literal generators
and J without running the program. The program checks proof texts
against that spelling of J. Take its own index by the numerical
recursion theorem. Only bounded syntax checks are needed at any
address, with no test of normalization of a payload.

**Why all base inputs are protected.** Suppose d = b and the two
via tuples agree. Their projections give tᵢ,l(b) = sˡ b for l ≤ k.
Equation (1) gives the next step, then its shifted instances give
all remaining steps. The two links give equality of the J terms in (2), hence
Xᵢ b = Yᵢ b. The hypotheses persist at i+1,s b, since prefixing a
state in the image of sʲ stays in that image and the remaining moves
agree. Thus Xᵢ₊₁(s b) = Yᵢ₊₁(s b) as well. This argument uses the
printed equalities alone, before any injectivity claim.

Work modulo β at any b. Split a finite path between base vertices
at every visit to base. Each excursion can only use one via key.
Starting at base(b,y) it requires d = b. Changing sides requires
equality of the via tuples, so the preceding paragraph says it
returns to that very base vertex. Shared base vertices between
certificates cause no problem. This proves injectivity for every b.

## Reading actual joins

For clarity these are the details of the list facts used here.
At a fresh binder c the old payload y is wrapped as c y. With
normal generators f,g and index t the stage and terminal have form

    f f g c b t (c y) v,        g f g c b t.

The stage replaces its token by the front print and puts the old
one in a new first child at the next level. The terminal appends
a child with the back print. Both keep the state. Opposite choices
give the printed equalities. For the converse use the
[unfinished-join argument §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/ordered-links.md#2-actual-joins-including-unfinished-reductions).
We need corresponding token joins **inside the given endpoint**.

Decorate each source token occurrence separately, even at equal
payloads. A forest at level l is one stage with a tail. A tail is a
terminal, a fresh placeholder w, or a child forest at l+1 applied
to another tail at l. Every front step prepends a child carrying
the previous token. Each back step appends a child with a new token.
For two forests or two tails at the same level with a common reduct,
we claim there are expansions of the same shape using **each old
token once**. Every matched token pair has a join at a subterm of
that very reduct. Allow a common fresh placeholder at the tail end.

Induct simultaneously on the size of the endpoint. Use
[exact head factorization](../research/claims/C019.md) on both arms.
The head steps precede all work in the spine arguments. Thus a print
starts with the indicated state and index, allowing arbitrary later
work in either. The spine never tests the state.

* At two forest roots first record each whole block of seven head
  steps as a front. The stops have the same number of remaining
  arguments, since the head is then an abstraction and the remaining
  work preserves the spine. With at least two left, the last two are
  c y and the tail. Strip c for the token join, and recurse on the
  tail subterm. The common binder name c is fresh for the payloads.
* With only the tail left, recurse separately on the argument and
  on the operator body opened at the same fresh w. Count one more
  front on each side. Each body is a forest with the new front
  token and a first child containing the previous token once,
  followed by w. In the body comparison w can only match w and
  stays a single final placeholder. Graft the matched tails there
  at the level of expansion descriptions. No β substitution in
  the common endpoint is needed. The two sets of subjoins are
  disjoint and no payload contains w.
* For tails two placeholders match directly and two terminals can
  be left alone, since they carry no source tokens. A nonempty tail
  stays an application with a forest operator that cannot reach a
  binder, by the repeating head blocks. Against it a terminal must
  complete its five steps, since its earlier stops have operators
  admitting a binder reduct. Count the resulting back. Split the
  application and recurse on its two proper parts. A placeholder
  cannot meet either nonvariable shape.

This proves existence of a matching. It asserts no uniqueness across
factorizations. In particular copying within y never copies the
wrapper as a token in this induction. Counting tokens in each
link component and subtracting one for each expansion in its
component recovers the original component. This gives the kernel
used above, and also the old versus new test below.

## Periodic points

P intertwines every letter with H. A periodic point of a word is
a cyclic family Xᵢ as in (2), repeating the word as many times as
needed, with aᵢ = Hᵢ aᵢ₊₁. Indeed each Xᵢ is an actual output and
has the required abstraction. Conversely any such cycle of aᵢ lifts
by simultaneous self-application solving (2), and P(Xᵢ) = aᵢ. Two
lifts of the same periodic point have matching aᵢ at all phases on
a common multiple of the periods, by evaluating suffixes.

Under (1) these lifts supply a certificate j. After k+j steps from
any phase the state has at least j initial s cells and all future
moves agree with s. Hence X and Y agree there by the link proof.
Work backwards with (2) to get equality at the original free state.
Reabstract using the literal output binders. This proves bijectivity.

**Failure of alignment.** Some starting phase at fresh n has
disagreements arbitrarily late. Otherwise take a common bound for
the finitely many phases. Use a fixed base point and its cycle aᵢ.
For m phases put, cyclically,

    Rᵢ = λr₁ … rₘ z v.⟨z,aᵢ,J_z(rᵢ₊₁ r₁ … rₘ (Tᵢ z) v)⟩,
    Zᵢ(u,v) = Rᵢ R₁ … Rₘ u v.

Inline the tuple, list abstraction and base tuple literally. The
functions λz.Zᵢ(z,v) give lifts for all closed tags v. Compare
Zᵢ(u,v), Zᵢ(u,w) starting at the indicated phase and n, and then
at subsequent actual states u. Suppose there is a join with v ≠ w.
Choose one with smallest endpoint among these comparisons.

An application endpoint still has a common reduct of the tags as
last argument, since consuming that argument immediately gives the
tuple binder. At a binder endpoint factor both head paths through
the displayed tuple. The rigid components give a join of the two
lists. An old token cannot meet a print. The only possible tag is
base, and projecting its payload would give

    Zᵢ₊₁(Tᵢ u,v) = Xₕ(s u)

or the corresponding equality with w or Y, for a certified cycle.
This is excluded **even if its via guard fails**. First projections
give equal states. At equal states the third projections and
injectivity of J give equal whole successors. Repeating forces the
remaining actual states to equal a sequence eventually following s,
contrary to the choice of phase. Consequently the old tokens match
one another. The actual subjoin, stripped of the rigid base tags,
gives the next comparison at a strictly smaller endpoint, impossible.

This proves separation at the indicated phase. Equality at any
other phase would propagate to it by composing the preceding
letters around the cycle. Abstracting v therefore gives the stated
closed injection at the start of the word.

## Two families with the same growing kernels

Use ω = s ω as above and let Id be identity. For i = 0,1 take

    Aᵢ = G(Dᵢ,s),             Bᵢ = G(Dᵢ,Id) ∘ G(Id,s).

An A word preserves the periodic action of its D word. In a B word
every turn includes an identity update. Starting from a free n the
states sˡ n differ from their successors by cancelling cells. Thus
(1) fails and there are infinitely many fixed classes.

For either family, or any mixture, a word of length m ≥ 1 satisfies

    W x = W y    iff    x(sᵐ n) = y(sᵐ n) at fresh n.

Indeed the third projections cancel letter by letter at the updated
states by injectivity. Conversely the right side implies x ω = y ω
by substitution. This supplies every needed middle component by
intertwining, and the tuples reconstruct equality back to the
outer abstraction. The kernels strictly grow. At m compare
λz.(τᵐ z) K with λz.I. They differ there and agree at m+1.
No positive power of any letter of either lifted pair is constant,
as two different constant functions remain distinct at every depth.

Run `python3.12 -B experiments/route-c/dormant.py`. Two reducers
check the normal letters, blocks, an SKK stack example, state
headers and a literal link with stub programs. Finite maps test the
prefix implication and show why checking only the final state can
fail. Link diagrams test reuse of via keys. A separate enumeration checks
cycles against rotations for words up to length 12 and r = 0,…,4.
These controls do not
certify the self-referential program or the unbounded proof.
