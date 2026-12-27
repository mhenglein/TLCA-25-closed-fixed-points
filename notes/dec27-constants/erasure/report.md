# Which changes to constants can a multiplication tolerate?

C0 private ordinary proof, 27 December 2026. Base 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8121157976). All terms finite untyped, up to beta alone. All operators used on tuples have closed term programs. A zero input below means a closed term with no abstraction reduct. A monoid zero z is called an absorber. There is no assumption identifying these notions.

## 1. The test in concrete terms

Write Kt = λb.t, so the state b is ignored. Let M be the image on closed classes of a retraction R. Suppose its members are abstractions and the product is actual composition at a free input b. Suppose it contains a nonconstant idempotent. Nonconstant means that on free b it has no reduct without b. The product need only be closed on M. The retraction laws need only hold on closed terms.

* If the idempotents of M are finite, **no** nonempty product of R(Ki) at independently chosen zero inputs i can be a constant function. More generally, each factor can be the value at such inputs K i of a different closed multivariable program with values in M which restricts on the diagonal of M to any specified **positive power**. One exception forces a closed injection of all closed beta classes into the idempotents. Section 3 gives the proof. A single high power could also count torsion.
* Suppose M is now a monoid with identity e, constant absorber z=Kc distinct from e and **exactly those two idempotents**. For a closed program W with values in M replace any number of its arguments by K i at independent zero inputs, and any number of others by plain zero inputs. If this gives z, then W cannot take a unit value **even once** when the first positions are supplied with arbitrary members of M and the others with arbitrary closed terms. Extra parameters held fixed are allowed. There is a larger choice of admissible first arguments in §4. In particular the prohibited value at the bad input is still z if the only good test is W(e,…,e)=e, with no law at any other point. The output c may supply arbitrarily many binders.
* For this second assertion there is also a test for an arbitrary closed multiplication, with observations instead of actual elements. No openness of its laws at a free input is required. The hypothesis on the observations matters. See §§4–6.

No restriction on serializing these programs into a single closed term is needed. Application, abstraction, duplication and composition of the displayed arguments suffice. This tests the finite-joins strategy for the full count. No dichotomy for arbitrary operators follows.

## 2. A one-input rule for simultaneous equations

Use row equations B with a single state b in each row, and literal state abstractions as outputs. Assume that **at just one tuple of inputs K i_j** with i_j closed zeros, the outputs are all constant abstractions. The i_j need not be distinct. If a fixed tuple has a nonconstant component, there is a closed beta injection of all closed classes into the fixed tuples.

Indeed, remove the outer lambda of each output and substitute the K i_j. There is a reduction losing the free b, by confluence with a constant abstraction. Mark only the inserted i_j, leaving the K binders ordinary. No such mark can supply a lambda to an exterior contraction. Skip internal steps and replay with independent variables for the i_j. No b reappears. This proves the **open** premise B(K a)=K G(a) at a vector of distinct free names, by collecting the bodies. Use [Erasing arguments §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#3-simultaneous-equations-with-arguments) with no retained arguments. An independent open power would make every fixed tuple independent. The other alternative is the stated injection. This use of that result is for the original simultaneous system, not an iterate. All systems can be packed with selectors by beta reduction.

The hypothesis cannot be weakened merely by taking a fixed arbitrary input which happens to be constant. An arbitrary payload can supply further lambdas. The test deliberately uses the K binders outside the zero marks. The Lean lemma OneState.oneState uses Option A with none for b and some i for the parameter variables and pulls a full reduction back through independent fillings. The construction of the injection from the open premise is the cited ordinary argument.

## 3. Long products without counting torsion

In any semigroup and for n≥3 the entire solution set of

    x = x^n y^(n-2)          y = x^n y^n

is the set of equal pairs of idempotents. Indeed y=x y². A block x y² can therefore be replaced by y. The first equation reduces to x=x³y. Multiplying it on the right by y gives xy=x²y. Thus x=x³y=x²y=xy. Then y=xy²=x and the claim follows. Conversely substitute an equal pair of idempotents. There is no cancellation or permutation of factors.

Take any single program D of k inputs into M with D(x,…,x)=x^d for d≥1 on M. Any nonempty product in §1 qualifies by using separate input positions, summing degrees and multiplying in the specified order. Suppose D(K i₁,…,K iₖ) is constant. Use k aliases X₁,…,Xₖ of one unknown and a further Y. Set a=R X₁, b=R Y, w=D(X₁,…,Xₖ), and issue the rows

    A = w a³ b^(d+1)          X'_j = A for every j          Y' = A b².

Products here and in the two-variable identity associate freely. Write the last composition explicitly as an abstraction on a fresh state. All powers are positive, so no identity of M is needed. At any fixed tuple all rows are in M, all aliases equal x=a and Y=y=b. The equations become the two above with n=d+3. Conversely every idempotent gives exactly one such tuple.

At the chosen K i_j and Y=KΩ, Ω=(λx.x x)(λx.x x), all outputs are constant since w is a constant on the left. Section 2 applies, since the nonconstant idempotent gives a fixed tuple. Reading its first component is injective on the whole fixed set, as all coordinates agree, so the infinite family is an injection into the actual idempotents. The same proof works with D only M-valued after an extra outer R provided the prescribed bad output was already in M. It is not enough for a raw constant outside M to occur before that extra R.

## 4. Testing at only one unit

Let M be any monoid on a closed retract, with a closed product, e≠z the identity and absorber and its only idempotents. No representation by composition is needed in this section. Write products by juxtaposition. Take a nonempty finite vector H(m) of programs with literal outer state abstractions. H(e) must have a nonconstant coordinate. Suppose W on such vectors takes values in M on **all** closed inputs and W(H(e)) has a two-sided inverse v in M.

For every vector of closed zero inputs i and every closed zero input j, there must be a nonconstant coordinate in

    H(W(K i) R(j)).                                                   (1)

Here K is componentwise, and every expression is a closed beta class. In particular, if H(z) has all coordinates constant, W(K i) cannot be z. This last assertion does not depend on which retraction onto M is used.

To prove (1), use the equations on X (the vector) and a single extra row Y, with I=λd.d,

    w = W(X)         y = R(Y I)
    X' = H(w y)      Y' = K(y w y).

At a fixed tuple, y=y w y, by the retraction. Both w y and y w are idempotents. If either is z, y=z. Otherwise both are e, so x=H(e) for the value x of the X rows and y must equal v. Conversely the following are both fixed, and different because v cannot be z.

    (H(z), K z)       (H(e), K v).

These are all the answers, also for arbitrary initial terms without a head normal form. If (1) had only constant coordinates, the test in §2 would succeed at X=K i and Y=K j. The second fixed tuple has a nonconstant row. An injection into a two-element set is impossible. The algebra of these equations and this last inference, with the omission alternative as an explicit premise, are checked in Test.lean. Calling the algebraic result alone a proof about lambda calculations would omit the essential step.

Here are two ways to apply this result.

1. For a general multiplication put H₀(m)=λb.p(m,R b), with p the product. H₀(e) needs b since it gives e and z on those two inputs. Formula (1) therefore always applies. To infer a prohibition of z this way one also needs H₀(z) to be constant **at a free b**. Closed absorption only gives equality at all closed b. A join at b=Ω might keep residual Ω's inside a reduct of z. There is no omega rule in this argument. In the zero-restoration test of §2 the external state name stays free, which avoids this problem.
2. In the case of actual composition of abstractions and z=Kc, use H₀(m)=λb.m b. Its two requirements are immediate, with e nonconstant since a constant left identity would make M a singleton. For each of the first arguments of W choose **any** observation H_i(m) with H_i(e) the desired argument and H_i(z) a constant abstraction. This includes every g in M by H_i(m)=m g. It also includes arbitrary abstractions g with e g=g or g e=g, using respectively m g or g m. This use of composition outside M is literal lambda composition. For any plain slot with a desired closed argument t use the row constantly K t and have W read that slot by application to I. At a K j test this produces j. Include H₀ as a dummy coordinate if necessary. Thus if W has even one unit value on the specified arguments, the z output in §1 is impossible.

## 5. Locating actual obstructions

Take the composition case of §4. The following consequences concern positions where the hypotheses are met, not formal inverses or abstract products without closed implementations.

* No nonempty product of permitted values in §1 (second bullet) can be z. Multiply their programs using separate arguments. The outputs at their good arguments multiply to a unit. The same proof allows any closed map of the product tuple into M giving a unit at the good tuple. The order of factors is arbitrary.
* In particular put S(t)=R(K t). Then S(c)=z and S(i)≠z for every zero input i by taking W=R. There is more than pointwise nonconstancy. No product of the S(i) at zero inputs can equal z, and none of these products can be a constant function. A constant element m of M satisfies m z=m, hence m=z.
* At every closed zero i, e i≠c. Use W(X)=R(e X), with e X here the **composition**, so W(e)=e and W(K i)=R(K(e i)), where e i inside K is application. More generally if L is any closed function with L composed with e equal to e, then L applied to i cannot be c, by the same test. In particular a candidate with e sending all closed inputs to one value is excluded, even when e is nonconstant at a free state. This rules out that behaviour in a composition retract with just the stated two idempotents. It makes no claim that the square example of Erasure counts is such a retract.
* For every d with S(d)=z the context R(K d) b loses the free b while R(K Ω) b needs it. Thus d must differ from a zero input under contextual tests for loss. The argument does not infer nonconstancy of R(K d) at arbitrary d. Indeed d=c gives the opposite.

The same assertions in this section apply to the minimal nonzero corner of a composition retract with a constant absorber and finitely many idempotents above one. Take the retraction x ↦ e R(x) e for that corner, replacing R throughout. See [Finite joins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count). In fact if such a monoid contains **any** constant abstraction, it must be the absorber because it absorbs everything on the right, and the two-sided absorber exists by that result.

## 6. An infinite test inside the actual values S(i)

Stay in a two-idempotent corner with constant absorber. It is not enough to find many elements elsewhere in M. There is a computable sequence of closed zeros i_j such that the s_j=S(i_j) have the following properties. Words allow repetitions and the empty word with value e.

* If the value of u divides the value of w on two sides (w=a u b in M), every letter of u occurs in w.
* Equal word values have equal lengths. In particular powers of any nonempty word give infinitely many distinct values, all nonzero nonunits (for positive powers). In the commutative case divisibility also forces the divisor to have no greater length. There is no claim of freeness or of noncommutative length monotonicity under divisibility.

Here is the waiting argument with its return values specified. First choose a zero i_* with s_*=S(i_*) not a unit. A closed wait at its own text searches for a two-sided inverse in M of its S-value. The inverse can be sought among R(t), enumerating finite beta proofs. On success it returns c, changing the same S-value to z, impossible. On failure it has no abstraction reduct. Thus the wait is a zero, its S-value is nonzero and by §5 no positive power is z. No two powers can agree. If s^r=s^q with r<q, a sufficiently large positive multiple of q−r gives an idempotent power. This cannot be z or e, since a power equal to e gives a two-sided inverse. This also covers a repeat with the empty power.

Now have all i_j search a common enumeration for any violation of the support or length assertions. Search at the actual texts of the i_j. For a support violation choose a letter missing from w, return c at that one and i_* at every other index. The divisor would become z and the target a power of s_* (including e), impossible. For an equality with different lengths return i_* at every index, contradicting nonrepetition. In the commutative case include a search for a longer product dividing a shorter one. The same all-i_* response would give s_*^r=s_*^(r+1) a for some a. For r=0 this makes s_* a unit. Otherwise iterate r times and use commutation to get the idempotent s_*^r a^r, nonzero since multiplying by s_*^r recovers s_*^r. It cannot be e without making s_* a unit.

These are uniform numerical searches. For clarity, write the one-index wait with a parameter j and the text-producing function of an index for the bounded search. Use the ordinary recursion theorem on that index just as for [Erasing arguments §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection). Each stage tests the common enumeration through its current finite bound, retaining the first event with deterministic tie breaking. Only on success does j affect the reply. The definition of the texts uses no outcomes of the searches. On no event weak head evaluation continues through all stages, so there is no abstraction reduct by weak head normalization. On an event every i_j is beta equal to the specified response. Thus the same finite equalities hold after the replies, even if witnesses mention wait texts. Every event is impossible. A unit-valued nonempty word would divide the empty word, already excluded.

The support conclusion does not use commutativity. The earlier order and divisibility constructions in Finite joins §4 concern unrestricted elements. The extra restriction here is membership in the actual set of returns at K i.

## 7. Checks and limits

The ordinary proofs above use the cited omission result and the standard numerical waiting construction. Test.lean checks the pullback of a name loss on actual lambda syntax, the two word implications for arbitrary associative operations and the two-answer algebra, including the contradiction from a supplied omission alternative. In the word calculations shell recursively inserts one extra x before and one extra y after the previous product. The equations use the base x³y. Contiguity lets a whole product occur at the left. In the inverse calculation the X type packages the vector, and y is already in M. The wrapper K around that last row and the lambda omission implication are justified in prose. The Lean file does not formalize the full conclusion or the numerical waits. Control tables.py evaluates actual powers for n=3 to 9 and all H,W through an independent three-element observation set. All labelled semigroups of orders 1 to 3 appear, 122 in total, 854 power cases and 8,892 observation cases. This is a finite control only.

Run with Python 3.12.5 and the supplied private stdin wrapper for Lean 4.33.1 with warnings as errors. No tracked writes. Closest earlier comparators are Common factors §4 (an input giving a zero at a free state), Erasing arguments §6 (an actual constant with a zero payload), and the algebra of Finite joins §2. None of these alone gives the product or one-unit test above. The unresolved step is to force an actual prohibited return in every proposed example. In particular an arbitrary closed constant payload need not behave like a zero input under application. The fixed count for an arbitrary closed operator is still open.
