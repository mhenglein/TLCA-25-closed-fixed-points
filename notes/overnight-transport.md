# Transport through the protected image

15 December 2026 · [#149 scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720110170) · [problem](../research/problem.md) · base `0bce7ac0a34582fe79228dca6294636984e4a061`

## Route before the tests

* Use the [reported power theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719849359) as an explicit premise. Check exact transport and also a decoder that waits for an unspecified positive number of steps. Test the identity, a split injection and a single protected answer.
* Replace a closed inverse by positive certificates with auxiliary witnesses. Permit a different operator at each query. Ask for just one successful query among the finite applications of each zero. Try to turn one bad argument per answer into infinitely many different actual solutions. Check that the operator is held fixed inside an individual certificate.
* If finite exhaustion blocks this, determine exactly what information an adaptive choice would have to carry. Test whether powers can carry it, using unsolvable inputs with identical head observations. Count the range of the proposed recovery separately from both full fixed sets. No Lean or paper work.

## 1. What would count as recovery?

**Result.** Exact transport fails for a finite fixed set of size greater than one. Even a closed reader succeeding only occasionally cannot return two protected answers. These conclusions use the reported power theorem. For a weaker return by proof search there is a sharp distinction.

* With **one operator**, disjoint possible answers at two encoded inputs and the coverage test below suffice to compute infinitely many different F-solutions. This requires no inverse. In fact existence of this kind of return is equivalent to a computable infinite sequence of distinct solutions.
* With **an operator chosen at each query**, disjointness separately at each operator can fail to give even four answers. In the model below, coverage with a finite output set is possible **iff F already has a third fixed class**. It requires one answer whose occurrence on the two inputs, as a function of the power used, can encode every disjoint pair of enumerable sets. This condition is sharp.
* It suffices to limit the successful operators at **one** input, even with no uniform bound elsewhere. Under a finite fixed count, any algorithm choosing successful powers would have to use infinitely many powers on different spellings of **each** class.
* Section 4 gives a local test at independent inputs. It allows unrelated derivations at the two anchors, even with separately chosen recodings. It can rule out recovery without computing any classifier of solutions.

These are ordinary arguments. They leave [Q001](../research/questions/Q001.md) open. In particular the converse construction with three outputs requires three solutions and gives no upper bound on the entire fixed set.

Write = for pure β on finite terms. All parameters and points are closed unless marked free. Write S(F) for the closed fixed classes. Fix a ≠ b in S(F). The first problem is to return actual members of S(F), including when every available representative is unsolvable. No judgment in an enlarged theory will count as fixedness.

**Input from #149.** I checked the [reported statement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719849359) against [the draft at c1b308b, §§1 and 4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c1b308bfb068b2b8dfa24573346a62421f886312/notes/forcing-power.md). The original local SHA 393548f was unavailable from origin. I use the following ordinary result as a premise without independently certifying its construction.

First specify a finite protected set containing a,b. For a hypothesized finite S(F) we may protect S(F) itself. It suffices to protect a,b in most of the note, also if S(F) is infinite. There are a zero Z (no abstraction reduct) and a closed injection J on closed β-classes with

    Z(J x) = J x    for all x.

For A = J a, B = J b, call H admissible if both A and B have positive periods under H, possibly different. Every admissible closed H satisfies

    H z = Z^m z     with z free, for some m ≥ 0.                      (1)

The extra range assertion used only in §2 says that a closed n-ary operation taking two tuples of J-values to two different protected J-values is openly Z to some power applied to one argument. In this quantifier order H may depend on J. Nothing asserts that J can be chosen before the protected pairs. No effective enumeration of the unknown S(F) is required.

For every m the closed term Hₘ = λz.Z^m z is admissible. In particular H₁ is an explicit nonidentity choice. Every admissible H fixes the whole image by (1), hence has a countably infinite fixed set regardless of off-image solutions. We must still get back to F.

## 2. Exact and partial closed transport

If H(J x) = J(F x) for every x, then H fixes A,B. Equation (1) and injectivity imply F x = x everywhere. Conversely the latter condition suffices with H₁. For any already admissible H, agreement at just **one** non-solution is impossible. More precisely,

    H(J x) = J(F x)    iff    F x = x.

The same test against J(Fⁿ x) detects return at time n, which may be a proper period. Waiting an arbitrary positive time on the H side makes no difference. If S(F) is finite, both H and every positive iterate fix infinitely many spurious J-values. Pointwise reflection fails even if it permits finitely many exceptions.

**Occasional closed recovery.** For any one closed n-ary D, consider all F-fixed answers attained by

    F^r (D (J x₁) … (J xₙ)),     r ≥ 0.

At most one of the protected fixed classes occurs. Otherwise take the larger of the two successful times, keeping both answers since they are fixed. Postcompose this single operation by J. The range assertion gives a projection followed by Z^m. On every closed tuple its output is fixed by Z, since J is outermost. This would make Z^(m+1) I = Z^m I for I = λx.x. Cancel m applications of the zero. Indeed a common reduct of Z u and Z v compares the arguments by confluence since neither root can contract. Now Z I = I is impossible since Z I has no abstraction reduct. This also excludes reading both answers from two individually selected tuples with arbitrary failure everywhere else. Arity zero gives the same bound immediately. The [recovery search in the draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c1b308bfb068b2b8dfa24573346a62421f886312/notes/forcing-power.md#3-preventing-recovery) also excludes the reader directly once the times have been synchronized.

This covers fixed auxiliary parameters and any witnesses supplied by closed functions of the tuple. For instance, if a closed family of auxiliary fixed equations could be solved by **any** choice of a fixed point at each query and all choices gave the required different answers at A,B, substitute an ordinary fixed point combinator to obtain a forbidden D. Merely having some good witnesses does not authorize that substitution.

## 3. Returning by certificates

Let R(H,z,y) be computably enumerable (c.e.) on syntax and invariant under β in each argument. Write R_H(z) for its set of output classes. A success is required to include H admissible, H z = z and F y = y. These conditions can be appended by finite proof search. R can use witnesses, joins, several equations and arbitrary finite computations. It need not be single-valued. At each allowed H require

    a ∈ R_H(A),   b ∈ R_H(B),   R_H(A) ∩ R_H(B) = ∅.                 (2)

We use either one fixed admissible H or all admissible H. In the first case ignore other H completely. Put R∪(z) = ⋃_H R_H(z) over the allowed operators. The test is

    for every zero w there is a finite list of closed arguments d
    with R∪(J(w d)) nonempty.                                         (3)

Here w d means successive applications, with the empty list allowed. No algorithm choosing d or H is part of (3). It tests only J-values, with no demand for solutions outside the image.

**Waiting fact.** Suppose finitely many c.e. β-invariant predicates Pᵢ on raw terms are each missing some input tᵢ. Then some zero w has **every** finite application w d outside their union. Use [the A019 waiting-name construction](../research/approaches/A019.md#a-general-waiting-argument) with the [source assumptions recorded there](../sources/README.md#simultaneous-labels-and-retraction). A program with access to its designated closed syntax w searches for any Pᵢ(w d) and for an abstraction reduct of w. On the first event return the closed constant function ignoring |d| arguments and giving tᵢ. On the second event return Ω = (λx.x x)(λx.x x). Use one deterministic schedule. The totalizer and recursion theorem ensure that on a return w is β-equal to its returned term. The first event contradicts the chosen miss, the second confluence. Thus neither happens and w is a zero. This argument assumes nothing about what a divergent program denotes. The finite witnesses tᵢ need not be computable from the predicates.

In particular (3) actually implies full coverage of the image by taking the single predicate R∪(J x) ≠ ∅. With finitely many possible output classes, take instead the finitely many predicates y ∈ R∪(J x), one per attained class. At least one output c must occur for **every** x. This uses a finite set existentially in a contradiction argument. It supplies no procedure for listing it.

An important pitfall is to suppose an algorithm can take any successful certificate and name one raw input at whose J-value its answer fails for the same H. The same waiting program could then use that failed input on the first success, contradicting (3) even for infinite S(F). The next proof uses two independent positions.

## 4. One closed operator and a weaker local test

Assume first that R∪(A) and R∪(B) are disjoint. This follows from (2) at a single H. It also holds for varying H if the two answer sets depend only on its action on the J-image, by (1). There is a computable construction of a closed zero w for which

    column i consists of x = w eᵢ d for all finite argument lists d.

The eᵢ are closed selectors of slot i in a nested Church tuple, starting at zero. Take eᵢ s = π₁(π₂ⁱ s), with a finite tuple terminated in I. We obtain the following simultaneously.

1. No two different columns meet even after arbitrary, independently chosen numbers of F-iterations. Each column contains an injection of all closed classes via t ↦ w eᵢ t by zero cancellation.
2. The unions of R∪(J x) over x in the respective columns are pairwise disjoint. Each misses both R∪(A) and R∪(B). Hence with only k fixed classes at most k−2 columns have **any** successful return, even if the successes are found by unrelated means.
3. Infinitely many nonempty columns suffice for an effective infinite sequence of pairwise different F-solutions. Dovetail successful certificates, retaining one answer for each new integer column. Under (3) every column succeeds since w eᵢ is a zero.

**Construction.** Use the same waiting method. Watch for an abstraction reduct and return Ω on that event. Also watch for a finite derivation of a ≡ b under a single added equation w = t for any closed t. Here ≡ is the least equivalence on closed terms containing β and that equation and respecting application on both sides. Return t on such a hit. This is impossible, since w = t would then hold in β itself and the whole derivation would give a = b. Compare the [single-equation argument in A084](../research/approaches/A084.md#one-new-row).

To see what it protects, pick finitely many distinct columns and one x from each. Any desired closed values vᵢ can be imposed on those x under a single equation w = t. Take t = λe.e s with s a finite tuple containing at i the constant function ignoring the chosen |d| arguments and returning vᵢ. Fill gaps with I. This works even if the arguments or values use w. Thus a meeting in item 1 would identify a,b in this extension by assigning a on one side and b on the other, since F fixes both.

Add a third search for equal outputs as in item 2, including a meeting with an anchor output. For two columns, return the table t assigning a,b to the two chosen x's respectively. For a meeting with one anchor assign the other anchor's raw value at the chosen x. Now the imposed equalities hold **in β**. Invariance puts the same output in R∪(A) and R∪(B), impossible. All three searches use one fair schedule and none returns. This proves the assertions without ever testing inequality between prospective solutions.

The collision search also works if, given two success certificates with equal outputs, a computable rule supplies two raw values such that those procedures cannot both return that class there. This requires no identification of which procedure would fail. With this change only the pairwise separation in item 2 is automatic. To obtain avoidance of the two anchors one still needs the corresponding one-column tests.

**Converse for a single H.** Given a computable sequence of pairwise different F-solutions, discard a finite prefix to avoid a,b. This is an existence claim since only two indices could interfere. Call the remaining sequence yₙ and enumerate all closed syntax tₙ. Use H₁. Put the two anchor answers into R and add yₙ at J tₙ for every n, taking the β-closure throughout. No answer can occur at both anchors, by injectivity and distinctness. Every J x is covered. Thus the single-operator test is exactly as strong as finding a computable infinite sequence, even though no sequence is given to its forward implication. Mere infinitude does not supply this converse by enumeration. See [A112](../research/approaches/A112.md) for the distinction in a different setting.

**Local version without a return algorithm.** Run just the first two searches, choosing w from a,b before F,J,H or any proposed reader. At a column x ask for an actual F-fixed y with two derivations in separate extensions

    y ≡ a  [J x = J a],                  y ≡ b  [J x = J b].            (4)

Even the two J's can differ. One may also use the weaker raw premises x = a and x = b in place of the corresponding encoded ones, since these imply the encoded equations. A closed reader returning a,b at A,B and y at J x would suffice. The two derivations need not come from one reader or even the same list of intermediate terms.

Every y passing (4) differs from a,b. For example, if y = a, assign b at x and use the second derivation. Two successful y's from different columns cannot coincide, by assigning a,b simultaneously. In both cases the forbidden derivation under w = t results. Consequently (4) can succeed in at most k−2 columns under finite exhaustion. Infinitely many successful columns would suffice even with no rule selecting points, proofs or recodings. For a computable list of answers in that case, search instead for the two raw derivations and the fixedness proof. That c.e. test includes every success and still separates the columns.

The raw test really is weaker than insisting on one reader working through a protected J. For F = I take y = x everywhere. A reader of both protected values from their codes is excluded by §2. The auxiliary equations of (4) are used only for separation. Replacing the required β-proof of F y = y by a proof under those equations would invalidate the count.

## 5. Allowing a different H at each query

Assume (2) for each admissible H individually, and (3). Suppose the output set on the entire image, allowing every such H, is finite. This would follow from finite exhaustion of S(F). The following necessary condition is also sharp.

There is **one** attained F-fixed c other than a,b such that for every closed x,

    c ∈ R_{Hₘ}(J x)    for arbitrarily large m.                         (5)

Moreover the disjoint c.e. sets of natural numbers

    U = {m : c ∈ R_{Hₘ}(A)},             V = {m : c ∈ R_{Hₘ}(B)}         (6)

can encode every disjoint c.e. pair P,Q. There is a total computable strictly increasing f with

    i ∈ P  iff  f(i) ∈ U,             i ∈ Q  iff  f(i) ∈ V.              (7)

Thus even a procedure that always puts U and V on opposite sides of a decidable partition rules out this c. Indeed there are disjoint c.e. pairs admitting no such partition. For example let P consist of programs returning 0 on their own index and Q those returning 1 there. A total 0/1 program taking value 1 on P and 0 on Q contradicts itself at its own index.

**Proof of (5).** First, (1) gives a small but important qualification. An admissible H with an abstraction reduct equals Hₘ by reducing H z through that abstraction and abstracting the fresh variable back. If H is a zero, a reduct of H z retains the last variable as its entire argument. Comparison with Z^m z rules out m = 0 and m ≥ 2 because all spine applications with head Z persist. At m = 1 the left subterms must join, so H = Z. Hence we have only the displayed powers and possibly the separate unexpanded term Z. This argument never infers H = λz.H z for arbitrary H.

By §3 one attained c occurs throughout the image in the union. It cannot be a since that value is forbidden at B for every admissible H. Likewise it cannot be b. Fix a threshold N. The predicate c ∈ R_Z(J x) and each of the finitely many predicates for m < N miss at least one raw anchor by (2). Add the single c.e. predicate for existence of m ≥ N with c ∈ R_{Hₘ}(J x). Together they cover all x. The waiting fact implies that the last predicate holds everywhere.

**Proof of (7).** Construct f(i) successively. Hard-code the previous bound if any. Make a waiting name x on whose own syntax the program first searches for an m strictly beyond the bound with c ∈ R_{Hₘ}(J x). Fix the order of dovetailing. This search terminates by (5). Let f(i) be this very m, found externally by the same search. Then race the following four enumerable events, including any earlier signals.

| Event | Term returned for x |
| --- | --- |
| i enters P | a |
| i enters Q | b |
| m enters U | b |
| m enters V | a |

Give external signals priority on ties. Neither of the last two events can win. For example returning b on U would put m in V by the very certificate used to choose m. This contradicts disjointness. If i enters neither set, m therefore enters neither U nor V. The other cases follow by the actual return of a or b. This gives both directions, including the case where neither search after selection ever succeeds. The program computing f(i) never waits for the race.

**Consequences for a finite counterexample.** There is no such adaptive return with just two fixed classes. More generally finite output is impossible if the number of outputs permitted at A is computable from m for Hₘ. Indeed, for a fixed candidate c in (6), work on the finite attained set. Equality of promised outputs there is decidable nonuniformly by hard-coding representatives and searching for matching conversions. Enumerate distinct answers at A until the stated number is reached. This decides U, contradicting (7). This proof uses only a finite set in the impossibility argument. No extraction procedure is supplied with this list. If R_H(A) is always a singleton, there is an easier argument. That singleton must be a and no R_H(B) contains a. Section 4 gives a computable sequence directly.

### Finitely many powers at one input suffice

Here is a stronger positive test independent of any output bound. Under (1) every admissible H belongs to a computably recognizable list of distinct classes Z,H₀,H₁,… . Given an admissible term, find its index by parallel conversion searches. Distinct powers differ at I, and Z is a zero, unlike the abstractions.

Suppose a c.e. selection of successful certificates suffices for (3). It can discard any successes, even at the anchors. Suppose on **one** raw β-class x₀ this selection uses only finitely many operator classes. Then some single admissible H in the original relation covers the entire image. Hence there is a computable sequence of different F-solutions.

Indeed, saturate the selected input names by β and hard-code the finite index set at x₀, counted over all its spellings. The predicate that some selected success uses an index outside this set is c.e. and misses x₀. Adjoin one predicate per index in the set for a selected success there. These predicates together pass (3), so by the waiting fact one of the latter predicates is universal. Use (2) for that operator in the original relation. This adapts the [one-input cover argument](one-context.md#1-a-local-test-equivalent-to-both-laws) to operator classes, allowing even the extra unexpanded Z.

Consequently, if the output set on the image is finite and (2)–(3) hold, every computable procedure choosing successes on all written raw inputs must use infinitely many exponents on spellings of **each** class. Its graph followed by β-saturation is such a selection. The same holds for procedures on arbitrary written representatives of J-values by taking the preimage under J. Thus choosing by syntax alone can matter even with one fixed F and a finite exhaustive set. The example below realizes exactly this behavior.

## 6. Sharpness and the information in a power

Conversely, suppose F has a third fixed class c. Take any disjoint c.e. sets U,V for which a computable g on the codes of all closed terms tₙ satisfies

    tₙ = a  implies  g(n) ∈ U,          tₙ = b  implies  g(n) ∈ V.       (8)

For instance take g(n) = n and the two β-classes on syntax. No test for a nonmember is used. Condition (7) would also give (8).

Use H only through the probe H I, in addition to the basic success checks of §3. Recognize m by H I = Z^m I. These values are pairwise distinct by zero cancellation and the fact that I is an abstraction. Search suffices. Give a at A and b at B for every admissible H. Give c at z exactly when the probe yields m and one of the following holds.

* z = J tₙ for some n with g(n) = m.
* z = A and m ∈ U.
* z = B and m ∈ V.

The predicate is c.e. and β-invariant. The possible extra answer occurs at A exactly on U and at B exactly on V for Hₘ, by injectivity and (8). This also works at the unexpanded Z with m = 1. Hence (2) holds separately for every H. Every input J tₙ gets c with H_{g(n)}, proving (3). The only returned classes are a,b,c, all genuinely attained. For g = identity with U,V exactly the two β-classes on syntax, the last two clauses are redundant. Each power then allows returns on at most three input classes. Nevertheless their union covers the entire J-image.

Even requiring an extra β-equation to verify the relation does not fix this. Apply [A105 §2](joint-images.md#2-one-exceptional-equivalence-class) to the β-saturation of Church triples of accepted H,z,y. Projection recovers all three components, so the one equation obtained there verifies exactly the relation on triples. It does not select an answer or turn a conjunction into a single fixed-point equation.

Thus if a third solution exists, an adaptively chosen power can carry the written input index on a probe outside the forced image. Indeed I is outside since Z I ≠ I. On the image all those operators act identically. The example would work even under a hypothetical finite count k ≥ 3. It provides no F with that count. For the necessity direction, if the power assertion is unavailable, Sections 5–6 still apply with the allowed family restricted to Hₘ. For this version all that is needed of J,Z is injectivity, the zero property and Z(J x) = J x.

## 7. Controls, evidence and open step

* **Identity.** With F = I the single-operator return R(z,y) given by z = J y covers everything required and separates the two anchors. Inverse search on a promised name works by enumerating syntax and joins. It does not give a closed inverse. For general F, adding F y = y to this same return makes its raw domain exactly S(F). Merely taking H = I gives nothing further.
* **One fixed class.** With F constant a, H constant A satisfies H(J x) = J(F x) everywhere. There is no second anchor. **Split copy.** If E x = λk.k x and D z = z I, then H z = E(F(D z)) transports exactly. Its entire fixed set is E(S(F)) since every output has this form with some payload and D(E x) = x. This includes all inputs outside the proposed copy in the upper-bound argument. With two protected answers such an inverse for J would contradict §2.
* **Same head observations.** Use F = I and a = Ω, b = Ω I, c = Ω K, with K = λx y.x. These three distinct terms have only themselves as reducts and no abstraction reduct. In the test take Z = Ω and use J x = D D x with D = λd t.Ω(d d t). Unfolding twice gives J x = Ω(J x). This control needs no power assertion. To check injectivity, every reduct of D D x has a finite prefix of outer Ω applications followed by L u, where x reduces to u and L is D D or an abstraction. Indeed D has only self-steps. Contracting D D exposes λt.Ω(D D t). Before the next application contracts its body may take further steps. More explicitly the possible heads L are generated by D D and λt.Ω(L′ t), where L′ is another such closed head, allowing extra Ω layers around L′ t. This grammar is preserved since t is a variable and all Ω steps are self-steps. Substitution preserves that pattern, with the supplied argument in the final position. No terminal L can literally be Ω. In a common reduct of D D x and D D y strip the identical maximal prefixes and compare the last arguments. Confluence now gives x = y. For this F, S(F) is countably infinite even though §6 returns precisely three classes.
* **Finite checks.** [Control script](../experiments/overnight-transport/check.py) at [ce26445](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/ce264452bb0611c1d832520623c5264830877fb2) uses [E001's two contraction implementations](../experiments/fixed-descent/control.py). Run `python3.12 -B experiments/overnight-transport/check.py` at the repository root. Python 3.12.5, deterministic, 64-step limit on each requested head path. All 1,611 contractions agreed under de Bruijn substitution and named replay. The checks include 64 joins on eight input spellings and powers 0–7, eight different rigid probes, five split and singleton cases and 54 ordered two-column assignments. The finite table for §6 uses five raw classes and three answers. Each row separates the anchors. The union shares c. Only specified paths and finite tables were tested. A path miss is UNKNOWN. The script does not simulate the recursion theorem, test a general classifier or verify (1).

**Next decisive step.** Obtain hits on infinitely many of the columns in (4) from the original fixed equations, with actual F-fixed outputs. Even the raw version would suffice. The power theorem provides only the encoded fixedness. No step above produces those hits for arbitrary F. The adaptive three-answer example shows why positive verification and separate anchor consistency at every power cannot fill that gap alone.
