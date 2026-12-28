# Two commands in one list

28 December 2026 · [S28 scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8144678716) · [Lean checks](Compass.md) · [Problem](../../research/problem.md)

## Result and limit

Use pure β on all closed untyped terms. A single pair of outputs A,B of the same list controls two commands of a closed binary operator Q. We can prescribe any effective rule assigning the first command's fixedness **proofs** to one of the outputs. The assignments are part of the list program. A wrong assignment may force the outputs themselves to agree.

| Input u to Q | All fixed classes of Q u |
| --- | --- |
| A | {A,B} |
| B | {B} |
| Any other closed class | Countably infinitely many |

These are set equalities, including the case A = B. Every row is injective. For arbitrary closed u,v,s,t we get the exact law

    Q u v = Q s t   iff   v = t and
                           (u = s or (v = B and u,s both belong to {A,B})).        (1)

Thus the only possible loss of joint injectivity is exactly the coincidence of the two calls (A,B), (B,B) at B. They are genuinely different inputs precisely in the case we want.

If A ≠ B, [C027](../../research/claims/C027.md) now gives **every** positive finite number of closed fixed classes. If A = B the very same chain construction gives one for each length. We have no proof of A ≠ B for a schedule meeting all the requirements. This is a reduction to a concrete separation test, with no auxiliary tester assumed. It does not assert that separating this particular installation is necessary for [Q001](../../research/questions/Q001.md).

## Installation

Use [C021](../../research/claims/C021.md) and its literal one-binder output J. Let ⟨x,y⟩ be λh.h x y. Use distinct normal tags e₀,e₁,e₂, namely the witnesses in [the representation](../../formal/FrontierResearch/RepresentedActions/Tags.lean). Write

    a = ⟨e₀,e₀⟩          b = ⟨e₁,e₀⟩         r(u,v) = ⟨⟨u,v⟩,e₂⟩
    A = J(a)              B = J(b)             Q u v = J(r(u,v)).

The last line uses the closed two-argument abstraction of the classifier application. The two values A and B here are **list abstractions**, different notation from the readers of [E28](../codes28/wait.md). No Church projection is being applied to the output of J.

Emit the following three permanent links first, in this order.

    r(A,A) — a        r(A,B) — b        r(B,B) — b

At all subsequent levels check finite records. Enumerate both commands and every proposed closed text v with a finite β proof Q u v = v for the corresponding command u. Each valid record for A gives a link r(A,v) to a or b by a total computable rule on that record. Every valid record for B gives a link r(B,v) to b. Failed syntax or proof checks give b — b. Records are verified against the **actual** operator. The rule need not know which other spellings will occur. Repetitions are permitted. A proposed link may also be omitted if a finite proof has already been found that its two entries are equal to those of a permanent link, respectively. That existing level witnesses the same link modulo β.

Here is one way to implement the recursion. Fix computable encodings of de Bruijn syntax and lists of contractions with directions and positions. Every invalid address decodes to a dummy trial. Encode both endpoints by even and odd naturals. Use successor twice for the level update and once for the partner, with initial zero. At a proposed numerical program index e write the list whose decoder runs e at the endpoint address and interprets the returned closed syntax. From this finite text write A, B and Q. The program at e is required to perform the above finite checks on those very texts and return the desired syntax, without normalizing the returned expression. This is an effective scheme by [numerical self-reference](../../research/approaches/A019.md#a-general-waiting-argument) and the [closed syntax evaluator](../resolution/common-output.md#1-a-single-term). Each record check terminates. A proof of fixedness may use expansions. One can equivalently enumerate joins by confluence. Evidence of non-conversion is never an input. For assertions up to (1), conversion of each endpoint program to its designated term suffices. Section 5 uses a more specific printer.

## Proof of all claims about the rows

1. **Both inclusions.** Link realization at the permanent levels gives Q A A = A, Q A B = B and Q B B = B. Conversely if Q A v = v then some finite proof occurs. Its link, or a permanent level covering it, gives v = Q A v in {A,B}. Likewise Q B v = v implies v = B. The argument does not assume the computed assignments agree on different proofs.
2. **Every input.** The tag r(u,v) can be equal to a listed endpoint only if u is A or B and Q u v = v. Indeed r is disjoint from all data tags, the two projections recover its arguments, and all listed calls are fixed by their certificates or step 1. In a C021 path two r packets either agree by β or both meet listed endpoints. This follows by following the first and last non-β edges of the path. In the first case both arguments agree. In the second, equality of the two outputs gives v = t, since each output equals its own last argument. If u and s differ, one must equal B, giving v = B by step 1. This proves necessity in (1). Congruence and the two permanent calls returning B give sufficiency. No count is inferred from cancellation alone.
3. **All other commands.** When u lies outside {A,B}, no r(u,v) meets a print, for any v. In the literal template for v ↦ J(r(u,v)) put the hole under the pair constructors and leave u fixed. A common reduct on two distinct inputs must give a smaller join of the old inputs. In fact the first edge leaving the original packet in the chain from C021 cannot lead to a print. Thus it meets the other packet at a smaller term. Strip the two pairs and keep the last component. Apply [the tagged state argument](../../formal/FrontierResearch/Shorten.lean) to obtain the countably many inequivalent fixed points. The direct application of Q gives the same fixedness equations by β. See *others* in [the checked input](Compass.md).
4. **Counting all lengths.** For a length n and initial command A, use the [C027 chain](../../formal/FrontierResearch/Spectrum.lean) with each head determining the next command. If the outputs differ, the words consist of some number of A entries followed by B entries, giving n+1 different terms including the case n = 0. If they agree, the B-row calculation leaves only the all-B word, ending at I. These counts apply to the entire solution set for the chain. Off-command rows of Q itself never enter such a chain.

## 5. A smaller witness for a mistaken assignment

For this test make the only positive A assignment the permanent r(A,A). A command-A trial can be withheld on finding a finite proof v = A. Otherwise it must be assigned to B. The proof v = A, when found, supplies the permanent link covering that request. For example fix a total finite budget on each record and test only conversions to A with proof text of at most that many bits. The budget and the assignment procedure are part of the installed syntax. This example does **not** come with a proof of separation.

Use the [literal dispatch](../../formal/FrontierResearch/LiteralReturn/Dispatch.lean) of [A115](../represented-actions.md#1-the-representation). The branch decisions are numerical. Put a, b and the exact expressions r(A,A), r(A,B), r(B,B) in the respective branch bodies. At an extra call leave the second argument as an expression v′ decoding v at the address. It only has to convert to v. The first argument must still be the literal A or B. Use the list generator itself as parameter to the nested matrix, as in A115. More explicitly take the enumerator Θ(λe t.(select t) U₀ … U₁₅ t), with Θ the fixed unroller of Stages. Each U is a lambda ignoring the final address and returning one of these branch bodies. Use the earlier occurrence of t for the decoder inside the body. The selector on fresh variables returns one of them by β. Unneeded branches repeat the filler. For self-reference put the numerical index of the trial algorithm in this selector and in the payload decoder. The trial algorithm can thus spell the whole installation for any proposed index, and the recursion theorem supplies the matching one. Invalid trials use the filler. The decoding of v uses the candidate field, without needing to evaluate Q v or the admission decision. No selector needs to compute with free branch variables except to pick one of them.

Color the literal source a and the two programs of the first link true. Color b and all other programs false. This is consistent as an assignment to literal syntax. Programs end in arguments with distinct Church numeral values and are applications, whereas a and b are different abstractions. At each level both colors agree. Let D be the set of actual payload expressions v′ at additional command-A calls which go to B. In particular every v′ in D is β-equal to B, by fixedness and the printed link. No equality to a guessed underlying reader is assumed.

**Claim.** Every common reduct R of A and B gives a v′ in D with a common reduct of A and v′ strictly smaller in node count than R.

Extract the C021 chain between a and b. Color must change on a join edge. Two unexposed programs meeting would have the same last address. A pending application cannot meet a literal pair abstraction. The exposed data tags are disjoint from the calls, and a cannot meet b. Thus the special call r(A,A) must face a call with the other color. In r(A,B) or r(B,v′) this gives a strictly smaller common reduct of A and B by projection of the literal pair join. Recurse on that reduct. The only other case is r(A,v′) for an extra call. Its second input gives the desired smaller witness. The [Lean proof](Compass.md) includes the case of arbitrary work below the head. No use is made of an estimate for the cost of transitivity.

Consequently merger is equivalent to at least one such v′ converting to A. This is an effective search for **failure**, not a decision procedure for safety. A bound on the size of the found common reduct in terms of just the submitted proof has not been established. A search on v alone also cannot use the size bound for v′ without justification. It would be sufficient to rule out the smaller witness at a minimum merger, for example by turning each such witness into a join of A and B of at most its own size. The latter condition in *sufficient* is vacuous under separation and impossible under merger. It is included to expose the direction and the missing hypothesis. The [size obstruction](../../research/approaches/A027.md#4-what-happens-at-an-upward-turn) precludes taking a generic β conversion from v′ to B as such a proof.

## Checks and boundaries

[Compass](Compass.md) checks the conditional theorems with the actual β calculus. Menu asks for coverage of requests, three real links and actual fixedness for all other exposed calls. It does not postulate disjoint answers, the kernel or an exhaustive count. Tape is a separate, stronger printing requirement for measuring an actual join. It has no separation or fixedness assumption. The ordinary program argument supplies the intended contracts. We have not formalized the self-referential compiler.

[Review and counterexamples](../../reviews/descent28/README.md). An always-B policy for the first row merges the answers by applying it to the certified input A. Assigning opposite labels to two spellings of a single self-application also forces merger. These are controls on assignment policies. Neither decides the result for a policy that withholds entries after a finite comparison.

The next test is whether a single computable rule can exclude every mistaken A assignment to B. This is the same fixedness problem at one specified command with a literal smaller witness. It bypasses the [additional off-key tester](../resolution/retained-key.md#trials-and-coverage) for the conditional implication to all counts. A proof about that other list cannot be substituted here.
