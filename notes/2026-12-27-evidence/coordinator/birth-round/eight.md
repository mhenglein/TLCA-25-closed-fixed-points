# Eight disjoint sets of payments in the written input

S26-2040/C0 on #150, 27 December 2026, claim 8110503797. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Uses the residual and protected-site assumptions of #150/8110313412 and the moving cuts of #150/8110099513. See statement.md for the two claims and the negative control. This proof is conditional on those ordinary assumptions. It does not certify the installation or change v2.

## 1. How to read an earlier time

Give each node in the original term a distinct single-letter word. For a redex with application word a, binder word w and occurrence word v, the result prefix is a R[w] and the substitution prefix is v A[w]. The result prefix comes first if both apply. In this note H counts only the maximum number of brackets *enclosing a letter*. Thus H(u R[v] w) is the maximum of H(u), H(v)+1 and H(w), and likewise for A. This differs from a depth which counts subsequent siblings too. There is no bound here on the width of a word.

A parallel round increases the global maximum of H by at most one. Develop selected children first without changing the binder label of any selected parent. Lifting cannot change H. Substitution and the result prefix at a selected redex enclose only its pre-round binder in a new bracket. The other words are concatenated without adding layers around them, even on a shared root. Thus in written round t, numbered from 1, every selected binder has H ≤ t−1. Clock.lean proves this for de Bruijn syntax.

All rectangles below use the ordinary commuting word rules of notes/resolution/ordered-histories.md. They do not use a calendar in the commuting calculus. Here is why the *particular place in a written word* which pays a projected event dates it unambiguously.

* Work with an exact written selection in one round which gives the relevant projected copy, using the cut just before that round and the actual remaining comparison path from that cut. Mark one letter at top level in that operator lambda's word, changing only a bit, without changing its identity or H. Such a letter exists. Follow the marked rectangle then the rest of the comparison. A surviving selected copy has the marked word unchanged on its lambda. Substitution outside it cannot pass between application and binder. If the event makes an R or A used at a specified place in the projected word, that bracket has a marked letter directly in its contents.
* On the written side immediately after that round every copy of the marked letter is directly inside one of the R or A brackets emitted by that single selection. No step splits or opens a bracket. Thus if the indicated bracket is at a position inside a whole R carried by a written host, its position in that host comes from the chosen written round. This holds as well for a bracket nested several layers down. A bracket already inside a carried R cannot have been inserted by the final comparison out of the written endpoint.
* One mark experiment at a time suffices. For precision, give each bracket position in every written word an auxiliary birth time by logging when it is created, copying the entire annotated word on transfer. This is bookkeeping on D only. The previous paragraph identifies a position in this fixed log in each marking experiment. The distinguished outer R itself has a host by the same argument with its operator marked. If several indistinguishable copies can pay it, fix one actual transfer. Changing a letter bit changes none of the maps from positions to positions. Equal strings at different places alone give no identification.

A chosen occurrence of an R at the top level of the projected root comes from a top-level R in the host, whose whole word occurs there as an interval. If two payments have the same written node, we can read that single word on each of the two presentations. In particular any rule picking a unique position in this interval picks that position in both.

## 2. A calculation on the literal halves

Start a reading at cut a, 0 ≤ a ≤ 7, and retain the original words. Write e_n,b_n for the two binder words at the n-th old B B opening. Subscripts count starts at this reading, beginning at 1. Only a paid transition n to n+1 needs the intervening supplies. Let W be the word on the outer body application of the original right B. The four applications of x to M, then to x, then D, then I in that right body have words a₁,a₂,a₃,a₄, in that order. Write f for its first x word, y for its second x word, z for the left s in the unguarded s s, and J,R₀,S for the binder words of j,r,s in D. These are all *interior* words. The closed normal right B is carried unchanged inside. From n=2 both halves have precisely this interior. The root binder alone gets prefixes. Denote the n-th left half's corresponding words by f',y',a₁' and its M binder and body words by I₀,L₀,D₀,V. They may change after n=1.

Here are the exact operator words for the seven intervening supplies and the next start. Square brackets stand for a single bracket enclosing the whole displayed word.

    o = f' A[e_n] b_n                     B M
    i = f A[o] I₀                         first selector supply
    l = a₁ R[i] L₀
    d = a₂ R[l] D₀
    j = a₃ R[d] V A[d] J
    r = a₄ R[j] R₀
    s = a₁' R[o] W R[r] S
    e_(n+1) = z A[s] y' A[e_n] b_n

Indeed after the first start the head is the inserted right B applied to the left M. After its supply the right body has M M M D I (M M), with M from the left. The applications a₁ through a₄ supply i,l,d,j. Its outer application supplies r after receiving a₁' R[o]. The second x in the original left body supplies s. Its value is inserted for the left s under the old pair. The identity guards and any work in discarded arguments do not affect these words. Carrying these sites through the old pair preserves them. In particular there is no use of a normal form for an arbitrary external list. At a paid root for n≥2 the word ends in R[e_n] W, which remains a suffix. The application at the body root is protected by the zero operator applied to the independent terminal. The old position is the closed child of a pair, including while its guard identities finish. This is the permanent-root argument of #150/8110313412. No prefix bound at the application is being assumed.

Every consecutive step in the displayed chain from e_n through e_(n+1) raises the lower bound on H by one, since a whole bracket encloses its predecessor. Hence H(e_n)≥8(n−1) even with stalls. For the first nine compulsory supplies the written round bound gives, in the same order, upper bounds a through a+8. For **all later cycles of that reading** we obtain

    H(f)≤9, H(a₁)≤10, H(a₂)≤11, H(a₃)≤12, H(a₄)≤13,
    H(W)≤14, H(S)≤14, H(z)≤15, H(e₂)≤15.

Only the first nine steps were timed. For example f is a prefix of the first i and z a prefix of the second opening's binder. We make no such assertion about the right half's second x or right s word.

## 3. Reading backwards without a bound on the other words

For a paid root with n≥3 the rightmost top-level R with contents of height at least 16 is R[e_n]. The host carrying it must make the very same choice by this test, since its trailing interval is in W. If a node serves twice, we therefore have the identical bracket position and the identical whole e_n for both readings.

Given e_(n+1) with n≥2 recover the exact position of the A[e_n] **in o**. The first top-level A with contents of H≥15 is A[s]. In s pick the R with largest content height. It is R[r]. The competing R[o] has smaller height since r uses o through the supplies. The other top-level R's in a₁', W or S have contents of height at most 13, since a₁'=a₁ and n≥2. The height of r is at least 14.

Inside r choose the first R with content height ≥13 to get j. Inside j choose the first R at ≥12 to get d. Inside d and l do this at ≥11 and ≥10 respectively, yielding l and i. In i the first A at ≥9 gives o, and the entire prefix before it is f. These rules follow from the five prefix bounds above and the lower bounds from e_n. Now f'=f. Skip the length of precisely that prefix in o. The next bracket is A[e_n], regardless of the size or contents of b_n. The two copies of f have the same unmarked word. Only its length, counted at top level, is needed. There is no requirement that separate mark experiments give the same bits at both copies.

Starting at the identical written position, continue until the recovered binder has H below 16. This is exactly e₂. We have located the same nested A[e₂] in both cases. It was made by the second opening of each reading, by the first x insertion which supplies o for the next cycle. Section 1 gives its written date a+9. So both a's agree. Within one reading different paid openings also have different dates at the original outer R, or one may simply use strict increase of H(e_n). This proves the simultaneous disjointness. In particular the proof does not assume that corresponding symbols in two copies have the same history merely because their printed text is equal.

## 4. Two more positions

In a comparison of any two readings reinitialize all words to singleton sources immediately after the shorter shared written prefix of length a. Both still have exact residual comparisons. The location chosen for a top-level R remains the same physical transfer. The earlier firing bracket cannot split. Concretely a fresh mark put on the chosen operator in its own round follows the same unlabelled position maps regardless of the initial alphabet. Every paid bracket being compared is created after that common cut.

A second opening for a=6 or 7 has a different date from every third or later opening, whose earliest date is 17. If they share a host, one of the two top-level R's must lie in the other's W. With the cut just described this is impossible. The later-in-index opening (third or higher) has H≥16, while either W has H≤14. The second opening has H≥8. The W of the other reading has H≤7 if it began first, and H≤8 if it began later since that delay is at most one. No bracket with contents of height ≥8 fits there. The same check applies to the two second openings against each other, whose cuts differ by one.

More generally if two second payments with dates a+9,b+9, a<b, do share a node, only the reverse ordering in the host word is possible. The later R must precede the earlier, since W at the earlier cut has height ≤7. The earlier R then lies entirely in the later W. That W has height at least 9 and at most b−a+7. So b−a≥2. With m such distinct dates, every later W contains all preceding R brackets disjointly and is contained in the next paid binder via s. Reading at the earliest cut gives H at least 8+2(m−1) for the last binder. Counting source letters instead gives at least 2^(m−1) since the binder also has a letter outside W. The projected prefix before the earliest R must have height at least 9+2(m−1) when m>1. We do not exclude every such reverse ordering. The general proposed shortcut forbidding an earlier R of the upcoming binder degree in an application fails, see costTest.py.

## 5. Counting in a real minimum

Use the hypotheses of turns.md for p=9. Choose m+2≤C≤L−2, and the eight attaining readings for a=0 through 7 at that same cap. Let 2≤j<ρ(0,C). No reading has departed at field j. Compare with D_j. All paid roots are inside the old operand, and their written hosts lie in u_j. The marked root never receives material from outside u_j, since the prescribed closed operand is carried once under its pair and exterior work is disjoint. The same holds for any choice of hosts from the marked transfers in §1.

For cut 0 the number t(0) paid by D_j is at least j+1. For a>0 at least j−1 whole shifted blocks fit by that endpoint, so t(a)≥j. To spell out the restart, take k=j at 0 and k=j−1 otherwise. Project the k shifted blocks over the remainder of the chosen cap reading. If they pay T starts, completing just those starts gives depth C+T. All k prescribed choices are matched. Remove the k fields and start the resulting reading by the k shifted vertical edges from the first cut input to its k-th successor, with the original a rounds in front. The shifted squares in turns.md §2 paste to compare this with the shifted horizontal continuation. Thus the original discrepant pair now witnesses disagreement at or before ρ(a,C)−k. The new depth is C+T−k, so minimality forces T≥k+1. This is the k-block form of the same single drop, without reoptimizing the witness after a drop. Extra suffix work can only add to T. This step uses no reduction of a cap by time spent.

Counting the third and later openings gives (j−1)+7(j−2) sites, then §4 gives two more, hence |u_j|≥8j−13. This is a consumption requirement on actual syntax. It supplies no upper bound for a growing vertical restriction and does not settle whether the minimum can exist.

## 6. Failure of first-date decoding

Let C(x)=x M x D I (x x). Inside λz take m nested lets x₀=B, x₁=x₀,..., x_(m−1)=x_(m−2), then z C(x₀)...C(x_(m−1)). Call this abstraction T. Put it in (λh a.a(h K₀)...(h K_(m−1))) T with m-ary projections K_i. Work only in T. In round i+1 supply x_i. In each slot after its supply take the remaining eight steps on C(B), restoring the guards with r and leaving t,u pending. Do this concurrently for all active slots until round m+8. The successive let result brackets all accumulate at the same written node in the body of T. No other node receives any of those top-level R markers.

At cut i supply h and in copy i specialize z by K_i. Inside the x_i binder eliminate the remaining lets and select slot i. The visible redex is exactly B B. Its nine projected steps are the specified window. All other slots on this copy disappear at selection. In the reverse order, select the same slot after all written work and get the identical labelled result, including all m let brackets in order before the first payment's body word. Thus even the largest visible date need not be the first activation. The literal test uses the finite list filler of payments.py. The construction needs only a normal half and those local phases. It makes no claim about print visibility or a minimizing proof.

The tests and Lean statements are scoped checks. The semantic bridge to the actual trials, and the hypothesis that these eight readings exist, use the ordinary arguments. The next issue is whether an actual repeated vertical projection can support all eight runs after the comparison at later fixed cuts.
