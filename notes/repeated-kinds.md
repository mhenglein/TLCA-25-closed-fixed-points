# Word processes whose kinds repeat

20 December 2026 · [Issue #173](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/173) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/173#issuecomment-7877486566) · base 2bc131d · [script](../experiments/small-census/wordlevels.py)

**Status: not reviewed.** Q001 stays open. Lemma L and Theorem W′ are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordproc.py` unchanged. Through size 14 nothing new is settled, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[word-processes §4](word-processes.md#4-corpus) leaves 286 derived operators through size 14 (106 and 180), A and B among them. Their kinds repeat or their level steps grow with n, and their invariants were checked only at levels ≤ 3. #173 asks whether closure at a bound gives closure at every level.

- **Local processes: closed at every level (§2–§3).** A process is *local* when no rule puts letters in front of an argument. 216 of the 286 are local. For each of them the invariants, read with the signs of their level steps, pass a finite *context check*. By Lemma L they are then closed at every level, and by Theorem W′ Fⁿ w has a normal form for every n.
  - 129 of them have NEED, so Lemma O gives them infinitely many closed fixed classes. Each already had a route; this is a second one. TAG-N holds for all 129. The census table of `redexes13.py`, which covers sizes up to 13, gives INF for 42 of the 50 of them up to size 13 and no verdict for 8. It never gives one class.
  - For the other 87, need.py finds no NEED certificate, and this note says nothing about their classes.
- **Exact steps (§1).** `wordproc.py` keeps the exact level steps unless their invariants fail at levels ≤ 3. It kept them for 237 of the 286. For 199 of these the invariants read off n ≤ 5 fail at level 5, and words reached for n ≤ 7 lack them. In 195 a level step grows with n, and in 4, all passing, a run of K does. So the closure at levels ≤ 3 was weak evidence, as #173 suspected. Read with their signs, the 178 local ones among them pass the context check.
- **Passing processes: no argument (§4).** The other 70, A and B among them, have a rule that puts letters in front of an argument. The context check refuses them. Lemma 4 of #166 still covers A and B by hand only: the claim asked the check to reproduce it, and it does not. Read with the signs of their steps, 19 of the 29 without a level step 0 close at levels ≤ 6, and every word reached for n ≤ 7 has their invariants. For 4 the runs of K grow, and the invariants fail at level 5. The other 6, A and B among them, reach the cap of 500,000 words at level 4 or 5. *(20 December 2026: [passing-processes](passing-processes.md) (#177) gives an argument for every level for 18 of the 70. The 14 with heads that move pass with the signs of their steps. A, B and two others pass with exact steps, through Lemma C and a walk along the chains, and all four have NEED. So A and B now have a mechanical route besides Lemma 4 of #166. 52 of the 70 remain.)*
- **A level step 0 (§1).** For 41 of the passing processes the invariants, read with the signs of the steps, have a level step 0. The enumeration of `wordproc.py` builds no word with a step 0, but the invariants accept such words. So for these 41 the closure at levels ≤ 3 of [word-processes §4](word-processes.md#4-corpus) checked only part of the invariants, and for two of them a word reached for n = 6 lacks the invariants. `wordlevels.py` now reports their bounded check as NOT RUN. The repair of `wordproc.py` is #176. *(20 December 2026: #176 is repaired. The size runs of `wordproc.py` now report these 41 as `closure not run`, and `wordlevels.py` still takes them.)*

## 1. Closure at larger bounds

`wordlevels.py` enumerates the words with the invariants at levels ≤ L lazily, in the order of `Invariant.words`, and checks the children of each word. The answer is CLOSED, FAIL with a word and a child, UNKNOWN when the number of words passes a cap, or NOT RUN when a level step is 0 (below). A *deep check* also tests every word reached for n ≤ R + 2 against the invariants read off n ≤ R. The size runs of #167 use R = 5.

- **A and B.** With the invariants read off n ≤ 6, as in [word-processes §5](word-processes.md#5-validation), A has 2,684 words at levels ≤ 3, 97,649 at ≤ 4 and 7,163,063 at ≤ 5, all closed. The last bound took 574 s. B has 1,551 and 56,461 words at levels ≤ 3 and ≤ 4, all closed. B at levels ≤ 5 was stopped at about 1 GB of memory: NOT RUN.
- **The 286.** Levels ≤ 4, 5 and 6, with a cap of 500,000 words, and R = 5. The exact steps are tried only where the size run kept them. With R = 6 every verdict is the same, except that the exact steps fail at level 6 instead of 5.

| Process, mode | Operators | Context check | Deep check, n ≤ 7 | Closure at levels ≤ 4, ≤ 5, ≤ 6 |
| --- | ---: | --- | --- | --- |
| Local, signs | 216 | pass | every word has I | closed, closed, closed |
| Local, exact steps | 178 | fail | some words lack I | closed, FAIL, NOT RUN |
|  | 32 | pass | every word has I | closed, closed, closed |
| Passing, signs | 39 | refused | every word has I | NOT RUN (step 0), NOT RUN, NOT RUN |
|  | 19 | refused | every word has I | closed, closed, closed |
|  | 4 | refused | some words lack I | closed, FAIL, NOT RUN |
|  | 3 | refused | every word has I | closed, UNKNOWN, NOT RUN |
|  | 3 | refused | every word has I | UNKNOWN, NOT RUN, NOT RUN |
|  | 2 | refused | some words lack I | NOT RUN (step 0), NOT RUN, NOT RUN |
| Passing, exact steps | 21 | refused | some words lack I | closed, FAIL, NOT RUN |
|  | 3 | refused | every word has I | closed, closed, closed |
|  | 3 | refused | every word has I | closed, UNKNOWN, NOT RUN |

**Steps that grow.** The smallest example is λx y.y (x (x y)), of size 9, with the letters Gv, Dv and K. Its words include Dv_j Gv_m for every j < m. Read off n ≤ 5, the exact steps from Dv to Gv go up to 4. At level 5 the word Dv1 Gv5 has them, but its child Dv0 Gv5 has the step 5. Of the 191 words reached for n ≤ 7, 15 lack the invariants. Read with their signs, the invariants hold on all 191, and they close at levels ≤ 4 to 8, on 46, 94, 190, 382 and 766 words.

**Runs of K that grow.** In some passing processes the runs of K grow with n. For λx y z.y (x (x (λu.y))) (λu.z), one of the four of #171 that [word-processes §4](word-processes.md#4-corpus) names, the word Gk1 Gk2 Gk3 Gk4 Gk5 has the child K K K K K. The invariants read off n ≤ 5 allow runs of at most four K, so they fail at level 5 in both modes.

**A level step 0.** In 41 passing processes, read with the signs of the steps, two letters of a word can have the same level. In λx y z u.y (x (x z)) (λv.u), of size 14, the rule of Dv_k builds Dv_(k−1) Dv_(k−1) in front of one argument and K K in front of the other, and the root is Dv_(n−1). Its words include Dv_(n−1−j) repeated 2^j times, and runs of 2^j K's. `Invariant.words` builds no word with a step 0, because its reading of the peaks refuses two equal levels. But `Invariant.holds` accepts them, since a run of equal levels has no peak. So the closure at levels ≤ 6 ran on 11 words, single letters and runs of K, and passed. Yet the run of 32 K reached for n = 6 lacks the invariants, which allow runs of 2, 4, 8 and 16. The invariants accept Dv1 repeated any number of times, so at a level bound they are not even finitely many words, and step 3 of Theorem W′ fails for them. The closure at levels ≤ 3 of the size runs of #167 has the same gap for these 41 operators: it is not evidence. `wordlevels.py` now reports the bounded check as NOT RUN when a step is 0. The context check refused a step 0 from the start.

## 2. Local processes and Lemma L

A letter of level k ≥ 1 takes its arguments from the front of the stack and pushes the words that its rule builds, in order, in front of the rest of the stack ([word-processes §1–§2](word-processes.md#1-derivation)). A word built *on the rest* is a word P of letters, at levels k + s with s ∈ {0, −1}, followed by the rest W[j+1…]. A word built *on an argument* is letters followed by that argument.

**Local and passing.** A process is *local* when every word that a rule builds on an argument is that argument, with no letters in front. Otherwise it is *passing*. In A, the rule of C_k puts D_(k−1) in front of its argument, so A is passing, and so is B.

**The children of a word.** In a local process every word on the stack is empty, or P W[j+1…] for a letter W[j] that was processed and a word P that its rule builds on the rest. This holds along W by induction, since a letter pushes only such words and words that it took from the stack. So a child of W is:

- the empty word;
- the rest W[j+1…] after a stop W[j], a letter of level 0; or
- P W[j+1…], where W[j] is processed at a level ≥ 1.

**Heads.** The *head* of a rule is X when the head normal form of the letter has the rest at its head. It *moves* when one of the letter's arguments is there. In the corpus the heads of a process are all X or all move. When they move, the first letter other than K takes fresh arguments, since each K before it took a fresh variable and dropped it. Its head is then a fresh variable, and processing stops there.

**Dropped words.** Let n be the number of K's right after W[j]. The word that W[j] pushes i-th is *dropped*, and never becomes a child, in two cases. Either i < n, since each of these K's takes the front word and builds nothing. Or the next letter other than K is processed at a level ≥ 1 for certain, takes the word as an argument, and does not push it back. The check uses this only when the heads are X. When they move, nothing after W[j] is processed.

**Context.** Let W be a word of the invariants I, and W[j] = κ_k a letter other than K. The context of j is:

- κ, and k, with every k ≥ A read as A, where A is 1 plus the largest lowest level of a kind;
- n, and the next letter other than K, as its kind b and its step d from k, or the end of the word;
- the state σ of the reading of W from the variable end just after W[j]. This is the direction of the last step, and the gap: the last peak minus the current level, or ∞ before the first peak. Every gap above B is read as B + 1, where B is twice the largest step plus 4.

With the signs of the steps, d enters as 1 or −1, or as 2 or −2, each of which stands for every step of that sign of size at least 2.

The context check lists every context that I allows. For each one with k = 0 it checks that the rest after the stop has I. For each one with k ≥ 1 it checks every word P that the rule of κ builds on the rest and that is not dropped: that P W[j+1…] has I and lies below W.

**Lemma L.** Let a local process have heads that are all X or all move, rules with steps 0 and −1 only, and an order of its kinds. Let I be invariants as in [word-processes §3](word-processes.md#3-invariants-and-lemma-s), with exact level steps or their signs, and no step 0. If the context check passes, then at every level every child of every word of I has I and lies below its parent.

*Proof.* Let W be in I, and let C be a child of W.

1. *The conditions on C = P W[j+1…] are local.* The levels of C are those of W[j+1…] and k + s for the letters of P.
   - *Lowest levels.* They hold on W[j+1…] as on W. On P they ask that k + s be at least the lowest level of each kind.
   - *Pairs and runs of K.* Inside P they are fixed by the rule. In W[j+1…], after its first letter other than K, they are those of W. At the junction the pair is made of the last letter of P other than K, the next letter b, the step d − s, and the t + n K's between them, where t is the number of K's at the end of P. If P has only K's, the t + n K's come before b, or make a word of K's.
   - *First and last letters.* The first is the first of P, or b. The last is that of W if b exists, and the last of P otherwise.
   - *Peaks.* The reading of C is that of W up to b, then the letters of P from the right.

   Every condition other than the peaks is a function of the context and P.
2. *The peaks.* The reading of C agrees with that of W up to b. If P has only K's, the reading of C is that prefix. Its peaks decrease, and it ends well, since the reading of W goes on from it without failing. Otherwise let ℓ = k + s be the level of the last letter of P other than K. The reading of W steps from b, at level k + d, to k; that of C steps from b to ℓ.
   - If d > 0, both steps go down. From a state with gap g at b, both turns need the same condition g > 0. W then has the gap g' and C the gap g' − s.
   - If d < 0, W rises by −d and C by s − d. That rise is 0 only when d = s = −1, and then the pair at the junction has the step 0, which I excludes. Otherwise both rise, with the gaps g' and g' − s.
   - If b does not exist, both readings start at W[j] and at ℓ.

   So the reading of C stands at ℓ in the state σ, with the gap raised by −s. The other letters of P follow. The peak condition on C is a function of σ and P.
3. *Cutting.* Only the lowest levels depend on k, and they hold at every k ≥ A once they hold at A. The peak conditions are monotone in the gap: a step subtracts from the gap, adds to it, or replaces it, and every test is that a gap be positive. So a context that passes at the gap B + 1 passes at every larger gap. A step of sign mode enters the junction pair only through the sign of d − s, which is the sign of d. It enters σ only as the bound g ≥ d after a step down, and the check lists every gap from 2 for the steps of 2 or more.
4. *Every context that occurs is listed.* The check lists each kind with its levels from the lowest to A. With each, it lists each n with a run of n K's after the kind in I. It lists each pair of I from the kind across n K's, except an exact step to a level below the lowest of b. It lists the end of the word when the kind can be last after n K's. Finally it lists each state that can follow:
   - after a step down by d, the direction down with every gap from d;
   - after a step up, the direction up with the gap ∞ or any gap ≥ 1, since a gap ≤ 0 while rising leaves the reading of W no peak to end on;
   - at the end of the word, the start of the reading.

   When the heads move, the kind must also be able to come first. Each condition is one that W has as a word of I. Whether the next letter is processed at a level ≥ 1 for certain is decided with k + d at k = A, which only drops fewer words.
5. *The order.* No letter of P lies above its maker, so the top level of C is at most that of W, and if it is lower, C is below W. Otherwise both words are read from the variable end. They agree on W[j+1…]. Then C ends if P is empty, and the shorter word is below. Otherwise the last letter of P meets W[j]. K is below every letter and level k − 1 below level k. At level k the rank decides, and the check asks for a lower rank.
6. *The rest after a stop* is a suffix of W. Its levels and last letter are those of W, and its reading is a prefix of that of W. Its pairs and runs of K, after its first letter, are those of W. The check covers that first letter and the K's before it.
7. *The empty word* has I and no children. A word with a child has a letter other than K, so the empty word lies below it.

The words that the check drops never become children, so the check covers every child. ∎

## 3. Theorem W′

**Theorem W′.** Let F derive a local process, and let its invariants read off the words reached for n ≤ R pass the context check, with exact steps or their signs. Then Fⁿ w has a normal form for every n. If NEED also holds, F has infinitely many closed fixed classes.

*Proof.* This is Theorem W of [word-processes §3](word-processes.md#3-invariants-and-lemma-s), with Lemma L in place of Lemma S.

1. For n ≤ R the root words were reached, so they have I. For n > R they are those of R raised by n − R. Raising keeps I, since the pairs, the runs of K, the first and last letters and the peaks do not change, and the levels only rise.
2. By Lemma L every word below a root has I, and every edge descends in the order.
3. Let a word of I have levels in 0 … m. Its peaks decrease, so it has at most m + 1 of them. Its steps are nonzero, so each monotone run between peaks has at most m + 1 letters. Its runs of K are bounded by I. So these words are finitely many. The tree below the root is finitely branching, and each of its paths descends through finitely many words, so it is finite. Lemma U gives the normal form.
4. With NEED, Lemma O gives infinitely many classes. ∎

## 4. The 286 operators

| Size | 9 | 10 | 11 | 12 | 13 | 14 | All |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Kinds repeat, closed at levels ≤ 3 only | 1 | 4 | 8 | 24 | 69 | 180 | 286 |
| Local, context check passes (Theorem W′) | 1 | 3 | 7 | 21 | 53 | 131 | 216 |
| … with NEED: Lemma O | 1 | 2 | 4 | 12 | 31 | 79 | 129 |
| … with exact steps too | 0 | 1 | 1 | 3 | 9 | 18 | 32 |
| Local, exact steps fail at level 5 | 1 | 2 | 6 | 18 | 42 | 109 | 178 |
| Passing | 0 | 1 | 1 | 3 | 16 | 49 | 70 |
| … with NEED | 0 | 0 | 0 | 2 | 9 | 23 | 34 |
| … with a level step 0 | 0 | 1 | 1 | 3 | 10 | 26 | 41 |

*(20 December 2026, #178: with case (iv) of [derived-corpus](derived-corpus.md#1-lemma-h), for heads that all move, the conditions of Theorem M accept 280 of the 286. Lemma H gives the 117 local processes whose heads move, and the 14 passing ones, a second route.)*

**Passing processes.** Of the 70, 56 have heads X and 14 have heads that move, and 34 have NEED. For the 41 with a level step 0 the bounded check is NOT RUN. Every word reached for n ≤ 7 has the invariants for 39 of them, and for the other 2 the runs of K double with n (§1). Of the 29 without a step 0, read with their signs:

- 19 close at levels ≤ 6, and every word reached for n ≤ 7 has the invariants. 14 of them have heads that move. With exact steps, 17 of the 19 fail at level 5. For the other 2, the size run had already needed the signs.
- 4 have runs of K that grow, and fail at level 5 in both modes (§1).
- 6, A and B among them, reach the cap at level 4 or 5. With exact steps, A, B and λx y z.y (λu.y) (λu.x (x z)) close at levels ≤ 4, on 97,649, 56,461 and 97,649 words, and reach the cap at level 5. The other three close at levels ≤ 6, on up to 49,865 words.

#177 asks for an argument for every level for them. *(20 December 2026: [passing-processes §5](passing-processes.md#5-theorem-w-and-the-70) gives one for 18 of them: the 14 with heads that move, and A, B, λx y z.y (λu.y) (λu.x (x z)) and λx y z.y (λu v.y) (x (x z)).)*

**Join.** TAG-N (`tagneed.py`) holds for all 129 local operators with NEED, and for all 34 passing ones. The census table of `redexes13.py` covers sizes up to 13. Of the 50 local operators with NEED up to size 13, it gives INF for 42 and no verdict for 8. Of the 35 local ones without NEED, it gives INF for 33 and no verdict for 2. Of the 21 passing ones, it gives INF for 15 and no verdict for 6. It gives one class for none of them, so nothing here conflicts with the census. The 180 of size 14 are not in the table.

**The four of #171.** [word-processes §4](word-processes.md#4-corpus) names four of the 54 normal operators that #171 left for its last proofs, whose kinds repeat and which have no NEED certificate.

- λx y z u.y (x (x (λv.y))) z is local and passes the context check in both modes, with 40 and 70 contexts. Fⁿ w has a normal form for every n.
- λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)) are passing, like B and A. Their exact steps close at levels ≤ 6, on up to 42,280 words, and all words reached for n ≤ 7 have them. *(20 December 2026: the check of [passing-processes](passing-processes.md) refuses both, because a letter takes two arguments.)*
- λx y z.y (x (x (λu.y))) (λu.z) is passing, and its runs of K grow (§1).

## 5. Validation

| Check | Result | Time |
| --- | --- | --- |
| `python3 -B experiments/small-census/wordlevels.py` | PASS: 6 of 6 checks | 32 s |
| The same, from a clean clone of f56b949 | PASS: 6 of 6 checks | 41 s |
| `python3 scripts/reproduce.py --output DIR` at f56b949, which runs `scripts/check.py` and `scripts/experiments.py` in a clean clone | PASS: gate PASS, infrastructure PASS, research experiments E001–E004 PASS, formal NOT RUN | 106 s |
| `git diff --check` before each commit | PASS | – |
| The run over the 286 with R = 5, levels ≤ 4, 5 and 6, cap 500,000, 8 shards | 286 rows: the tables of §1 and §4 | longest shard 1,805 s |
| The same with R = 6, 12 shards | the same verdicts, except that the exact steps fail at level 6 instead of 5 | longest shard 1,684 s |
| The 41 operators with a level step 0, run again at f56b949 with R = 5 and with R = 6 | the bounded check NOT RUN; every other column as before | 6 s and 13 s |
| Join with TAG-N and the census table of `redexes13.py` | 286 rows; none with one class | 7 s |
| `exact` on a copy of the script with the old filter of dropped words | FAIL: 124 and 186 children unaccounted for (§6) | – |

The six checks of the default run:

- **lazy.** The lazy enumeration gives the words of `Invariant.words`, in the same order, for A and B at levels ≤ 2 and ≤ 3.
- **bounded-AB.** A and B close at levels ≤ 4, on 97,649 and 56,461 words.
- **exact.** Nine local processes of the corpus are sampled: heads X with and without arguments, heads that move, and a Gv letter that passes the bare rest. At every letter of every word with I at levels ≤ 5:
  - the verdict of the context with exact levels and gaps equals the invariants and the order of the word P W[j+1…] itself;
  - the verdict with the levels cut at A and the gaps at B never passes a word that fails, also with B = 1;
  - the cut context of every letter that is processed is listed;
  - every child that the process computes is empty, a rest after a stop, or a word that the check does not drop. When the heads move, this is also tested on the words with one or two K's put right after the first letter.
- **contexts.** The nine pass, with 40 to 70 contexts. A and B are refused as passing. Every change of one step, and every K added or dropped, in a rule word of the nine is tried. Of these mutations, 95 fail the closure at levels ≤ 4 under the invariants of the original, and the context check fails all 95. The 5 that pass the context check close at levels ≤ 6, and every word they reach for n ≤ 8 has I.
- **growing.** For λx y.y (x (x y)), the exact invariants read off n ≤ 6 close at levels ≤ 5 and fail at 6, and 15 of the 383 words reached for n ≤ 8 lack them. Read with their signs, they pass every context and hold on all 383.
- **step0.** For λx y z u.y (x (x z)) (λv.u), read with the signs of the steps, the invariants have a level step 0 and accept Dv1 repeated 1 to 39 times. The enumeration builds 11 words at levels ≤ 6, none with a step 0, and the bounded check is NOT RUN. One of the 53 words reached for n ≤ 6, a run of 32 K, lacks the invariants.

## 6. Failed and repaired attempts

- **The state at the next letter.** The first context check took the state of the reading of W at the next letter b. It could not express the state at the junction of the child when steps grow, and it failed on the local processes with growing steps. The state just after W[j] (§2, step 2) replaced it.
- **A false alarm.** For λx y z u.y u (x (x y)) the first check failed on the rule word Dv0 Gv1, which W[j] pushes and the next letter Gv takes as an argument and drops. The filter of dropped words repaired it.
- **An unsound filter.** The first filter skipped a step of 2 in sign mode when k + 2 is below the lowest level of b. Since 2 stands for every larger step, a larger one could still occur. The filter now keeps it.
- **Dropped words when heads move.** The filter first dropped the words taken by the K's after W[j] also when the heads move, although then nothing after W[j] is processed. No operator of the corpus has such a K, so no verdict changed. The check `exact` now tests such words. Run on the old filter, it fails, with 124 and 186 children unaccounted for.
- **Exact steps.** On its first runs the check used the exact steps of the size runs and failed for most local processes, at a context with a step one larger than any seen. §1 shows that these invariants are not closed, so the failure was right.
- **Closure with a step 0.** The first runs reported the bounded check as CLOSED at levels ≤ 4, 5 and 6 for all 41 passing processes with a level step 0, as the size runs of #167 did at levels ≤ 3. The enumeration skips the words with a step 0 (§1), so those verdicts checked only part of the invariants. The bounded check now reports NOT RUN for them, the check `step0` tests it, and their rows were run again. The same repair of `wordproc.py` is outside the claim of #173 and is #176. *(20 December 2026: done.)*
- **Lemma 4 of #166.** The claim asked the check to reproduce it for A and B. It does not, since A and B are passing (§7).
- **Pumping and shifting.** The claim planned to pump long monotone runs and to shift levels as in Lemma S. The context check needs neither: the cut at A and at B does the work. They were not tried for passing processes.

## 7. Limits

- Not reviewed. Lemma L rests on the word processes of #167 and its Lemma U, which are checked against NbE only for small n.
- Passing processes, A and B among them, have no argument for every level here, only bounded closure and deep checks. *(20 December 2026: [passing-processes](passing-processes.md) gives one for 18 of the 70, A and B among them.)*
- The check is sound, not complete. The cuts at A and B, the signs of the steps and the filter of dropped words may all refuse a process whose invariants are closed. It refuses no local process of the corpus.
- The invariants are read off n ≤ 5. Lemma L does not care where they come from, but the roots must have them, so each run reads them off the roots too.
- NEED comes from `need.py`, which is not reviewed.
- Until #176 is done, the size runs of #167 still list the 41 operators with a level step 0 as closed at levels ≤ 3. *(20 December 2026: done. They now read `closure not run: a level step 0 on a cycle of kinds`.)*

## 8. Implications and next question

- **What #173 asked.** Closure at levels ≤ 3 was weak evidence: for 199 operators the exact steps fail at level 5, and for 41 it skipped the words with a level step 0. For local processes a finite check replaces it, sound at every level, and every local process of the corpus passes it with the signs of its steps. This is the second route of [word-processes §8](word-processes.md#8-implications-and-next-question), a finite abstraction of the level steps.
- **What it settles.** Nothing new. #171 settles every operator through size 14. The 129 local operators with NEED get a second route, which shares only NEED with TAG-N.
- **What it leaves.** The 70 passing processes, A and B among them. A rule that puts letters in front of an argument makes the stack hold words with letters from several earlier positions, and runs of K can grow with n. In 41 of them a level step 0 lets a word grow at a fixed level, so an argument for them also needs another bound on the length of a word. *(20 December 2026: 52 of them remain after [passing-processes](passing-processes.md).)*

**Next question** (#177): for a passing process, do the words on the stack have a finite description, for instance letters added in front of an argument along a path of bounded shape, that makes a context check like Lemma L sound? It would cover A and B without Lemma 4 of #166. *(20 December 2026: [passing-processes](passing-processes.md) answers it in two cases. When every letter takes one argument, the words on the stack are chains of the words built on arguments (Lemma C). When those words have one letter, a finite walk along the chains is sound. When every head moves, only the first letter is read. Together these pass 18 of the 70, A and B among them.)*

## Commands

```sh
python3 -B experiments/small-census/wordlevels.py
python3 -B experiments/small-census/wordlevels.py --operator 'λx y.y (x (x y))' --levels 4 5 6
python3 -B experiments/small-census/wordlevels.py --from OUT13-0.tsv … OUT14-7.tsv --levels 4 5 6 --cap 500000 --shard I --of 8 --out LEVELS-I.tsv
```

- The first runs the six checks and prints `6 of 6 checks PASS`.
- The second prints the class, NEED and every check for one operator, in both modes.
- The third reads the lines of the size runs of [word-processes](word-processes.md#commands), takes the 286 whose invariants close at levels ≤ 3 only, and writes one line per operator. *(20 December 2026: since #176 the size runs report 41 of the 286 as `closure not run`. The script takes those lines too, read with the signs of the steps, so it still takes the same 286.)* With 8 shards on a busy laptop, the longest shard took 1,805 s. The runs of §1 started before f56b949; their 41 rows with a level step 0 were run again at f56b949.
