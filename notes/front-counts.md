# Front counts

23 December 2026 · [Issue #184](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/184) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/184#issuecomment-7993567021) · base 4c8c368 · [script](../experiments/small-census/frontcounts.py)

**Status: not reviewed.** Q001 stays open. Lemma G is an ordinary proof about the normal reading of [normal-folds](normal-folds.md) (#183), which is not reviewed either. Lemma Z still rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which is cited and not reproved. The script imports `normalfold.py`, and through it `lookahead.py`, `wordcorpus.py` and the scripts that they load, all unchanged. Nothing new is settled. Every process that the check accepts was already closed at every level, and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

#184 asks whether Lemma Z can be restricted to a set of words that holds the roots and is closed under children, so that one check from the rules accepts λx y z.y (x (x z)) (λu.y) and λx y z.y (x (x z)) (λu v.y). The answer is yes, and the set comes from the rules alone. The closure of [normal-folds §2](normal-folds.md#2-the-closure) was larger than it needed to be.

- **Front entries (§1).** In the normal reading every letter pushes at least one entry, in front of the stack. So a letter takes only the front entry: (0, ε) at the start of a word, and otherwise the entry of the first rule word left to the letter before it. The closure of normal-folds gives a rule word built on a taken word every count of pending K's that any entry carries, but most entries are never taken.
- **Lemma G (§1).** The *front closure* is the least set L of normal letters and set P of counts such that:
  - the letters of the roots are in L, and 0 is in P;
  - each rule word left to a letter of L, built on the rest with the letter's own K's or on a taken entry with a count in P, has its letters in L;
  - built in the same way, the first rule word left to a letter of L gives an entry whose count is in P.

  The normal words over L hold the roots and are closed under children. In them, every entry that a letter takes has its count in P.
- **The check (§2).** The weight of Theorem L, and Lemma Z, need to read only L and P. On the front closure, Lemma Z accepts 158 of the 169:
  - all 81 of case (i), all 63 of case (ii) and all 8 of case (iii) of Theorem M;
  - 6 of the 7 closed by separate arguments.

  90 of the 158 have NEED. It still refuses all 10 unbounded processes, now all by the size-change test.
- **The two processes (§3).** In both, the front closure has only the letters Dv and Gv, which both extend, and every front count is 0. So (NT)(a) holds, and the size-change test has three graphs and no loop.
  - By hand: a letter Dv weighs 2, a letter Gv weighs 1 and a stop weighs 1. With the top level, this rank falls along every edge.
  - The restarts Dv/1, Dv/2 and Gv/1 of normal-folds came only from counts on entries that no letter takes.
- **H3 of #184 (§5).** A wrong closure can make the check accept unbounded processes. With count 0 alone on front entries, Lemma Z accepts 3 of the 10. In the tree of each, a letter of a word reached at n = 3 takes an entry with pending K's, so the brute force from the roots catches the error. Three wrong closures each fail the brute-force check of Lemma G.

The one closed process that the check still refuses is λx y z.y (λu v.y) (x (x z)). Its front entries do carry 2 pending K's, since its restarts Dv and Gv push K K and the rest as their first rule word. So the front closure changes nothing there, and that process stays open in #183.

## 1. Front entries and Lemma G

The normal reading, its letters and its entries are those of [normal-folds §1](normal-folds.md#1-lemma-n). A normal letter x/m at level ≥ 1 has m < n(x), so it pushes at least one entry, and it pushes its entries in front of the stack.

**Front entries.** Let V be a normal word with letters v₁, …, v_q before its first stop. Then v₁ takes (0, ε), and v_(i+1) takes the entry f_i of the first rule word left to v_i.

- The stack is empty at the start.
- v_i pushes at least one entry, in front, and the first of them is f_i. So f_i is the front entry when v_(i+1) reads.

These are the chains of [Lemma E](look-ahead-weights.md#3-lemma-e). Every entry that no letter takes stays on the stack to the end, or to the first stop, and becomes a child. The K's at the start of a child do nothing, so the count on such an entry does not matter.

**The front closure.** It is the least pair of a set L of normal letters and a set P of counts with these two properties.

1. The letters of the normal forms of the roots, at n = 1 and at n ≥ 2, are in L, and 0 is in P.
2. Take a letter x/m in L and a rule word left to it, built by x/m at level 1 or at level ≥ 2. Build it on (m, ε) if it is built on the rest, and on (p, ε) for each p in P if it is built on the taken word. Then:
   - the letters of the normal form of the word so built are in L;
   - if it is the first rule word left to x/m, the count of its entry is in P.

The closure of normal-folds §2 is the same, except that in 2 it builds a word on a taken word with every count that any entry carries, not only those in P. So L and P lie within its letters and counts. As there:

- all levels ≥ 2 give the same normal forms, since every step is −1 or 0;
- a count that reaches 60 stands for every count, by the saturation of normal-folds §2.

Let 𝓡 be the set of normal words whose letters at level ≥ 1 all lie in L.

**Lemma G.**

1. For every root W, the normal word of nf(W) lies in 𝓡.
2. In the normal reading of a word of 𝓡, every entry that a letter takes has its count in P.
3. Every child of a word of 𝓡 in the normal reading lies in 𝓡.

*Proof.* Part 1 is property 1. For parts 2 and 3, let V ∈ 𝓡, and show by induction on i that after v_i, the front entry has its count in P and every entry on the stack has its word in 𝓡.

- Before v₁ the stack is empty, and v₁ takes (0, ε). Its count 0 is in P.
- v_i takes the front entry, or (0, ε), with its count in P by induction. It builds each rule word left to it on (m, R_i), where R_i is the rest after v_i, or on that entry.
  - The word of the new entry is N U. The letters of N are in L by property 2, since the count of the base is m or lies in P. U is R_i, a suffix of V, or the word of the taken entry, which lies in 𝓡 by induction. So N U lies in 𝓡.
  - The new front entry is f_i, the entry of its first rule word left. Its count lies in P by property 2.

The children of V are the rest after its first stop, whose letters are letters of V, and the words of the entries left on the stack. So they all lie in 𝓡. ∎

**Corollary G.** By [Corollary N](normal-folds.md#1-lemma-n), nf maps the tree of each root W onto the normal tree of nf(W). By Lemma G, that tree lies in 𝓡. So every word reached from a root has its normal word in 𝓡.

## 2. The check on the front closure

**Theorem G.** Suppose (S). Suppose also that the recursion defining w(y | s) ends for every letter y of L and every front s of a word of 𝓡. Then the rank falls along every edge of the normal tree of every word of 𝓡. So for every n the tree at level n is finite, and Fⁿ w has a normal form.

*Proof.* The proof of [Theorem L](look-ahead-weights.md#4-theorem-l), with Corollary N in place of Lemma P as in [normal-folds §3](normal-folds.md#3-lemma-e-theorem-l-and-lemma-z-on-the-normal-reading), compares the rank of a word V with the ranks of its children. It uses only the weights of the letters of V and of the letters of its children, each given the front of what follows it. When V lies in 𝓡, so do its children, by Lemma G, and so do all these fronts. So all these weights are defined, and the rank falls along every edge from V. By Lemma G part 1 and Corollary N, the tree of every root is finite. ∎

**Lemma Z on the front closure.** The conditions of [Lemma Z](look-ahead-weights.md#5-lemma-z), with the changes of normal-folds §3, read L in place of all normal letters. They read the counts in P in place of all counts on entries:

- (NT)(b) and the calls of kind 2 in (SC) use the counts that chains carry. A chain is a run of front entries, so these counts lie in P.
- (NT)(c) and the blocks use the counts of taken entries, which lie in P.

Under (S), (NT) and (SC) so read, the recursion ends for every letter of L and every front of a word of 𝓡.

*Proof.* Follow the proof of Lemma Z. Let a call come from (y, s), with y in L and s the front of a word of 𝓡. The letters that it reaches are those of rule words of y built on the rest, and of rule words of letters of s built on chain entries, whose counts lie in P. By property 2 these letters lie in L. Each prefix P′ of own(y, s) gives a child P′ R_y of a word of 𝓡. So each context is the front of a suffix of a word of 𝓡, and suffixes of words of 𝓡 lie in 𝓡. So the calls stay within L and these fronts, and the conditions cover each of them. ∎

**Corollary.** Suppose (S), (NT) and (SC) hold on the front closure of a one-word head-X process. Then for every n the tree at level n is finite, and Fⁿ w has a normal form. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes.

## 3. The two processes of case (iii)

**The first process.** Take λx y z.y (x (x z)) (λu.y), with the rules of [normal-folds §5](normal-folds.md#5-the-obstacle):

- Dv has three rule words: Dv Dv at step −1 on the taken word, K on the rest, and K Gv at step 0 on the rest;
- Gv has two: Dv at step −1 on the taken word, and K on the rest.

The root at level n is Dv_(n−1). The front closure is L = {Dv, Gv} and P = {0}.

- The roots give Dv.
- The first rule word of Dv, built on (0, ε), gives Dv Dv and the count 0. Its other two give the entries (1, ε) and (1, Gv): the letter Gv, and the count 1, which is not a front count.
- The first rule word of Gv, built on (0, ε), gives Dv and the count 0. Its other one gives (1, ε).

So both letters extend, and no letter ever takes an entry with a K on it. The closure of normal-folds gave the count 1 of the entries (1, R) and (1, Gv R) to the words that Dv and Gv build on the taken word. That gave Dv/1, then Gv/1, Dv/2 and the count 2.

(NT)(a) holds, since no letter restarts. The size-change test has three graphs, from (Dv, z) to (Gv, z), for the letter Gv of K Gv R. Gv makes no call that keeps the top level, since its rule word on the rest has no letter. So no graph closes a loop.

**By hand.** On 𝓡, own(Gv, s) holds only the empty prefix of K R. own(Dv, s) holds the empty prefix and the prefix Gv of K Gv R. So, whatever s is:

- w(Gv | s) = 1;
- w(Dv | s) = 1 + w(Gv | s) = 2.

The rank of a word V of 𝓡 is its top level, then Φ(V) = 2·#Dv + #Gv + #stops. Take an edge from V to a child C, as Lemma E lists them.

- The rest after the first stop loses the stop.
- A word built on ε holds only letters at step −1 below letters of V, so its top level is lower.
- K R_y, for a letter y, loses y.
- K Gv R_y, for a letter y = Dv, puts Gv, of weight 1, at the level of Dv, of weight 2.

So the rank falls along every edge. On the roots this gives, for instance, Dv_2 of rank (2, 2), with children Dv_1 Dv_1 of rank (1, 4), the empty word, and Gv_2 of rank (2, 1).

**The second process.** In λx y z.y (x (x z)) (λu v.y), each K of the rule words of the first process is K K. The front closure is the same, L = {Dv, Gv} and P = {0}, and the counts 2 that the entries on the rest carry are not front counts. Everything above holds as it stands. `frontcounts.py --process` prints both.

**Theorem M (iii) again.** In both processes, the words of 𝓡 are exactly the normal forms of the words whose K's come first, since a word over Dv and Gv has no letter followed by a K. So the front closure finds the invariant of [Theorem M (iii)](letter-multisets.md#2-theorem-m) from the rules.

## 4. The count

| Processes | All | Accepted in normal-folds | Accepted now | Refused now |
| --- | ---: | ---: | ---: | ---: |
| Theorem M, case (i) | 81 | 81 | 81 | 0 |
| Theorem M, case (ii) | 63 | 63 | 63 | 0 |
| Theorem M, case (iii) | 8 | 6 | 8 | 0 |
| Closed by separate arguments | 7 | 6 | 6 | 1 |
| Unbounded | 10 | 0 | 0 | 10 |
| **Total** | **169** | **156** | **158** | **11** |

- **The closure.** In all 169 processes, the front closure lies within the closure of normal-folds.
  - Its letters or counts are smaller in 19 processes, and it has fewer letters in 8.
  - The front counts close in 156, at 4 or less, against 151 for the counts on all entries. In the other 13, against 18, they reach 60, and every count is taken.
- **Accepted.** 90 of the 158 have NEED, against 88 of the 156 before: the two new ones both have NEED. No process that normal-folds accepts is lost.
- **The unbounded ones.** The size-change test now refuses all 10.
  - λx y z.y y (λu v.x (x z)), which (NT) refused in normal-folds, has only the letters Dv and Gv in its front closure, and front count 0. It now passes (NT), and fails the size-change test by a loop at (Dv, Dv).
  - In each of the 10, the recursion of the weight meets a call that it is already making, from letters of the front closure (`cycles`).
- **The closed one refused.** (NT) still refuses λx y z.y (λu v.y) (x (x z)). Its front closure is its closure in normal-folds: the letters Dk/1, Dv, Dv/2 and Gv, and the front counts 0 and 2. The extender Dk/1 takes the entry K K R of the restart Dv and builds Dv/2 on it, as [look-ahead-weights §6](look-ahead-weights.md#6-the-count) describes. Each of these letters and counts occurs in a word reached from the roots for n ≤ 6.
- **How close the front closure is.** It is an upper bound on what the roots reach, not always the exact set. Of the 116 processes that have normal letters, 107 have every letter of their front closure in some word reached, both for n ≤ 6 with at most 3,000 words a tree and for n ≤ 8 with at most 5,000 (`reached`). In the other 9, some letter does not occur within these bounds.

## 5. Validation

Each check reports PASS or FAIL. None is SKIPPED or NOT RUN.

| Check | Default run | Larger run |
| --- | --- | --- |
| All ten checks | 10 of 10 PASS, 79 s | 10 of 10 PASS, 578 s |
| `closure` | As in §4 | The same |
| `invariant`: Lemma G on every normal word over the letters of the front closure, in all 169 | Levels ≤ 3, length ≤ 3: 138,019 words, 272,169 entries taken | Levels ≤ 2, length ≤ 4: 624,604 words, 1,291,054 entries taken |
| `check`: the verdicts of §4 | As in §4, with at most 424 size-change graphs in a closure | The same |
| `reached`: the trees of the roots of all 169 | n ≤ 6, at most 3,000 words a tree: 24,352 words, all 948 trees of the 158 accepted processes whole | n ≤ 8, at most 5,000 words a tree: 99,425 words, 1,258 of the 1,264 trees of the 158 whole |
| `children` and `weight`: every normal word over the letters of the 158 accepted processes | Levels ≤ 3, length ≤ 3: 93,164 words, 303,371 edges | Levels ≤ 2, length ≤ 4: 362,328 words, 1,196,190 edges |
| `sample`: random normal words with levels ≤ 12 and length ≤ 12, seed 184 | 3,000 words, 27,520 edges | 20,000 words, 180,071 edges |
| `cycles` | The recursion meets itself in all 10 unbounded processes | The same |
| `outside` | The two words of normal-folds §5 are proper descendants of themselves, and words over the letters of normal-folds but not over the letters of the front closure | The same |
| `mutants` | As listed below | The same counts |

The checks `invariant`, `children`, `weight` and `sample` run over all short normal words over the letters of the front closure, most of them never reached. So they test Lemma G and the weight on all of 𝓡 within their bounds, not only on the words reached.

The mutants replace the front counts by three wrong sets:

- **The last rule word.** The counts of the entry of the last rule word left to a letter, in place of the first. In both runs this fails `invariant` in 20 processes. In λx y z.y (λu.z) (x (x z)), for instance, a letter of a child of Dk_2 Dk_2 takes an entry with 2 pending K's.
- **Count 0 alone.** In both runs this fails `invariant` in 51 processes. With it, Lemma Z accepts 3 unbounded processes:
  - λx y z.y (λu.x (x z)) y;
  - λx y z.y (λu.x (x z)) (λu.y);
  - λx y z.y (λu v.x (x z)) y.

  In the tree of each at n = 3, a letter of a word reached takes an entry with 1 or 2 pending K's. So the brute force from the roots finds a word outside the mutant's set, as H3 of #184 predicts.
- **First rule words on the rest.** The counts of the entries of first rule words built on the rest alone. These are the chains that start at a restart, without those that start at the start of a word. In both runs this fails `invariant` in 19 processes.

The clean-clone run is recorded in the result comment on #184. It covers this script with both sets of parameters, `normalfold.py`, `lookahead.py`, the defaults of `lastprocess.py`, `wordfamilies.py`, `wordcorpus.py`, `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`.

## 6. Failed and inconclusive attempts

- **Not needed.** H1 of #184 proposed computing the counts on taken entries under the invariant of Theorem M (iii), and H2 proposed pairs of adjacent normal letters. Neither is needed. The front closure tracks the counts on taken entries from the rules alone, and for these two processes it gives the invariant of Theorem M (iii) itself (§3).
- **Not tried.**
  - States that record the second letter of the front, for λx y z.y (λu v.y) (x (x z)). The front closure does not change its letters or counts, so it needs a change to (NT) or (SC) instead.
  - A finer invariant than the front closure, such as the pairs of adjacent letters. In λx y z.y (λu v.y) (x (x z)), every letter and every front count of the closure occurs in a word reached from the roots for n ≤ 6 (`reached`). So no invariant on letters and counts alone can make Lemma Z accept it, but a finer one might restrict its fronts.
  *(23 December 2026, #187: both tried in [refined-check](refined-check.md). The pair closure is the invariant of pairs of adjacent letters (Lemma D). λx y z.y (λu v.y) (x (x z)) needs the states with two letters of the front as well. Five reduced processes need the pairs, since the weight of Theorem L does not exist on their front closure.)*

## 7. Limits

- **Review.** Not reviewed. Lemma G is short, but it is new. The carry-over of Theorem L and Lemma Z in §2 is argued, not re-proved line by line.
- **Scope.** The 169 one-word head-X processes. The other 865 derived processes are not covered:
  - 269 with head X, in which some letter takes no word or several words;
  - 596 whose heads move, all of which case (iv) of Theorem M closes ([derived-corpus](derived-corpus.md)).
- **Refusals.** Lemma Z gives a sufficient condition, so a refusal settles nothing. The 10 unbounded processes are unbounded by the runs of `wordcorpus.py`, not by this check.
- **The closure.** In 13 processes it takes every count up to 60, which can only add letters and graphs. This is safe, but it may refuse more than it needs to.
- **Cited, not reproved.** The size-change principle, and Newman's lemma through normal-folds.
- **Bounded checks.** The brute-force checks are bounded: the short words, the trees for n ≤ 8, and the random samples.

## 8. Implications and next question

- **What #184 asked.**
  - H1 holds, without Theorem M: in both processes the front counts are all 0, the letters are Dv and Gv, (NT)(a) holds and the size-change test accepts.
  - H2 holds: the front closure is a finite set computed from the rules, closed under children, and Lemma Z on it accepts the two processes and the 156.
  - H3 holds: the check still refuses all 10 unbounded processes. A wrong closure lets it accept 3 of them, and the brute force from the roots then finds a word outside the closure.
  - The first acceptable outcome of #184 holds.
- **One check for the one-word head-X processes.** Lemma Z on the front closure now accepts 158 of the 159 closed ones, and refuses the 10 unbounded ones. The only closed one that it refuses is λx y z.y (λu v.y) (x (x z)), the third outcome of #183.
- **The closure to use.** The front closure is never larger than the closure of normal-folds, and it is as cheap to compute. Any extension of the check should start from it.
- **What does not change.** Nothing changes in the count, and #171 settles every operator through size 14 in any case.
- **The rest of the corpus.** The conditions of Theorem M close 1,006 of the 1,034 derived processes from their rules, and refuse 28 ([derived-corpus](derived-corpus.md)): the 17 unbounded ones and 11 closed by separate arguments. 7 of the 11 are one-word head-X processes, and Lemma Z on the front closure accepts 6 of them. The other 4 are head-X processes in which every letter other than K takes two words. With Theorem M, a check that also accepts those 4 would close every closed derived process through size 14 from its rules, except λx y z.y (λu v.y) (x (x z)).
  *(23 December 2026, #185: [several-words](several-words.md) reduces three of the 4 to one-word processes, and Lemma Z on the front closure accepts L1 = λx y z u.y y (x (x (λv.z))). It refuses the two closed by Lemma S. L2 = λx y z u.y (λv.y) (x (x z)) does not reduce.)*

**Next question:** do the normal reading, the front closure and the look-ahead weight extend to the 269 head-X processes in which some letter takes no word or several words, so that one check from the rules accepts their 262 closed ones and refuses their 7 unbounded ones?

*(23 December 2026, #185: in part. [several-words](several-words.md) reduces 221 of the 269 to one-word head-X processes, with K's before the letters at level ≥ 1. On the front closure of the reduced processes, Lemma Z accepts 211: 210 that Theorem M closes, and L1. It refuses the 3 unbounded processes among the 221. In the other 48, a letter builds on two taken words, or drops a word that is not empty.)*

*(23 December 2026, #186: [whole-stack](whole-stack.md) covers the 24 of these 48 that build on an earlier word, reading each letter as one that takes only its first word (Lemma Y). Lemma Z on the front closure of that one-word process accepts their 20 closed ones, L2 among them, and refuses their 4 unbounded ones. The 24 that build on two taken words build no rule word on the rest, so Theorem M (i) closes them without a check.)*

## Commands

```sh
python3 -B experiments/small-census/frontcounts.py
python3 -B experiments/small-census/frontcounts.py --levels 2 --length 4 --reach 8 --words 5000 --sample 20000
python3 -B experiments/small-census/frontcounts.py --process 'λx y z.y (x (x z)) (λu.y)'
```

- The first runs the ten checks with the defaults and prints `10 of 10 checks PASS`.
- The second runs them with the larger parameters of §5.
- The third prints the front closure of one operator, its front counts, the verdict of Lemma Z, and its size-change graphs if it reaches them.
