# Letter multisets

20 December 2026 · [Issue #177](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177#issuecomment-7894478009) · base 967addf · [script](../experiments/small-census/wordmultisets.py)

**Status: not reviewed.** Q001 stays open. Theorem M and Corollary M are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordweights.py`, and through it `wordchains.py`, `wordlevels.py` and `wordproc.py`, all unchanged. Nothing new is settled through size 14, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[weighted-letters](weighted-letters.md) closes the 41 passing processes with a level step 0 by a weight Φ, and leaves 11 of the 70. In each of the 11, some rule builds a word such as Dv_(k−1) Gv_k on the rest. Under Φ that word outweighs its maker: 3^(k−1) + 3^k is more than 3^k. This note uses no numbers. It orders the letters, and compares words by the multisets of their letters.

- **Theorem M (§2).** Order the letters by level, then by a rank of their kinds. Let every head be X. Let every letter of every rule word lie below its maker: one level lower, or at the same level with a kind ranked lower. Then each child lies below its parent in the multiset order, in each of three cases:
  - (i) no rule builds a word on the rest;
  - (ii) every word built on an argument is a run of K;
  - (iii) b1, b4 and b5 of Theorem P hold, and every word built on the rest has its K's first. Here the words are those whose K's come first.
- **Corollary M (§2).** Then every tree of words is finite, and Fⁿ w has a normal form for every n. With NEED, Lemma O gives infinitely many closed fixed classes.
- **Theorem M contains Theorem P.** Case (i) covers (a), and case (iii) covers (b). Theorem P bounds the depth of each tree. Theorem M does not.
- **The 70 (§3).** 50 pass:
  - the 41 of Theorem P, 29 by (i) and 12 by (iii);
  - 9 of the 11 that Theorem P leaves, all by (ii): the 7 whose argument words are runs of K, and 2 of the 4 that have a letter of two arguments.

  30 of the 50 have NEED, 8 of them among the 9.
- **The count.** With the 18 of [passing-processes](passing-processes.md), 68 of the 70 are closed at every level. Every passing process with NEED is among them: 34 of 34. The two left are λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)), and neither has NEED. *(20 December 2026, #178: [word-families](word-families.md) closes both at every level by families of words, so all 70 are closed at every level.)*
- **The 286 (§3).** Over the 286 operators of [repeated-kinds §4](repeated-kinds.md#4-the-286-operators), the conditions accept 149. These are the 50, and 99 of the 216 local processes, namely all those whose heads are X. For those 99 this is a second route beside the context check of Lemma L, and the two agree.
- **The last two (§4).**
  - In the first, a child reached for n = 3 arises from its parent by putting letters in: Dk1 Gk2 has the child Dk1 Dk0 Gk1 Gk2. So no order closes it in which taking letters out of a word makes the word smaller. That rules out every multiset order on letters, every sum of weights that are not negative, and every simplification order on words.
  - In the second, every edge reached for n ≤ 12 falls in the order Gk < Gv < Dv < Dk. But the word Dv1 Gk2, not reached for n ≤ 12, has the child Dv1 K Gk2, which falls in no multiset order on letters. So the second needs an invariant on the words, and the first needs another kind of order.

The conditions read the rules and the root words only, so the check takes no time. The script tests the proof by brute force on every short word, on the words reached for n ≤ 8, and on random and mutated rules (§5). *(20 December 2026, #178: [derived-corpus](derived-corpus.md) adds a case (iv), heads that all move, by Lemma H. It runs the conditions over all 1,034 derived processes through size 14, and they accept 1,006.)*

## 1. The order

The reading is that of [weighted-letters §1](weighted-letters.md#1-the-reading-and-the-weight):

- A letter other than K, at level k ≥ 1, takes s words from the front of the stack, or fresh empty words once the stack is empty.
- For each of its rule words it pushes one word, the first in front. That word is the rule word's letters, at level k plus their steps, followed by one of two things:
  - one of the words taken: the word is *built on an argument*;
  - the rest of W after the letter: the word is *built on the rest*.
- K takes one word and pushes nothing. A letter of level 0 other than K is a *stop*.
- The children of W are the rest of W after its first stop, followed by the stack at that point. Without a stop, they are the stack at the end of W.

**Letters.** Fix a rank of the kinds. The letter κ_k lies below λ_j when k < j, or when k = j and κ is ranked below λ. K is left out. This order is total, and it is well-founded, since levels are natural numbers and kinds are finitely many.

**Multisets.** For a word W, let M(W) be the multiset of its letters other than K. In the multiset order of Dershowitz and Manna, N lies below M when N ≠ M and N = (M − X) + Y. Here X is a part of M, not empty, and every letter of Y lies below some letter of X. Over a well-founded order the multiset order is well-founded (Dershowitz and Manna, 1979). Two uses of the definition do all the work:

- **Taking out.** If N is M with some letters taken out, N lies below M (Y is empty).
- **Replacing.** If every letter of N lies below some letter of M, and M is not empty, N lies below M (X is M).

Since the order on letters is total, N lies below M exactly when the letters of N, sorted from the top, come first lexicographically, a proper prefix first. The script compares words this way.

## 2. Theorem M

**Theorem M.** Fix a rank of the kinds. Let every kind have its head at X. Let every letter other than K, in every rule word, lie below its maker: at step −1, or at step 0 with a kind ranked below the maker's. Suppose one of:

- **(i)** No rule word is built on the rest.
- **(ii)** Every rule word built on an argument holds K's only.
- **(iii)** The following hold:
  - **b1.** No rule word built on an argument holds a K.
  - Every rule word built on the rest is a run of K's followed by letters other than K.
  - **b4.** In every root word, the K's come before the other letters.
  - **b5.** R1 or R2 of [weighted-letters §2](weighted-letters.md#2-theorem-p) holds.

Let W be a word, and under (iii) a word whose K's come first. Then M(C) lies below M(W) for every child C of W. Under (iii), the K's of C come first.

**The words on the stack.** Number the letters of W from the left. By induction along the reading, every word E on the stack has the form

  E = R_1 R_2 … R_t B.

- R_s is the letters of a rule word of the letter at position p_s, put at that letter's level plus their steps.
- p_1 > p_2 > … > p_t, since each letter takes words pushed before it.
- B is either a fresh empty word, or a word built on the rest by the letter at some position q, read before p_t. In the second case, B = R_0 W_(>q), where R_0 is a rule word of that letter and W_(>q) is the rest of W after q.

By the hypothesis on rule words, every letter of R_s lies below the letter at p_s, and every letter of R_0 lies below the letter at q.

*Proof.* If W holds K's only, its K's take fresh words, nothing is pushed, and W has no children. So let M(W) be nonempty, and let C be a child.

- **The rest after a stop.** If C is the rest of W after a stop, M(C) is M(W) with the stop and the letters before it taken out. The stop is not a K, so C lies below W.
- **Case (i).** No word is built on the rest, so B is a fresh word. Every letter of E lies in some R_s, so it lies below a letter of W. By replacing, E lies below W.
- **Case (ii).** R_1, …, R_t hold K's only, so M(E) = M(B). If B is fresh, M(E) is empty, which lies below M(W). If B = R_0 W_(>q), take X to be the letters other than K of W up to q. The letter at q is among them, so X is not empty. Take Y = M(R_0), each of whose letters lies below the letter at q. Then M(E) = (M(W) − X) + Y.
- **Case (iii).** Under R1 or R2, no letter builds on a word built on the rest, in a word whose K's come first ([weighted-letters §2](weighted-letters.md#2-theorem-p), proof of (b)). So when B is built on the rest, t = 0 and E = B. Then E lies below W as in (ii). When B is fresh, E lies below W as in (i).
- **K's first, under (iii).**
  - The rest after a stop is a suffix of W.
  - A word built on the rest is R_0 W_(>q). R_0 has its K's first. W_(>q) holds no K, since the K's of W come first and the letter at q is not a K.
  - A word built on a fresh word is R_1 … R_t, which holds no K by b1. ∎

**Corollary M.** Let F derive a process that meets Theorem M for some rank of its kinds. Then Fⁿ w has a normal form for every n ≥ 1. If NEED also holds, F has infinitely many closed fixed classes.

*Proof.* As for Corollary P in [weighted-letters §2](weighted-letters.md#2-theorem-p).

- The root words at level n have the same letters for every n. So b4 holds at every n if it holds at one.
- Under (iii), every word of the tree has its K's first.
- Every word has finitely many children. Along every path down from a root, the multisets fall in a well-founded order, so the path is finite. By König's lemma the tree is finite, and Lemma U of [word-processes §1](word-processes.md#1-derivation) gives the normal form.
- With NEED, Lemma O applies as in Corollary P. ∎

**Theorem M and Theorem P.**

- (a) of Theorem P asks for argument words at step −1 and no word on the rest. That is a case of (i).
- (b) asks for b1 to b5. b2 is a narrower shape of the words built on the rest, and b3 gives a rank of the kinds that ranks every letter at step 0 below its maker. So (b) is a case of (iii), with that rank.
- Theorem P bounds the depth of a tree by Φ, and Theorem M gives no bound. For λx y z.y (λu.z) (x (x y)), under (ii), the depth for n = 1, …, 8 is 1, 4, 10, 22, 46, 94, 190, 382.

**What the order gains.** Φ adds up the letters of a rule word. In the 9 processes under (ii), a rule word such as Dv_(k−1) Gv_k mixes a letter at step −1 with a letter at step 0, so it outweighs its maker. The multiset order compares the highest letters first. Gv_k lies below Dv_k, and so does Dv_(k−1), so the pair lies below Dv_k. Case (ii) also needs neither b1 nor K's first. When the words built on arguments are runs of K, every word on the stack holds the letters of a single word built on the rest, and K's.

## 3. The 70 and the 286

| Group of the 70 passing processes | Count | Theorem M | NEED |
|---|---|---|---|
| The 41 of Theorem P | 41 | 29 by (i), 12 by (iii) | 22 |
| Argument words of K only | 7 | 7 by (ii) | 6 |
| A letter of two arguments | 4 | 2 by (ii); 2 refused: a letter builds on a word built on the rest | 2, the two that pass |
| The 4 chain processes of passing-processes | 4 | refused: a letter builds on a rest word 2, a K and letters on an argument 1, a K behind a letter on the rest 1 | 4 |
| Heads that move | 14 | refused: a head moves | 0 |

The 4 chain processes and the 14 whose heads move are the 18 that passing-processes closes. The 7 with argument words of K only are those whose runs of K its chain check does not follow ([passing-processes §5](passing-processes.md#5-theorem-w-and-the-70)). λx y z.y (x (x (λu.y))) (λu.z) is the one of the 7 without NEED. Its runs of K grow with n ([repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds)), and case (ii) does not count them.

**λx y z.y (λu.z) (x (x y)), case (ii), order Gv < Dv.** The root is Dv_(n−1).

- Gv_k with a, r… → rest with K a, Dv_(k−1) rest, r…
- Dv_k with a, r… → rest with K K a, Dv_(k−1) rest, Dv_(k−1) Gv_k rest, r…

The word Dv_(k−1) Gv_k Y outweighs Dv_k under Φ with c = 3. As a multiset, {Dv_(k−1), Gv_k} lies below {Dv_k}. Every word on the stack is a run of K, followed by a word built on the rest or by nothing.

**λx y z u.y (λv.u) (x (x y)), case (ii), order Gv < Dv.**

- Gv_k with a, b, r… → rest with K b, Dv_(k−1) rest, r…
- Dv_k with a, b, r… → rest with K Dv_(k−1) Gv_k rest, Dv_(k−1) rest, r…

Gv_k puts a K in front of its second argument. When that argument is a word built on the rest, the stack holds K K Dv_(k−1) Gv_k Y, which still holds the letters of one word built on the rest.

**The 286.** The run over files reads the 286 lines of the run of #173: (i) 29, (ii) 108, (iii) 12, refused 137.

- The 108 under (ii) are the 9, and the 99 local processes whose heads are X. A local process puts no letters in front of an argument ([repeated-kinds §2](repeated-kinds.md#2-local-processes-and-lemma-l)), so it meets (ii) whenever it has a word built on the rest, and all 99 have one.
- For each of the 99, the context check of Lemma L also passes, and Theorem W′ closes it at every level. The two routes agree.
- 131 are refused because a head moves: 117 local processes, which the context check closes, and the 14 of passing-processes. The other 6 refused are passing: 4 build on a word built on the rest, 1 has a K and letters on an argument, and 1 a K behind a letter on the rest.

## 4. The last two

**λx y z u.y y (x (x (λv.z))), no NEED.** The root is Dk_(n−1).

- Gk_k with a, b, r… → rest with Dk_(k−1) a, r…
- Dk_k with a, b, r… → rest with Dk_(k−1) Gk_k rest, r…

Dk_k drops both words it takes, and pushes a word built on the rest. The next letter takes that word. If the next letter is Gk_j, it builds Dk_(j−1) in front, and Gk_j itself stays in the word, as part of the rest. For Dk1 Gk2, reached for n = 3:

- Dk1 pushes Dk0 Gk1 Gk2.
- Gk2 takes it, and pushes Dk1 Dk0 Gk1 Gk2, the only child.

The child arises from Dk1 Gk2 by putting Dk0 Gk1 in. On such an edge, any order fails in which taking letters out of a word makes it smaller:

- every multiset order on letters, by taking out;
- every sum of weights that are not negative, such as Φ and the weights per kind of [weighted-letters §7](weighted-letters.md#7-implications-and-next-question);
- every simplification order on words read as terms, by the subterm property.

The edges of a tree of words are not closed under contexts, so a well-founded order on words need not be any of these. Yet the trees are small: for 3 ≤ n ≤ 12 the tree has n + 8 words. Of the 190 edges reached for n ≤ 12, 55 put letters in. For each n ≥ 3 they form one chain:

  Dk_(n−2) … Dk_b Gk_(b+1) … Gk_(n−1) has the child Dk_(n−2) … Dk_(b−1) Gk_b … Gk_(n−1), for b = n − 2, …, 1.

The level b where the run of Dk meets the run of Gk falls by one at each step. Every other reached edge falls in the order Gk < Dk.

**λx y z u.y (λv.y) (x (x z)), no NEED.** The root is Dv_(n−1).

- Gk_k with a, b, r… → rest with Dv_(k−1) a, r…
- Gv_k with a, b, r… → rest with K rest, Dv_(k−1) a, r…
- Dk_k with a, b, r… → rest with Dk_(k−1) Gk_k rest, r…
- Dv_k with a, b, r… → rest with K rest, Dk_(k−1) Gv_k rest, r…

Gk_j and Gv_j build Dv_(j−1) in front of the word K Y that Dv_k or Gv_k pushes on the rest, so R1 and R2 fail. The word keeps G_j itself. Every edge reached for n ≤ 12 falls in the order Gk < Gv < Dv < Dk. For 3 ≤ n ≤ 12 the tree has n + 11 words, and no reached child arises from its parent by putting letters in. But the word Dv1 Gk2 has its K's first, is not reached for n ≤ 12, and has the child Dv1 K Gk2. Its letters other than K are those of its parent, so the edge falls in no multiset order on letters, and its K is not first. So for every rank of the kinds, a theorem like Theorem M about all words whose K's come first fails on this edge.

*(20 December 2026, #178: [word-families](word-families.md) lists the words reached in both, for every n. For n ≥ 3 they are the n + 8 and n + 11 words seen here. A rank falls along every edge, so both are closed at every level. In the first, the rank uses the level where the runs meet. In the second, every edge between the words listed falls in the order Gk < Gv < Dv < Dk, and Dv1 Gk2 is never reached.)*

## 5. Validation

`python3 -B experiments/small-census/wordmultisets.py` prints `6 of 6 checks PASS`, in about two and a half minutes.

- **corpus.**
  - Of the 70, 50 pass: (i) 29, (ii) 9, (iii) 12. 30 of them have NEED.
  - All 50 rebuild nf(Fⁿ w) for n ≤ 3, as the size runs of #167 ask before Lemma O.
  - 20 are refused: a head 14, a letter on a word built on the rest 4, a K and letters on an argument 1, a K behind a letter on the rest 1.
- **brute.** For each of the 50, the script takes every word at levels ≤ 3 and length ≤ 4, and every word at levels ≤ 2 and length ≤ 5. Under (iii) it takes only the words whose K's come first. That is 2,616,080 words and 6,964,343 edges. Every child lies below its parent, and under (iii) every child has its K's first.
- **reached.** The words reached for n ≤ 8 number 22,526, with 227,304 edges. Every edge falls, and under (iii) every word has its K's first. The deepest tree has 382 edges, for λx y z.y (λu v.z) (x (x y)) at n = 8.
- **random.**
  - The script draws random rules of 2 or 3 kinds. It keeps 200 rule sets for each of (i), (ii) and (iii), and all of them pass the brute force. The brute force is at levels ≤ 2 and length ≤ 4, or length ≤ 3 with three kinds.
  - Of every tenth refused rule set, 180 of 185 have an edge that does not fall in the order alone.
- **mutations.**
  - The mutations are those of `wordweights.py`, applied to six of the 50. Four are from the 41, and two are λx y z.y (λu.z) (x (x y)) and λx y z u.y (x (x y)) (λv.z).
  - 190 mutations meet the conditions, and all pass the brute force.
  - 154 are refused, and the order alone fails on 142 of these.
- **left.** Both are refused. In the first, 55 of the 190 edges reached for n ≤ 12 put letters in, and exactly these 55 do not fall. In the second, none of the 327 reached edges puts letters in, and every one falls in the order Gk < Gv < Dv < Dk. A search of the words whose K's come first, at levels ≤ 2 and length ≤ 3, finds Dk1 Gk2 → Dk1 Dk0 Gk1 Gk2 and Dv1 Gk2 → Dv1 K Gk2.

The default checks of `wordproc.py`, `wordlevels.py`, `wordchains.py` and `wordweights.py` pass unchanged. `scripts/reproduce.py` passes from a clean clone of the commit.

The run over files takes the 286 lines of the run of #173 in under a second (§3).

## 6. Failed and inconclusive attempts

- **The left check as first written.** It asked, for each of the last two, for a reached edge whose child keeps more letters than its parent. That holds for the first, and fails for the second, whose reached edges all fall in some order of its kinds. The first full run reported this as a FAIL. The check now tests what the note claims, for each process separately.
- **An invariant for the second (scratch, not in the script).** One guess was this: after Dv_k or Gv_k, the next letter other than K has level at most k, and after Dk_k at most k + 1. Every word reached for n ≤ 12 meets it, and on the words that meet it the order Gk < Gv < Dv < Dk falls. But it is not closed under children: Dk2 Gk1 has the child Dv0 Dk1 Gk2 Gk1. So it proves nothing.
- **Orders of the kinds (scratch).** Of the 24 orders of the four kinds of the second, 3 make every edge reached for n ≤ 12 fall: Gk < Gv < Dv < Dk, Gv < Dv < Gk < Dk and Gv < Gk < Dv < Dk. For the first, both orders fail on the 55 edges that put letters in, as they must.

## 7. Limits

- Not reviewed. Theorem M is about the processes of `wordproc.py`. Lemma U rests on their symbolic head normal forms, which are checked against NbE only for small n. Here each of the 50 rebuilds nf(Fⁿ w) for n ≤ 3.
- NEED comes from `need.py`, which is not reviewed.
- The brute force covers short words only. It tests the proof and does not replace it.
- The conditions are sufficient, not necessary. They ask for heads at X. In the random rules, 5 of the 185 refused rule sets that were tested pass the brute force with the order alone, and so do 12 of the 154 refused mutations.
- The run over files reads the output of `wordlevels.py --from`, which is not committed. The commands of [repeated-kinds](repeated-kinds.md#commands) produce it.
- Nothing new is settled through size 14, since #171 settles every operator.

## 8. Implications and next question

- **What #177 asked.** An argument at every level for the passing processes. All 34 with NEED now have one, and so do 34 of the 36 without NEED. Through Lemma O, the 34 with NEED have infinitely many closed fixed classes by a route that does not use Lemma 4 of #166. The routes are not reviewed.
- **What it settles.** Nothing new through size 14, since #171 settles every operator. 8 operators gain a mechanical route to infinitely many classes, and 99 local processes gain a second route.
- **Beyond the corpus.** The conditions read the rules and the root words only. So they apply at any size, to any operator that `wordproc.py` derives, at no cost.
- **What it leaves.** Two passing processes, neither with NEED. So closing them would give normal forms, but no classes through Lemma O. *(20 December 2026, #178: over all 1,034 derived processes, [derived-corpus §5](derived-corpus.md#5-the-last-two) leaves two more, both with NEED. In each, a reached child puts letters in, as in the first here.)* *(Later that day: [word-families](word-families.md) closes both here, and the first of those two.)*

**Next question:** is there a set of words that holds the roots of λx y z u.y (λv.y) (x (x z)), is closed under children, and has every edge falling in the order Gk < Gv < Dv < Dk? Its trees have n + 11 words for 3 ≤ n ≤ 12, so the words reached have a short description with the levels as parameters. For λx y z u.y y (x (x (λv.z))), the order must use where the letters sit, not only which letters a word holds, for instance the level b where the run of Dk meets the run of Gk (§4). *(20 December 2026, #178: yes. [word-families §4](word-families.md#4-l2) gives such a set, the words reached for every n. For the first, [word-families §3](word-families.md#3-l1) gives a rank that uses the level where the runs meet.)*

## Commands

```sh
python3 -B experiments/small-census/wordmultisets.py
python3 -B experiments/small-census/wordmultisets.py --operator 'λx y z.y (λu.z) (x (x y))'
python3 -B experiments/small-census/wordmultisets.py --from LEVELS-0.tsv … LEVELS-7.tsv
```

- The first runs the six checks and prints `6 of 6 checks PASS`.
- The second prints the rules, the verdict, NEED, the brute force, and the edges and depths for n ≤ 8 of one operator. For a refused operator, it counts the reached edges that keep every letter of their parent, and those whose child arises from its parent by putting letters in.
- The third reads the lines that the run over files of [repeated-kinds](repeated-kinds.md#commands) writes, and adds the verdict to each line.
