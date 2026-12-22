# The last process

22 December 2026 · [Issue #179](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/179) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/179#issuecomment-7914878988) and [update](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/179#issuecomment-7955687779) · base 34ae4f9 · [script](../experiments/small-census/lastprocess.py)

**Status: not reviewed.** Q001 stays open. The lemmas are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordmultisets.py`, and through it `wordweights.py`, `wordchains.py`, `wordlevels.py` and `wordproc.py`, all unchanged. Nothing new is settled through size 14, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[word-families](word-families.md#5-the-one-left) (#178) leaves one derived word process through size 14 without an argument at every level:

    F = λx y z.y (λu.y) (x (x (λu.z))), with NEED.

From n = 6 to 9 its trees grow by ratios of 2.9, 4.6, 6.6 and 8.6, so no short list of families is in sight. This note closes it with a weight on words instead.

- **Lemma K (§2).** A map φ drops the letter K. It sends each *tidy* word to a word without K, and the children of the word, in order, to the children of its image. The root is tidy, and so is every child of a tidy word.
- **Lemma C (§3).** A word without K has three kinds of children: the rest after its first stop, one child for each d letter of level ≥ 1 before the stop, and one built from its first few letters.
- **Lemma W (§4).** Each letter gets a weight that depends on the letter and on the few letters after it. The weight Φ of a word is the sum. Along every edge, the top level of the letters falls, or it stays and Φ falls. A d letter weighs 1 more than all that it puts in front of the rest, so its child weighs 1 less.
- **Theorem (§5).** For every n the tree of words of F at level n is finite. So Fⁿ w has a normal form for every n, and Lemma O gives F infinitely many closed fixed classes.
- **The count.** Of the 704 derived processes with NEED through size 14, 694 are now closed at every level. Of all 1,034, 1,017 are. The other 17 have a word that reaches itself or grows past 1,000 letters for some n ≤ 5. None is open.

## 1. The process

The reading is that of [word-families §1](word-families.md#1-the-reading), as `wordproc.py` implements it. The letters of F are Dk_j for j ≥ 0, Gk_j for j ≥ 1, and K. Its rules are in [derived-corpus §3](derived-corpus.md#3-the-85):

- Gk_k takes a and pushes Dk_(k−1) a.
- Dk_k takes a and pushes Dk_(k−1) K Gk_k R, then Dk_(k−1) a, where R is the rest of the word.
- K takes one word and pushes nothing.

Dk0 is a stop and K is not. The words are pushed in front of the stack, in order, so after Dk_k the front word is Dk_(k−1) K Gk_k R. The root at level n is Dk_(n−1).

Two facts drive the proof.

- When K comes right after Dk_j, it drops the word Dk_(j−1) K Gk_j R that Dk_j has just pushed. So a factor Dk_(k−1) K Gk_k acts on the stack like two letters that build nothing on the rest (§2).
- A word built on the rest is finished by a few later letters: the run of Gk after the letter, and the next Dk. So the letters it will get can be read off the word and weighed in advance (§3, §4).

## 2. Lemma K

A word is *tidy* if every K after its first letter sits in a factor Dk_(k−1) K Gk_k, with the levels as shown. A first K can be followed by anything.

The letters without K are d_j for j ≥ 0 and g_j for j ≥ 1. Let b_k = g_(k−1) g_k for k ≥ 2, and b_1 = d0 g1. Their rules:

- g_k takes a and pushes d_(k−1) a.
- d_k with k ≥ 1 takes a and pushes b_k R, then d_(k−1) a.
- d0 is a stop.

The image φ(W) of a tidy word W drops a first K, writes b_k for each factor Dk_(k−1) K Gk_k, and writes d_j and g_j for the other letters Dk_j and Gk_j. Factors do not overlap, since each has its K in the middle. For example, φ(K Gk1 Dk1 K Gk2 Dk0) = g1 g1 g2 d0, and φ(Dk0 K Gk1) = d0 g1.

**Lemma K.** Let W be tidy. Then the children of W are tidy, and φ sends them, in order, to the children of φ(W).

*Proof.* Cut W into blocks: a first K, the factors, and the other letters. Read W one block at a time, and φ(W) the letters of the image of each block. After each block the two stacks agree under φ, and the words on the stack of W are tidy and do not start with K. This holds at the start, with both stacks empty. For a word a that does not start with K, φ(Dk_j a) = d_j φ(a).

- A first K takes the empty word ε, since the stack is empty, and pushes nothing. φ drops it.
- A factor Dk_(k−1) K Gk_k with k ≥ 2. Dk_(k−1) takes a and pushes Dk_(k−2) K Gk_(k−1) R′, then Dk_(k−2) a, where R′ starts with the K. The K takes the first of the two and pushes nothing. Gk_k takes Dk_(k−2) a and pushes Dk_(k−1) Dk_(k−2) a. In φ(W), g_(k−1) takes φ(a) and pushes d_(k−2) φ(a), and g_k turns it into d_(k−1) d_(k−2) φ(a).
- A factor Dk0 K Gk1 stops. The children are K Gk1 R, then the stack. In φ(W), the d0 of b_1 = d0 g1 stops, and the children are g1 φ(R) = φ(K Gk1 R), then the image of the stack.
- Any other Dk0 stops, and so does its image d0. A K right after it would make it part of a factor, so its rest R does not start with K, and φ(R) is the rest after d0 in φ(W).
- Any other Dk_k with k ≥ 1 is not followed by K, for the same reason. It takes a and pushes Dk_(k−1) K Gk_k R, then Dk_(k−1) a. Since R does not start with K, φ sends the first word to b_k φ(R), as d_k pushes it. That word is tidy, since its K sits in a factor.
- Any other Gk_k takes a and pushes Dk_(k−1) a, as g_k does.

At the end of the word the children are the stacks, which agree under φ. A rest after a stop is tidy: a K in it after its first letter is a K of W after the first letter, so it sits in a factor, and the factor lies in the rest. ∎

## 3. Lemma C

Let V be a word without K. The *front* of V is its leading run of g letters, followed by its first d letter if that letter has level ≥ 1. A d0 ends the front before it. The *mirror* of letters x₁ … x_q of levels ℓ₁ … ℓ_q is d_(ℓ_q − 1) … d_(ℓ₁ − 1). It reverses the letters and turns each into a d one level lower.

**Lemma C.** Let p be the place of the first d0 in V, or the end of V if it has none. The children of V, in order, are:

1. the rest after the d0 at p, if there is one;
2. for each d_k with k ≥ 1 before p, from the last to the first, the word mirror(front(R)) b_k R, where R is the rest after that d_k;
3. mirror(front(V)), if the front of V is not empty.

*Proof.* Each letter takes the front word of the stack, or ε when the stack is empty, which happens only at the first letter. Follow one word from the moment it is pushed, or taken as ε. Each g that takes it puts a d one level lower in front of it. A d_k′ with k′ ≥ 1 that takes it puts d_(k′−1) in front of it and pushes a new word in front, so no later letter takes it again. So the word b_k R that d_k pushes gets one d in front for each letter of front(R), in order, and becomes mirror(front(R)) b_k R. The ε taken by the first letter becomes mirror(front(V)) in the same way. A d0 at p stops the reading, and the children are the rest, then the stack from the front. Without a d0 they are the stack. The front of the stack holds the word of the last d_k, and the back holds mirror(front(V)). ∎

For example, d3 g2 d1 d0 g1 has four children: the rest g1; d0 g1 d0 g1 from d1; d0 d1 g2 g3 g2 d1 d0 g1 from d3, whose rest has the front g2 d1; and d2 from the front d3.

## 4. Lemma W

**The weight.** A g letter weighs 0, and d0 weighs 1. A letter d_j with j ≥ 1 weighs w(j, s), where s is the front of the rest after it. With m₁ … m_r = mirror(s),

    w(j, s) = 1 + [j = 1] + the weights of m₁, …, m_r in the word mirror(s) b_j R.

Here [j = 1] is 1 if j = 1 and 0 otherwise, and R is the rest after d_j. The weight of m_ℓ depends only on the front of what follows it. For ℓ < r, that is the letter m_(ℓ+1) alone, or nothing if m_(ℓ+1) is d0. For ℓ = r, it is the front of b_j R, which is g_(j−1) g_j s for j ≥ 2 and empty for j = 1. So w(j, s) depends on j and s alone.

**The recursion ends.** Order the pairs (j, s) by two numbers, compared from the first: the top level among j and the levels of s, then j plus the level of the first letter of s, or j alone if s is empty. Each pair whose weight w(j, s) adds up is lower.

- For ℓ < r, m_ℓ and the letter after it are mirror letters, each one level below a letter of s. The top level falls.
- For ℓ = r and j = 1, the front is empty, and the top level falls in the same way.
- For ℓ = r and j ≥ 2, the pair is (ℓ₁ − 1, g_(j−1) g_j s), where ℓ₁ is the level of the first letter of s. The top level stays, and the second number is (ℓ₁ − 1) + (j − 1), down by 2.

Both numbers are natural numbers, so the order is well-founded. The recursion ends, and every weight w(j, s) is at least 1.

**The rank.** Φ(V) is the sum of the weights of the letters of V. The top level t(V) is the largest level of a letter of V, or 0 if V is empty. The rank of V is the pair (t(V), Φ(V)), compared from the first.

**Lemma W.** Let C be a child of a word V without K, as listed in Lemma C.

1. If C is the rest after the first d0, then Φ(C) is Φ(V) minus the weights of the letters up to and including that d0, so Φ(C) ≤ Φ(V) − 1. And t(C) ≤ t(V).
2. If C = mirror(front(R)) b_k R is the child of a d_k with k ≥ 1, then Φ(C) = Φ(d_k R) − 1 ≤ Φ(V) − 1, and t(C) ≤ t(V).
3. If C = mirror(front(V)), then t(C) ≤ t(V) − 1.

So the rank falls along every edge.

*Proof.* The weight of a letter depends only on the letters after it, so a rest R has the same weights in V and in C. That gives 1, since d0 weighs 1. In 2, the letters of b_k weigh [k = 1] together, since g letters weigh 0 and d0 weighs 1. By the definition of w, the letters of mirror(front(R)) weigh w(k, front(R)) − 1 − [k = 1] together. So Φ(C) = w(k, front(R)) − 1 + Φ(R) = Φ(d_k R) − 1. Each letter of mirror(front(R)) is one level below a letter of R, and the letters of b_k have levels at most k, so t(C) ≤ t(V). In 3, each letter of C is one level below a letter of V. ∎

For example, the letters of d3 g2 d1 d0 g1 weigh 13, 0, 2, 1 and 0, so its rank is (3, 16). Its four children have the ranks (1, 0), (1, 2), (3, 15) and (2, 1). The child of d3 has Φ one less than its parent, since no letter comes before d3.

The edge of [derived-corpus §5](derived-corpus.md#5-the-last-two) that puts letters in, Dk1 Dk2 Dk1 Dk0 → Dk1 Dk0 K Gk1 Dk2 Dk1 Dk0, becomes d1 d2 d1 d0 → d1 d0 g1 d2 d1 d0 under φ. The parent's letters weigh 4, 2, 2 and 1, so its rank is (2, 9). The child keeps every letter of the parent, and its rank is (2, 8): its first d1 weighs 2, not 4, since the letter after it changed.

The weights grow fast with the levels. For instance d9 before g9 weighs 7,749,074, and d1 before g9 d9 weighs 660,644 (`--weight`).

## 5. The theorem

**Theorem.** For every n ≥ 1, the tree of words of F at level n is finite. So Fⁿ w has a normal form for every n, and F has infinitely many closed fixed classes.

*Proof.* Take the set of tidy words, with the rank W ↦ (t(φ(W)), Φ(φ(W))) into pairs of natural numbers compared from the first, a well-founded order. The set holds the root Dk_(n−1). By Lemma K it is closed under children, and φ sends the children of each word to the children of its image. By Lemmas C and W the rank falls along every edge. Lemma F of [word-families §1](word-families.md#1-the-reading) then makes the tree at level n finite, and gives Fⁿ w a normal form by Lemma U of [word-processes §1](word-processes.md#1-derivation). F has NEED, so Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes. ∎

The rank of the root Dk_(n−1) is (n − 1, 1) for n ≥ 3. The paths are still long, since Φ can grow each time the top level falls. For n ≤ 9:

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Words reached | 2 | 5 | 10 | 16 | 37 | 108 | 493 | 3,239 | 27,934 |
| Longest path from the root, in edges | 1 | 4 | 6 | 10 | 26 | 78 | 402 | 2,804 | 24,975 |
| Largest Φ of an image | 1 | 2 | 3 | 4 | 12 | 45 | 286 | 2,192 | 20,569 |

## 6. Validation

`python3 -B experiments/small-census/lastprocess.py` prints `6 of 6 checks PASS`, in about 12 s.

- **rules.** `wordproc.py` derives the rules of §1 for F. For n ≤ 9 the root is Dk_(n−1). NEED is yes. The tree of words rebuilds nf(Fⁿ w) for n ≤ 3.
- **image.** Lemma K on every tidy word with levels ≤ 3 and at most 6 letters: 161,962 words, with 512,096 edges read by `wordproc.py`.
- **children.** Lemma C on every word without K with levels ≤ 3 and at most 6 letters: 137,257 words, with 442,728 edges.
- **weight.** On the same words, the identities of Lemma W hold on every edge, and the rank falls. Each of the 12,288 calls behind the 3,261 weights computed goes down in the order of §4.
- **reached.** For n ≤ 9, every word reached from the root is tidy, φ sends its children to those of its image, and the rank of the image falls along every edge. These are the 132,784 edges behind the table of §5.
- **sample.** Lemma C, the identities and the fall on 20,000 random words without K, with levels ≤ 12 and at most 16 letters, seed 1: 77,206 edges. Every call behind the 57,828 weights computed by then goes down.

The checks image, children and weight run over all short words, most of them never reached, so they test the lemmas themselves.

`--levels 4 --length 6 --sample 100000` also passes, in about 40 s. It covers 678,077 tidy words with 2,258,597 edges, 597,871 words without K with 2,022,830 edges, and 100,000 random words with 388,285 edges.

Scratch runs with the script altered show that the checks can fail. With b_1 = g1 g1, image, weight, reached and sample fail. Without the term [j = 1] in w, weight, reached and sample fail. With s in place of the front of b_j R in the last call, the recursion of w does not end.

The clean-clone run is recorded in the result comment on #179. It covers this script, the defaults of `wordfamilies.py`, `wordcorpus.py`, `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`, all from a clean clone of the commit that adds this note.

## 7. Failed and inconclusive attempts

- **Orders that ignore what follows (known).** A reached child can keep every letter of its parent and add more ([derived-corpus §5](derived-corpus.md#5-the-last-two)). So no multiset order on letters, no sum of fixed weights on letters and no simplification order closes F. The weight of §4 escapes this, since a letter's weight depends on the letters after it.
- **Typings (H2 of #179, by hand, inconclusive).** Simple types for the λ-terms of the letters fail at level 3, as the System F scheme of [word-families §7](word-families.md#7-failed-and-inconclusive-attempts) fails at F³ w. They were not pursued once the weight worked.
- **An order from the right (scratch, failed).** Comparing words letter by letter from the right fits the edges tried, but it is not well-founded on words of unbounded length.
- **The letters of the top level (scratch, inconclusive).** Along an edge, the number of letters of the top level never grows. When it stays, the edge leaves a process on a prefix of the word, and no rank for that process was found. The weight of §4 made it unnecessary.
- **The weight (scratch, passed).** The weight of §4 passed its first scratch run, on the trees for n ≤ 9 and on 300 random roots with their trees. No lemma needed repair.

## 8. Limits

- Not reviewed. The lemmas are about the process that `wordproc.py` derives for F. Lemma U rests on its symbolic head normal forms, which are checked against NbE only for small n. Here the tree rebuilds nf(Fⁿ w) for n ≤ 3.
- The rules and the root come from `wordproc.py`. The root is checked for n ≤ 9, and [word-processes §1](word-processes.md#1-derivation) derives it for every n.
- NEED comes from `need.py`, which is not reviewed.
- The checks cover short words, random words and the trees for n ≤ 9. They test the proofs and do not replace them.
- Nothing new is settled through size 14, since #171 settles every operator.

## 9. Implications and next question

- **What #179 asked.** H1 holds: the tree of words of F is finite for every n. The measure sits on the words, not on the stacks, and needs no families. H2 and H3 are no longer needed.
- **The count.** Through size 14, 694 of the 704 derived processes with NEED are closed at every level, so Lemma O gives each of them infinitely many closed fixed classes. #171 already settles them all, so this is a second route. Of the 1,034 derived processes, 1,017 are closed at every level, and 17 have a word that reaches itself or grows past 1,000 letters for some n ≤ 5. None is open.
- **Weights that look ahead.** Orders on letters fail when a child keeps all the letters of its parent. A weight that depends on the letters after each letter can still fall, since the same letter weighs less in a new place. The weight here comes from one demand: a letter that builds a word on the rest weighs 1 more than all that it puts in front of the rest. That demand makes sense in any process in which every letter takes one word and every head is X.

**Next question:** can such a weight be read off the rules of any derived process in which every letter takes one word and every head is X, with a check, as in Theorem M, that its recursion ends? That would close processes whose children put letters in from their rules alone, at any size. *(22 December 2026, #182: in part. [look-ahead-weights](look-ahead-weights.md) folds the K's into the letters before them and reads such a weight off the rules, with a check from the rules that its recursion ends. Of the 83 processes whose folded letters close and all push a word, the check accepts 74, this one among them. It leaves out the 79 in which a folded letter pushes nothing.)*

## Commands

```sh
python3 -B experiments/small-census/lastprocess.py
python3 -B experiments/small-census/lastprocess.py --levels 4 --length 6 --sample 100000
python3 -B experiments/small-census/lastprocess.py --weight 'd3 g2 d1 d0 g1'
```

- The first runs the six checks and prints `6 of 6 checks PASS`.
- The second runs them on more words.
- The third prints the weight of each letter of a word without K, and the children of the word with their ranks.
