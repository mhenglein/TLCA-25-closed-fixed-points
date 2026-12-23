# Derived corpus

20 December 2026 · [Issue #178](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/178) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/178#issuecomment-7895381598) · base 746c3cc · [script](../experiments/small-census/wordcorpus.py)

**Status: not reviewed.** Q001 stays open. Lemma H and the chain of §4 are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordmultisets.py`, and through it `wordweights.py`, `wordchains.py`, `wordlevels.py` and `wordproc.py`, all unchanged. Nothing new is settled through size 14, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[word-processes §4](word-processes.md#4-corpus) derives 1,034 word processes from the normal operators with a nested call x (x S) through size 14. Theorem M of [letter-multisets](letter-multisets.md) closes a process at every level from its rules alone, but it refuses every process whose heads move. This note adds that case, and runs the conditions over all 1,034.

- **Lemma H (§1).** When every head moves, the condition of Theorem M on rule words is enough: every child lies below its parent in the multiset order. No invariants are needed. This is case (iv) of Theorem M.
- **The corpus (§2).** The script derives the 1,034 again from `census.normals`, and 704 of them have NEED. The conditions accept 1,006:
  - (i) 212;
  - (ii) 182;
  - (iii) 16;
  - (iv) 596.

  Each of them is closed at every level, so Fⁿ w has a normal form for every n. 685 of them have NEED, so Lemma O gives them infinitely many closed fixed classes.

  *(24 December 2026, #188: at size 15 the conditions accept 2,036 of the 2,126 derived processes. With Lemma V, Lemma S, and Lemmas I and Y′ of [size-15-words](size-15-words.md), every one that the runs do not find unbounded is closed, and 1,446 of those have NEED.)*
- **Falsification.** For 17 of the 1,034, the tree for some n ≤ 5 has a word that reaches itself or grows past 1,000 letters. The conditions refuse all 17. No process that they accept has such a word for n ≤ 8.
- **The 85 (§3).** For 85 of the 1,034 the invariants of Lemma S do not close, and no note had an argument at every level for any of them. The conditions close 82:
  - 19 by (ii), 4 of them with NEED;
  - 63 by (iv), none with NEED.

  They refuse 3, and all 3 have NEED:
  - λx y z.y y (x (x (λu v.z))). Its tree at level n is a chain of n + 1 words, which closes it at every level (§4).
  - λx y z.y y (λu.x (x (λv.z))) and λx y z.y (λu.y) (x (x (λu.z))). In both, a reached child arises from its parent by putting letters in, as in the first of the two that #177 leaves. So no order on letters closes them (§5).
- **The count.** Of the 704 derived processes with NEED, 692 are now closed at every level:
  - 685 by the conditions;
  - 2 by Lemma S, which the conditions refuse;
  - the 4 chain processes of [passing-processes](passing-processes.md);
  - 1 by the chain of §4.

  Of the other 12, 10 have a word that reaches itself or grows past 1,000 letters. The last 2 are open: λx y z.y y (λu.x (x (λv.z))) and λx y z.y (λu.y) (x (x (λu.z))). *(Later that day, #178: [word-families](word-families.md) closes the first by families of words. So 693 of the 704 are closed at every level, and λx y z.y (λu.y) (x (x (λu.z))) is the one left open.)* *(22 December 2026, #179: [last-process](last-process.md) closes that one too. So 694 of the 704 are closed at every level, and none is open.)*

## 1. Lemma H

The reading and the order are those of [letter-multisets §1](letter-multisets.md#1-the-order). The *head* of a rule moves when the head normal form of the letter has one of the letter's arguments at its head ([repeated-kinds §2](repeated-kinds.md#2-local-processes-and-lemma-l)).

**Lemma H.** Fix a rank of the kinds. Let every kind have a head that moves. Let every letter other than K, in every rule word, lie below its maker: at step −1, or at step 0 with a kind ranked below the maker's. Then M(C) lies below M(W) for every word W and every child C of W.

*Proof.* If W holds K's only, each K takes a fresh word and pushes nothing, so W has no child. Otherwise let c, at position j, be the first letter of W other than K.

- Each K before c takes a fresh word, since the stack is empty, and pushes nothing. So the stack is still empty when c is read.
- If c is a stop, the only child is the rest W_(>j). M(W_(>j)) is M(W) with c taken out, so it lies below.
- Otherwise c has a level k ≥ 1 and takes fresh words. Its head is one of them, so the reading ends at c. The children are the words that the rule of c pushes:
  - P W_(>j), for a rule word P built on the rest. M(P W_(>j)) is M(W) with c replaced by M(P), and every letter of P lies below c.
  - Q followed by a fresh word, which is empty, for a rule word Q built on an argument. Every letter of Q lies below c, which is a letter of W.

By taking out and by replacing (letter-multisets §1), C lies below W in each case. ∎

**Corollary H.** Let F derive a process that meets Lemma H for some rank of its kinds. Then Fⁿ w has a normal form for every n ≥ 1. If NEED also holds, F has infinitely many closed fixed classes.

*Proof.* As for Corollary M, with no condition on the root words. ∎

**What is new.** [repeated-kinds §2](repeated-kinds.md#2-local-processes-and-lemma-l) notes that the reading stops at the first letter other than K when the heads move, and Lemma L′ of [passing-processes §4](passing-processes.md#4-lemma-l-heads-that-move) lists the same children. Lemma L and Lemma L′ compare a child with its parent in the order of [word-processes §2](word-processes.md#2-lemma-m), which reads words from the variable end. That order descends for ever on words of growing length, so these lemmas work inside invariants that must be closed under children. The multiset order is well-founded on all words, so Lemma H needs no invariants. It therefore applies where the invariants do not close, as in 63 of the 85.

## 2. The corpus

The script runs `census.normals` for sizes 1 to 14, keeps the terms with a nested call, and derives a process with `wordproc.py`, as the size runs of word-processes do. Of 750,549 closed normal terms, 19,160 have a nested call, and 1,034 are derived: 1, 6, 22, 73, 230 and 702 at sizes 9 to 14. These are the 1,034 of the size runs, and NEED agrees on each of them.

The classes in the table are those of the size runs of `wordproc.py`, run again at 746c3cc with reach 5 and closure 3. They reproduce the counts of word-processes §4. In each cell, the number in brackets has NEED.

| Class of the size run | All | (i) | (ii) | (iii) | (iv) | Refused |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Closed at every level (Lemma S) | 646 (524) | 183 (76) | 55 (40) | 4 (4) | 402 (402) | 2 (2) |
| Closed at levels ≤ 3 only, or a level step 0 | 286 (163) | 29 (16) | 108 (98) | 12 (6) | 131 (39) | 6 (4) |
| Not closed | 85 (7) | 0 | 19 (4) | 0 | 63 (0) | 3 (3) |
| A word reaches itself, or grows past 1,000 letters | 17 (10) | 0 | 0 | 0 | 0 | 17 (10) |
| All | 1,034 (704) | 212 (92) | 182 (142) | 16 (10) | 596 (441) | 28 (19) |

- **The refused.** The conditions refuse 28. For 12, a rule builds a K and letters on an argument while a rule builds on the rest. For 2, a rule builds a K behind a letter on the rest. For 14, a letter may build letters on a word built on the rest. The 28 are:
  - the 17 of the last row;
  - 2 that Lemma S closes, λx y z u.y y (λv.x (x u)) and λx y z u.y (x (x u)) (λv.y);
  - the 4 chain processes of passing-processes, which its chain check closes, all with NEED;
  - the 2 that #177 leaves, without NEED;
  - the 3 of §3.
- **The 286.** The conditions close 280 of them. 149 are those of [letter-multisets §3](letter-multisets.md#3-the-70-and-the-286). The other 131 are under (iv): the 117 local processes whose heads move, which Lemma L closes ([repeated-kinds §4](repeated-kinds.md#4-the-286-operators)), and the 14 of Lemma L′. Lemma H gives each of the 131 a second route.
- **The 646.** Lemma S closes them all, and the conditions give 644 of them a second route.

## 3. The 85

The invariants are read off the words reached for n ≤ 5 ([word-processes §3](word-processes.md#3-invariants-and-lemma-s)). For each of these 85, the closure check finds a child of a word with the invariants that lacks them. An example is Dk2 K K, the child of Gk3 in λx y.y y (x (x (λz u.y))).

- **19 by (ii).** In 16 of them no letter takes an argument. In 2, every letter takes one and no rule builds on it. In the last, the words built on arguments are K's only. Four have NEED:
  - λx y.y y (x (x (λz u.y))) and λx y.y y (λz.x (x (λu v.y)));
  - λx y.y (λz.y) (x (x (λz u.y))) and λx y.y (x (x (λz u.y))) (λz.y).
- **63 by (iv).** None has NEED.
- **3 refused.** All three have NEED. Their kinds are Gk and Dk, every letter takes one argument, and every head is X. With R the rest of the word and a the argument:

| Operator | Gk_k builds | Dk_k builds | Words for n = 1, 2, … |
| --- | --- | --- | --- |
| λx y z.y y (x (x (λu v.z))) | Dk_(k−1) K a | Dk_(k−1) K Gk_k R, then Dk_(k−1) K a | n + 1 |
| λx y z.y y (λu.x (x (λv.z))) | K Dk_(k−1) a | K Dk_(k−1) Gk_k R, then K Dk_(k−1) a | 2, 5, 10, 17, 26, 38, 53, 71, 92 |
| λx y z.y (λu.y) (x (x (λu.z))) | Dk_(k−1) a | Dk_(k−1) K Gk_k R, then Dk_(k−1) a | 2, 5, 10, 16, 37, 108, 493, 3,239 |

K takes one word and pushes nothing. The first two are refused because a rule builds a K and letters on an argument while a rule builds on the rest. The third is refused because a rule builds a K behind a letter on the rest.

## 4. The chain

Let F = λx y z.y y (x (x (λu v.z))). Its root at level n is Dk_(n−1) K.

- In Dk_j K with j ≥ 1, Dk_j comes first and takes a fresh word, since the stack is empty. It pushes Dk_(j−1) K Gk_j K, built on the rest K, in front of Dk_(j−1) K, built on the fresh word.
- Its head is X, so the reading goes on to the K. The K takes the front word, Dk_(j−1) K Gk_j K, and pushes nothing.
- The word ends there, so the only child is Dk_(j−1) K.
- Dk0 is a stop, so the only child of Dk0 K is the rest K. K takes a fresh word and pushes nothing, so K has no child.

So the tree at level n is the chain Dk_(n−1) K → … → Dk0 K → K, of n + 1 words. Fⁿ w has a normal form for every n. F has NEED, so Lemma O gives it infinitely many closed fixed classes.

No order on letters closes F on every word, which is why the conditions refuse it. With Gk ranked below Dk, Dk1 Dk2 has the child Dk1 K Dk0 K Gk1 Dk2, which puts letters in. With Dk ranked below Gk, Dk1 has the child Dk0 K Gk1. The chain uses the roots instead: each has a K right after its only other letter, and that K drops the word built on the rest.

## 5. The last two

λx y z.y y (λu.x (x (λv.z))) and λx y z.y (λu.y) (x (x (λu.z))) have NEED. In both, a reached child arises from its parent by putting letters in:

- in the first, 56 of the 370 edges reached for n ≤ 8, as K Dk1 Gk2 → K Dk1 K Dk0 Gk1 Gk2;
- in the second, 786 of the 14,099, as Dk1 Dk2 Dk1 Dk0 → Dk1 Dk0 K Gk1 Dk2 Dk1 Dk0.

Such a child keeps every letter of its parent, in order, and has more. So no order closes them in which taking letters out of a word makes it smaller. That rules out the multiset orders on letters, every sum of weights that are not negative, and every simplification order on words.

- In the first, the trees grow slowly: by 3, 5, 7, 9, 12, 15, 18 and 21 words for n = 2 to 9. That suggests a short description of the words reached, with the levels as parameters, as for the chain of §4.
- In the second they grow fast, to 493 words for n = 7 and 3,239 for n = 8.
- The first of the two that #177 leaves, λx y z u.y y (x (x (λv.z))), has rules of a related shape, with two arguments per letter and no K. Its Dk_k builds Dk_(k−1) Gk_k on the rest, and its Gk_k builds Dk_(k−1) on its first argument. In all three, Dk_k builds Dk_(k−1) and then Gk_k on the rest, and Gk_k builds Dk_(k−1) on an argument.

*(Later that day, #178: [word-families](word-families.md) lists the words reached in the first of the two, and in both that #177 leaves, by families with the levels as parameters. That closes all three at every level. The second of the two stays open.)*

*(22 December 2026, #179: [last-process](last-process.md) closes the second as well, with a weight that depends on the letters after each letter. There the edge Dk1 Dk2 Dk1 Dk0 → Dk1 Dk0 K Gk1 Dk2 Dk1 Dk0 above goes from rank (2, 9) to (2, 8).)*

## 6. Validation

`python3 -B experiments/small-census/wordcorpus.py` prints `5 of 5 checks PASS`, in about three minutes on a loaded machine.

- **corpus.** 1,034 derived processes, 704 with NEED. The conditions accept (i) 212, (ii) 182, (iii) 16 and (iv) 596, of which 92, 142, 10 and 441 have NEED. They refuse 28, in the five groups of §2. The script finds the 17 by exploring each refused tree for n ≤ 5, as the size runs do, and checks with `wordproc.py` that Lemma S closes the 2.
- **reached.** For the 1,006 accepted and n ≤ 8: 260,708 words and 769,222 edges. Every edge falls, and no word reaches itself or grows past 1,000 letters. The largest tree has 637 words, for λx y z.z y (x (x (λu v.y))) at n = 8.
- **heads.**
  - For each of the 596 under (iv), every word at levels ≤ 3 and length ≤ 4: 4,399,076 words and 6,431,872 edges. The children are those of the proof of Lemma H, and each lies below its parent.
  - Random rules of 2 or 3 kinds whose heads move, drawn from those of `wordmultisets.py`: 300 rule sets that the conditions accept all pass the brute force, at levels ≤ 2 and length ≤ 4, or length ≤ 3 with three kinds. Of every tenth refused one, 10 of 10 have an edge that does not fall in the order alone.
- **chain.** For λx y z.y y (x (x (λu v.z))): the rules of §3, NEED, and the roots and children of §4 for n and j up to 40. It also rebuilds nf(Fⁿ w) for n ≤ 3.
- **left.** The last two are refused and have NEED, with the edges of §5. The script lists their trees for n ≤ 8.

The size runs at 746c3cc give the classes of §2. In them, every accepted process rebuilds nf(Fⁿ w) for n ≤ 3. Their lines are not committed (§8).

The clean-clone run is recorded in the result comment on #178. It covers this script, the defaults of `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`, all from a clean clone of the commit that adds this note.

## 7. Failed and inconclusive attempts

- **An order on letters for the chain process (scratch).** Both ranks of its two kinds fail on short words (§4). The chain replaces them.
- **An order on letters for the third of §3 (scratch).** With Gk ranked below Dk, 3, 21, 152 and 1,342 edges reached for n = 5 to 8 do not fall. The edges of §5 rule out every such order.
- **The default run as first written.** It checked the reached words and the last two for n ≤ 6. It now goes to n ≤ 8, at a cost of about 20 s.
- **Not tried.** A certificate by types, and a description of the words reached in the first of §5. The second of §5 is not simply typable, since y takes λu.y as an argument.

## 8. Limits

- Not reviewed. Lemma H is about the processes of `wordproc.py`. Lemma U rests on their symbolic head normal forms, which are checked against NbE only for small n. In the size runs at 746c3cc, every accepted process rebuilds nf(Fⁿ w) for n ≤ 3. The 13 operators that exceed the NbE budget at n = 3 all have a word that reaches itself.
- NEED comes from `need.py`, which is not reviewed.
- The brute force covers short words only, and the reached check covers n ≤ 8. They test the proofs and do not replace them.
- Lemma H asks every head to move. In the corpus, the heads of a process all move or are all X (repeated-kinds §2).
- The conditions are sufficient, not necessary. They refuse the chain process of §4.
- The classes of §2 come from size runs whose lines are not committed. The commands of [word-processes](word-processes.md#commands) produce them, in about 8 minutes on four processes. The default run does not need them.
- Nothing new is settled through size 14, since #171 settles every operator.

## 9. Implications and next question

- **What #178 asked.** H1 holds. With case (iv), the conditions close 82 of the 85, and they refuse all 17 whose trees are infinite or unknown. H2 holds, in both of its forms. Of the 3 refused with NEED, one has a tree with an explicit description (§4). The other two need an order that is not a simplification order (§5).
- **The count.** Of the 704 derived processes with NEED through size 14, 692 are closed at every level, so Lemma O gives each of them infinitely many closed fixed classes. #171 already settles them all, so this is a second route. *(Later that day: 693, with [word-families](word-families.md).)* *(22 December 2026: 694, with [last-process](last-process.md).)*
- **Beyond the corpus.** The conditions read the rules and the root words only. So they apply at any size, to any operator that `wordproc.py` derives. Lemma H needs no invariants, so it applies where the invariants do not close.
- **What it leaves.** Four derived processes have no argument at every level: the two of §5, both with NEED, and the two of #177, without NEED. *(Later that day: [word-families](word-families.md) closes three of the four, and leaves λx y z.y (λu.y) (x (x (λu.z))).)* *(22 December 2026: [last-process](last-process.md) closes the fourth.)* *(22 December 2026, #182: [look-ahead-weights](look-ahead-weights.md) gives a second route for both processes of §5, with one check read off the rules.)*

**Next question:** is there a description of the words reached from the root of λx y z.y y (λu.x (x (λv.z))), with n as a parameter, that shows the tree is finite for every n? Its trees grow by 3, 5, 7, 9, 12, 15, 18 and 21 words for n = 2 to 9. *(Later that day: yes, by [word-families §2](word-families.md#2-a4).)*

## Commands

```sh
python3 -B experiments/small-census/wordcorpus.py
python3 -B experiments/small-census/wordcorpus.py --list --sizes 13 14
python3 -B experiments/small-census/wordcorpus.py --from OUT13-1.tsv … OUT13-4.tsv OUT14-1.tsv … OUT14-8.tsv
```

- The first runs the five checks and prints `5 of 5 checks PASS`.
- The second prints one line per derived process of the sizes given, with NEED and the verdict, and a count at the end.
- The third reads the lines that the size runs of [word-processes](word-processes.md#commands) write. It counts the verdicts by the class of each line and by NEED.
