# Several words

23 December 2026 · [Issue #185](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/185) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/185#issuecomment-8004784410) · base 11ed8aa · [script](../experiments/small-census/severalwords.py)

**Status: not reviewed.** Q001 stays open. Lemmas J and Q are ordinary proofs about the reading of [word-processes §1](word-processes.md#1-derivation). The check that they feed is the front closure and Lemma Z of [front-counts](front-counts.md) (#184), which is not reviewed either. Lemma Z still rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which is cited and not reproved. One step goes beyond the letter of the earlier notes: in a reduced process, the K's of a rule word depend on the level at which it is built (§3). The script imports `frontcounts.py`, and through it the scripts that it loads, all unchanged. Nothing new is settled. Every process that the check accepts was already closed at every level, and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

#185 asks whether the check of #184 covers the 269 derived word processes in which every head is X and some letter takes a number of words other than one. This note answers in part, by the third outcome that the issue allows: a reduction to one-word processes.

- **Lemma J (§1).** A letter at level ≥ 1 that takes j ≥ 1 words and builds only on its last one, or on none, acts on the stack exactly like j − 1 K's followed by a letter that takes one word. A letter that takes no word acts like a letter that takes one word and pushes it back last, up to empty words at the bottom of the stack. A letter at level 0 is a stop and takes nothing, so the K's go only before letters at level ≥ 1. Then the image of a word has, in order, the images of its children, followed only by empty words, which have no children.
- **Lemma Q (§2).** Suppose no letter pushes more words than it takes. Then the stack never holds more words than the most rule words of a letter. So a letter that builds only on its i-th word also reduces, with i K's, when that bound is at most i + 1.
- **The count (§4).** The two lemmas turn 221 of the 269 processes into one-word head-X processes: 189 by Lemma J alone and 32 with Lemma Q. On the front closure of the reduced processes, Lemma Z accepts 211 of them:
  - all 99 of case (i) and all 111 of case (ii) of Theorem M that reduce;
  - λx y z u.y y (x (x (λv.z))), the process L1 of [word-families §3](word-families.md#3-l1).

  126 of the 211 have NEED. The check refuses the 3 unbounded processes among the 221. It also refuses the 5 of case (iii) and the two closed by Lemma S.
- **The other 48 (§5).** In 24 of them a letter builds on two of the words it takes. In the other 24 a letter builds on an earlier word while the stack can hold two words, so the letter drops a word that is not empty. They include L2 and 4 of the 7 unbounded processes. Reducing these 24 with K's alone fails the brute force in all 24.

## 1. Lemma J

The reading is that of [word-processes §1](word-processes.md#1-derivation) and of `Process.children` in `wordproc.py`. The stack starts empty.

- A stop, which is a letter at level 0 other than K, returns the rest after it, followed by the stack.
- A letter x at level k ≥ 1 that takes s(x) words takes the first s(x) entries, with an empty word for each one missing. It pushes its rule words in front of the rest of the stack. Each is built at level k, on the rest or on one of the taken words.
- K takes one entry and pushes nothing.

Every head is X. Say that x *builds on* its i-th taken word, counting from 0, if one of its rule words is built on that word.

**The reduction.** Suppose every letter x with s(x) ≥ 1 builds on at most one of its taken words.

- Let i(x) be the index of that word, or s(x) − 1 if x builds on none.
- Let x′ be the letter that takes one word and has the rule words of x, each built on the rest or on the word that x′ takes.
- If s(x) = 0, let x′ take one word and have the rule words of x followed by one more: the empty rule word, built on the word that it takes.

The image φ(W) of a word W puts i(x) K's before each letter x of W at level ≥ 1, and reads x as x′. The reduced process P′ has the letters x′. A rule word of x′ is the image of the rule word of x, so a rule word built at level k puts the K's of one of its letters only if that letter lands at a level k + step ≥ 1.

**Lemma J.** Suppose that i(x) = s(x) − 1 for every letter x with s(x) ≥ 1 that builds on a taken word. More generally, it is enough that the stack holds at most i(x) + 1 entries whenever such an x is read at level ≥ 1. Then for every word W, the children of φ(W) in P′ are, in order, the images of the children of W in P, followed only by empty words.

*Proof.* Read W in P and φ(W) in P′ side by side, letter by letter of W. Before each letter of W, the stack of P′ is the image of the stack of P, followed only by empty words. This holds at the start, where both stacks are empty.

- An empty word at the bottom of a stack changes nothing that a letter takes: taking it gives the same empty word as taking a missing entry.
- K takes the front entry, or nothing, in both.
- Take a letter x at level ≥ 1 with s(x) ≥ 1, and let i = i(x).
  - In P, x takes s(x) entries and builds its rule words on the rest R or on its i-th entry aᵢ.
  - In P′, the i K's take the first i entries, and x′ takes the next one. That is the image of aᵢ, or an empty word where P takes an empty word too.
  - x′ pushes the images of the rule words of x, built on φ(R) or on φ(aᵢ). φ acts letter by letter, and a letter of a rule word lands at the same level in both.
  - If i = s(x) − 1, the rest of the two stacks still correspond. If i < s(x) − 1, the stack of P held at most i + 1 entries, so P took all of them. What P′ leaves below x′ is then only empty words.
- Take a letter x at level ≥ 1 with s(x) = 0. P pushes its rule words in front of the stack. P′ takes the front entry, pushes the images of the same rule words, and pushes that entry back. If the stack of P was empty, P′ may add one empty word at the bottom; otherwise the stacks still correspond.
- At a stop, φ puts no K's before it, and the rest of φ(W) after it is the image of the rest of W. Both readings return the rest followed by the stack.

At the end of the word, or at its first stop, the children are the stacks, with the rest in front at a stop. ∎

Empty words have no children. So φ maps the tree of a word of P onto the tree of its image in P′, up to empty leaves, and each is finite exactly when the other is.

**Example.** In λx y z u.y (x (x u)), Dv takes 3 words and builds on its last one, and Gv takes 2 and builds on its last one. So Dv becomes K K Dv′ and Gv becomes K Gv′. Each rule word Dv₋₁ on the taken word becomes K K Dv₋₁ when it is built at level ≥ 2, and Dv₋₁ alone, a stop, when it is built at level 1.

**Why not before stops.** Read Dv₁ Dv₀ in the same process. In P, Dv₁ takes three empty words and pushes the stop Dv₀. Then Dv₀ is a stop, so the children are ε and Dv₀. With K K before the stop as well, the two K's take Dv₀ before the stop is read, and the only child is ε.

## 2. Lemma Q

**Lemma Q.** Let H be the most rule words of a letter other than K. Suppose n(x) ≤ s(x) for every letter x other than K. Then whenever a letter is read, the stack holds at most H entries.

*Proof.* The stack starts empty. A letter that finds h entries leaves max(h − s(x), 0) + n(x) entries. That is at most h if h ≥ s(x), since n(x) ≤ s(x), and n(x) ≤ H otherwise. K leaves at most h. A stop ends the reading. ∎

So if x builds only on its i-th word and H ≤ i + 1, Lemma J applies to x. In the corpus 32 processes need this. In 26 of them H = 1, and in 6 H = 2. In each the brute force reaches the bound H before such a letter.

## 3. The check on the reduced processes

P′ is a one-word process in which every head is X. Its steps are those of P, which are all −1 or 0. The front closure of [front-counts §1](front-counts.md#1-front-entries-and-lemma-g) builds each rule word at level 1 and at level ≥ 2. It reads P′ as it stands, except that the K's of a rule word depend on the level at which it is built:

- built at level 1, a letter of step −1 is a stop and gets no K's;
- built at level ≥ 2, every letter is at level ≥ 1 and gets its K's, so all levels ≥ 2 still give the same words.

The earlier notes read rule words only through the entries that they build at level 1 and at level ≥ 2, which is `put` in the scripts. That covers Lemmas P, N, E and G, Theorem L, Theorem G and Lemma Z. So these results apply to P′ with that `put`. `severalwords.py` overrides only `put`. This is the one step that goes beyond the letter of those notes, and the brute force of §6 tests it on words and on the trees of the roots.

**Corollary J.** Suppose P reduces, and Lemma Z accepts the front closure of P′, taken with the images of the roots of P. Then every tree of P is finite.

*Proof.* Lemma Z gives (S), (NT) and (SC) on the front closure of P′. So by the corollary of [front-counts §2](front-counts.md#2-the-check-on-the-front-closure), with Theorem G, the rank falls along every edge of the normal tree of every normal word over the front closure. By Lemma G those words include the normal forms of the images of the roots of P, at n = 1 and at n ≥ 2. By [Corollary N](normal-folds.md#1-lemma-n), the tree of φ(W) in P′ maps onto the normal tree of the normal form of φ(W). By Lemma J, the tree of a root W of P maps onto the tree of φ(W), up to empty leaves, children to children. So no tree of P has an infinite path, and every tree of P is finite. ∎

So by Lemma U of [word-processes §1](word-processes.md#1-derivation), Fⁿ w has a normal form for every n. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes.

## 4. The count

By the numbers of words that the letters take, K's 1 included:

| Words | Processes | Closed / other / unbounded | Reduce | With Lemma Q | Accepted | Refused | Not reduced: two words / earlier word |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- |
| (0,1) | 76 | 76 / 0 / 0 | 76 | 0 | 76 | 0 | 0 / 0 |
| (1,2) | 72 | 63 / 4 / 5 | 42 | 6 | 36 | 6 | 12 / 18 |
| (1,2,3) | 43 | 43 / 0 / 0 | 43 | 4 | 43 | 0 | 0 / 0 |
| (1,3,4) | 32 | 30 / 0 / 2 | 14 | 6 | 10 | 4 | 12 / 6 |
| (1,3,5) | 25 | 25 / 0 / 0 | 25 | 6 | 25 | 0 | 0 / 0 |
| (1,4,7) | 15 | 15 / 0 / 0 | 15 | 6 | 15 | 0 | 0 / 0 |
| (1,5,9) | 6 | 6 / 0 / 0 | 6 | 4 | 6 | 0 | 0 / 0 |
| **all** | **269** | **258 / 4 / 7** | **221** | **32** | **211** | **10** | **24 / 24** |

By the verdict of [Theorem M](letter-multisets.md#2-theorem-m):

| Verdict | Reduce | Accepted | Refused | Not reduced |
| --- | ---: | ---: | ---: | ---: |
| case (i) | 99 | 99 | 0 | 32 (24 two words, 8 earlier word) |
| case (ii) | 111 | 111 | 0 | 8 |
| case (iii) | 5 | 0 | 5 | 3 |
| other | 3 | 1 (L1) | 2 (Lemma S) | 1 (L2) |
| unbounded | 3 | 0 | 3 | 4 |

- 30 of the 211 accepted need Lemma Q, L1 among them: there Gk takes two words and builds on the first, and H = 1.
- The 76 processes whose letters take no word all reduce and are all accepted.
- Every process that the check refuses is refused by (NT) or by the size-change test, never by (S).
- The 3 unbounded processes are refused, and in each the recursion of the weight meets a call that it is already making.
- The 5 of case (iii) are refused by (NT) in 4 of them and by the size-change test in λx y z u v.y y (x (x v)). In 3 of the 4, (NT) fails at the folded letter Dv/1, whose first rule word can hold no restart. Theorem M closes all 5 by case (iii).

With [front-counts §4](front-counts.md#4-the-count), Lemma Z on the front closure now accepts 158 of the 169 one-word head-X processes and 211 of the 269 others, and refuses every unbounded process that it reads.

## 5. The other 48

**A letter that builds on two taken words (24, all of case (i)).** In λx y z u.y u (x (x z)), Dv takes 2 words, with the rule words Dv₋₁ on its first word and Dv₋₁ on its second. No string of K's in front of a one-word letter can keep two taken words.

**A letter that builds on an earlier word (24).** In λx y z u.y z (x (x z)), Dv and Gv each take 2 words and push 2: the first taken word, then Dv₋₁ on it. So H = 2, and Lemma Q does not apply. Read Dv₁ Dv₁. The first Dv₁ takes two empty words and pushes ε and the stop Dv₀. The second takes both, builds on ε and drops Dv₀. So the children are ε and Dv₀. With a one-word Dv′ in place of the second letter, Dv₀ stays on the stack, and there are three children.

These 24 are 8 of case (i), 8 of case (ii), 3 of case (iii), [L2](word-families.md#4-l2) and 4 unbounded processes. In each, on some short word, a letter drops a taken word that is not empty and lies behind the word it builds on. A reading that covers them must let a letter take several entries from the front of the stack. The front closure would then track counts on the first J entries, and the chains of Lemma E would pass over letters or merge: hypothesis H2 of #185.

*(23 December 2026, #186: no such reading is needed. [whole-stack](whole-stack.md) shows that every letter of the 48 takes the whole stack. For these 24, read each letter as one that takes only its first word. The children of a word are then its first children in that one-word process, or those of its suffix after the last letter that clears the stack (Lemma Y). Lemma Z on the front closure of the one-word process accepts the 20 closed ones and refuses the 4 unbounded ones. The 24 that build on two taken words build no rule word on the rest, so Theorem M (i) closes them without a check.)*

## 6. Validation

`python3 -B experiments/small-census/severalwords.py` prints `10 of 10 checks PASS` in about 11 seconds. With `--levels 2 --length 4 --reach 8 --words 5000 --sample 20000` it prints the same in about 38 seconds.

| Check | Default run | Larger run |
| --- | --- | --- |
| scope | 269 processes; 221 reduce, 32 with Lemma Q; 24 + 24 do not | same |
| reduce | Lemma J on 224,999 words with levels ≤ 3 and length ≤ 3, 438,818 children, empty words added to 46,029 | 900,200 words with levels ≤ 2 and length ≤ 4, 1,729,874 children |
| invariant | Lemma G on 86,997 normal words, 167,568 entries taken | 267,766 words, 547,736 entries |
| check | accepts 211: (i) 99, (ii) 111, L1; refuses 3 unbounded, 5 of (iii), 2 others | same |
| reached | 13,905 words for n ≤ 6, at most 3,000 a tree; 1,266 of 1,266 trees of the accepted whole | 46,540 words for n ≤ 8, at most 5,000 a tree; 1,688 of 1,688 whole |
| children | Lemma E on 79,381 normal words | 245,686 words |
| weight | the rank falls along 385,558 edges | 1,327,054 edges |
| sample | 3,000 random words, 24,247 edges | 20,000 words, 167,267 edges |
| cycles | 3 of 3 unbounded reduced processes | same |
| mutants | all four fail `reduce` | same |

The mutants, on words with levels ≤ 2:

- K's before stops too fails in 90 of the 139 processes where it differs, first λx y z u.y (x (x u)) at Dv₁ Dv₀.
- A letter that takes no word read as one that drops the word it takes fails in all 76, first λx y.y (x (x y)) at Dv₁ Dv₁.
- The 24 of §5 reduced without the bound of Lemma Q fail in all 24, first λx y z u.y z (x (x z)) at Dv₁ Dv₁.
- A letter of Lemma Q given the K's of its last word fails in 20 of the 32, first λx y z u.y (x (x z)) at Dv₁ Dv₁.

`frontcounts.py`, `normalfold.py`, `lookahead.py` and `wordcorpus.py` are unchanged. The clean-clone run is recorded on #185.

## 7. Failed and inconclusive attempts

- **K's before every letter.** Putting the K's into the rule words without regard to levels would make P′ an ordinary one-word process, with no change to the earlier notes. It is wrong: its K's take entries that a stop would make children (§1). The mutant `always` keeps this version, and it fails Lemma J in 90 processes.
- **Last words only.** Before Lemma Q, the reduction covered only the 189 processes in which every letter builds on its last word or on none.
- **K's without the bound.** Reducing the 24 of §5 with K's alone, as if Lemma Q held, fails the brute force in all 24 (the mutant `nobound`).

## 8. Limits

- The brute force is bounded. The general claims rest on the proofs of Lemmas J and Q and on the earlier notes.
- §3 argues that the earlier results read rule words only through `put`, and does not re-prove them line by line for level-dependent K's.
- The check refuses the 5 of case (iii) and the two closed by Lemma S, which Theorem M and Lemma S close by other means.
  *(23 December 2026, #187: [refined-check](refined-check.md) accepts all 7, with Lemma V on the pair closure of the reduced process.)*
- The 48 of §5 are not covered.
- No operator is newly settled.

## 9. Implications and next question

- **What #185 asked.**
  - H1 holds for the 221 that reduce. In P′, Lemma N of normal-folds replaces a folded letter x′/m that pushes nothing, with the i(x) K's in front of it, by i(x) + 1 + m − n′(x) K's, where n′(x) counts the rule words of x′. That is j(x) + m − n(x) K's, as H1 says, unless x needs Lemma Q. With Lemma J and Corollary N, the normal form commutes with the reading.
  - H2 is not needed for the 221, where every letter of P′ takes only the front entry. It is what the 48 of §5 need, and it stays open. *(23 December 2026, #186: the 48 do not need it either, by [whole-stack](whole-stack.md).)*
  - H3 holds in part: the check accepts 211 of the 262 closed processes, the 210 that Theorem M closes and L1.
  - H4 holds for the 3 unbounded processes that reduce. The other 4 do not reduce.
- **Letters that take no word are no obstacle.** All 76 such processes reduce and are accepted.
- **One check from the rules.** With front-counts, the check now accepts 369 of the 438 head-X processes: 158 one-word and 211 others. It refuses all 13 unbounded processes that it reads. The closed head-X processes that it does not accept are the 44 closed ones among the 48 of §5, the 5 of case (iii), the two closed by Lemma S, and λx y z.y (λu v.y) (x (x z)).

**Next question:** can the front closure track counts on the first J entries of the stack, so that a letter that takes j words reads its entries directly, and Lemma Z covers the 48 processes of §5?

*(23 December 2026, #186: answered without counts on several entries. [whole-stack](whole-stack.md) covers the 24 that build on an earlier word by Lemma Y and the check on a one-word process. The 24 that build on two taken words need no check. With it, the check accepts 389 of the 438 head-X processes and refuses all 17 unbounded ones.)*

## Commands

```sh
python3 -B experiments/small-census/severalwords.py
python3 -B experiments/small-census/severalwords.py --levels 2 --length 4 --reach 8 --words 5000 --sample 20000
python3 -B experiments/small-census/severalwords.py --process 'λx y z u.y (x (x u))'
```

- The first runs the ten checks with the defaults and prints `10 of 10 checks PASS`.
- The second runs them with the larger parameters of §6.
- The third prints the reduction of one operator, the front closure of its reduced process, the verdict of Lemma Z, and its size-change graphs if it reaches them.
