# Normal folds

23 December 2026 · [Issue #183](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/183) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/183#issuecomment-7964899795) · base 859626d · [script](../experiments/small-census/normalfold.py)

**Status: not reviewed.** Q001 stays open. Lemma N is an ordinary proof about the folded reading of [look-ahead-weights](look-ahead-weights.md) (#182), which is not reviewed either. Lemma Z still rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which is cited and not reproved. The script imports `lookahead.py`, and through it `wordcorpus.py` and the scripts that it loads, all unchanged. Nothing new is settled. Every process that the check accepts was already closed at every level, and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

[look-ahead-weights §10](look-ahead-weights.md#10-implications-and-next-question) asks whether Lemma E and the weight of Theorem L extend to folded letters that push nothing, so that one check from the rules covers all 169 one-word head-X processes. The answer is yes for 166 of them: the check accepts the 156 closed ones among them and refuses the 10 unbounded ones. For two of the other three the answer is a precise no, and the third stays open.

A folded letter that pushes nothing acts on the stack like a run of K's, so it can be replaced by them. The normal form that this gives has no such letter. The weight and Lemma Z of look-ahead-weights then read the normal rules with two small changes. Lemma Z accepts 156 of the 169 processes and refuses all 10 unbounded ones. For 2 of the 3 closed processes that it refuses, no weight of this kind can exist.

- **Lemma N (§1).** Let x have n rule words, and let x/m be a folded letter at level ≥ 1 with m ≥ n. Then x/m acts on the stack exactly like 1 + m − n K's.
  - Replacing every such letter, from the right, gives each word a unique *normal form*, in which every letter pushes a word.
  - The normal form sends the children of a word, in order, to the children of its normal form in the *normal reading*. That reading is the folded reading with every pushed entry normalized.
  - This is H1 of #183.
- **The closure (§2).** A normal letter x/m has m < n, so a process has only finitely many: from 0 to 7 in each of the 169.
  - The counts of pending K's close in 151, at 4 or less.
  - In the other 18 the counts grow without bound. But from 11 pending K's on, the letters of the normal form of a rule word no longer change, so taking every count up to 60 is enough.
  - So H2 holds for all 169, the 7 whose folded letters did not close included.
- **Lemma E, Theorem L and Lemma Z (§3)** carry over to the normal reading. The changes are these:
  - a stop ends a front wherever a restart does;
  - (NT) quantifies over the counts that a chain can carry.
- **The count (§4).** Lemma Z on the normal rules accepts 156 of the 169: all 81 of case (i), all 63 of case (ii), 6 of the 8 of case (iii), and 6 of the 7 that earlier notes close by separate arguments.
  - It refuses the 10 unbounded processes, 9 by the size-change test and 1 by (NT).
  - Of the 86 processes that look-ahead-weights leaves out of scope, it accepts 82: 75 of the 77 closed ones among the 79, and all 7 whose counts did not close. So H3 holds for all but 2.
  - The verdicts on the 83 processes in scope before do not change.
- **The obstacle (§5).** (NT) refuses two processes of case (iii), λx y z.y (x (x z)) (λu.y) and λx y z.y (x (x z)) (λu v.y). No check of this kind can accept them, because in each a word of four letters has an infinite tree.
  - In the first, Dv_1 K K Dv_2 has a grandchild in which Gv_1 K K acts like one K, so the grandchild acts like the word itself.
  - Theorem L ranks every word, not only the words reached, so the weight cannot exist there.
  - The roots never reach these words, since Theorem M closes both processes. Nor do the words have their K's first, as the words that Theorem M (iii) ranks do.
- **H4 (§7) fails.** Three naive normal forms each fail Lemma N on a word of four letters. Yet with each of them Lemma Z gives the same 169 verdicts, so none makes it accept an unbounded process.

The third closed process that the check refuses is λx y z.y (λu v.y) (x (x z)), which look-ahead-weights refuses by (NT) too. It is still open.

## 1. Lemma N

The reading, the fold and the folded reading are those of [look-ahead-weights §1–2](look-ahead-weights.md#2-lemma-p). A letter x has n(x) rule words. A folded letter x/m *pushes nothing* if m ≥ n(x). In 79 of the 169 processes such a letter occurs. For instance, Dk in λx y z.y (λu.x (x z)) has no rule word at all, and in λx y z.y (x (x z)) (λu.y), Gv has two rule words, so Gv/2 pushes nothing.

**The reduction.** Let x be at level k ≥ 1 with n = n(x) rule words, followed by m ≥ n K's. The reduction replaces x K^m by K^(1+m−n).

- x takes the front word of the stack, or ε, and pushes its n rule words.
- Then the first n K's take those n words, and the other m − n K's take the next m − n words of the stack, or ε.
- So x K^m takes 1 + m − n words of the stack and leaves nothing, as 1 + m − n K's do. On a shorter stack, both empty it.

In λx y z.y (x (x z)) (λu.y), for instance, Gv_1 K K acts like one K, and Dv_1 K K K does too.

**Lemma N1.** Let W′ come from W = A x K^m B by one reduction. Then the children of W′ are the children of W, in order, each with the same reduction applied to its suffix x K^m B, if it has that suffix.

*Proof.* A word built on a word keeps it as a suffix, with its levels. So each word that the reading of W builds on the rest after a letter of A ends with x K^m B, at the same levels. The same words in the reading of W′ end with K^(1+m−n) B instead.

- If A holds a stop, the children are the rest after it, and then the stack. Each corresponds as stated.
- Otherwise, A leaves the same stack in both readings, up to that suffix. Then x K^m and K^(1+m−n) remove the same entries and leave nothing.
- So B reads the same stack in both. The rests after its letters are equal.
- At a stop in B, or at the end of the word, the children are a rest after a letter of B, and then the stack. These correspond entry by entry. ∎

**The normal form.** A folded word is *normal* if every letter x/m at level ≥ 1 in it has m < n(x). A reduction on a folded word removes a letter x/m at level ≥ 1 with m ≥ n(x). Its 1 + m − n(x) K's then go to one of three places:

- the letter before it;
- the K's pending in front of the word, if x/m comes first;
- nowhere, if the letter just before it is a stop, since the fold drops the K's after a stop.

On a folded word, reducing x K^m, when x has m′ ≥ m K's after it in all, removes x/m′ and leaves 1 + m′ − n(x) K's, as above. For a word W, nf(W) below is the normal form of fold(W), with the K's at the start of W added to those in front.

Each reduction removes a letter, so reductions end. Two reductions that apply to one word commute. This is clear when they are far apart. When y/j comes just before x/m and both apply, either order leaves 2 + j + m − n(x) − n(y) K's for the letter before y. By Newman's lemma, each word W therefore has one *normal form* nf(W) = (c, V): c K's pending in front of a normal word V. The script computes it from the right with a carry (`normalize`). Reductions inside a suffix are reductions of the whole word. So when a rule word is built on an entry (p, U), U can be normalized first, and its K's in front then join p.

For example, Dv_1 Dv_1 K Gv_1 K K Dv_2 folds to Dv_1 Dv/1_1 Gv/2_1 Dv_2. Gv/2 goes and leaves one K, so the normal form is Dv_1 Dv/2_1 Dv_2.

**The normal reading.** It is the folded reading of look-ahead-weights §2, with entries (p, U) whose words U are normal.

- A normal letter x/m at level k ≥ 1 takes the front entry, or (0, ε). It pushes one entry for each rule word left to x/m, and there is at least one, since m < n(x).
- The rule word K^l x₁ K^m₁ … x_r K^m_r is built on the entry (p, U). That entry is (m, R) for a word built on the rest, and the taken entry for one built on the taken word.
- It gives the entry (l + c, N U), where (c, N) is the normal form of x₁/m₁ … x_r/(m_r + p), each x_i at level k plus its step. A letter at level 0 is a stop.
- It gives (l + p, U) if r = 0.
- A stop gives the children R, then the words of the entries. At the end of the word, the children are the words of the entries.

**Lemma N.** For every word W, the children of the normal word of nf(W) in the normal reading are the normal words of the children of W, in order.

*Proof.*

1. **Reduce first.** Reduce W until no reduction applies, giving W*. By Lemma N1 and induction, the children of W* come from those of W by reductions, in order. So the two have the same normal forms, since normal forms are unique. The fold of W* is normal, so it is V, the normal word of nf(W).
2. **Lemma P.** No folded letter of V pushes nothing. So by Lemma P of look-ahead-weights, the children of V in the folded reading are the folds of the children of W*, in order.
3. **Normalize the entries.** Read V in the folded reading and in the normal reading side by side. The claim is that after each letter, each entry of the normal reading is the normal form of the same entry of the folded reading. It holds at the start.
   - A letter builds the same rule words in both readings. It builds them on the same rest, which is a suffix of V and so normal, or on the front entry.
   - Building on the normal form of an entry gives the normal form of building on the entry, as noted above.
   - So the claim holds after the letter. At a stop, both readings give the rest after it and then the stack.
4. So the children of V in the normal reading are the normal forms of the folds of the children of W*, and these are the normal forms of the children of W. ∎

**Corollary N.** nf maps the tree of W onto the normal tree of nf(W), children to children in order. So the two trees are isomorphic as ordered trees, and they are finite together.

## 2. The closure

A normal letter x/m has m < n(x), so a process has at most Σ n(x) normal letters. The script collects those that occur, and the counts of K's pending on entries.

- **Roots.** It starts from the normal forms of the roots, at n = 1, where the letters at step −1 are stops, and at n ≥ 2, where none is.
- **Rule words.** It adds the letters of the normal forms of the rule words left to each letter, built by a letter at level 1 or 2.
  - In all 169 processes, every step of a rule word or a root is −1 or 0 (`scope`). So a letter at level 1 builds its letters at step −1 as stops, and a letter at level ≥ 2 builds no stop. All levels ≥ 2 give the same normal forms.
  - A rule word on the rest gets the m K's of its letter. One on the taken word gets every count that an entry can carry.

    *(23 December 2026, #184: a letter only ever takes the front entry, so a rule word on the taken word needs only the counts that front entries carry. [front-counts](front-counts.md) restricts the closure to them. Its letters lie within these, and in 19 processes they or the counts are fewer.)*
- **Counts.** The counts start at 0 and grow by the K's in front of the new entries.

**Saturation.** A count p of pending K's changes the letters of a normal form only by turning letters into K's. Suppose the rule word has letters x₁ … x_r and p ≥ n(x₁) + … + n(x_r). Then every letter after its last stop is replaced, because the carry stays at least as large as the n of the next letter. Over the 169 processes, the largest such sum is 10. So from 11 pending K's on, the letters of every normal form stay the same, and only the count in front still grows. When the counts reach 60, the script takes every count from 0 to 60, which gives every normal form that any count gives.

- **Letters.** The normal letters close in all 169, with 0 to 7 in each.
  - In 53 there is none. The normal form of every root of these 53 holds stops alone, so each tree is a chain of rests.
  - These include λx y z.y (x (x (λu.z))), whose letters Dk and Gk have no rule word.
- **Counts.** The counts close in 151, at 4 or less. In the other 18 they reach 60:
  - 11 of case (i) among the 79;
  - the 7 of case (ii) whose folded letters did not close in look-ahead-weights.

## 3. Lemma E, Theorem L and Lemma Z on the normal reading

**Lemma E and Theorem L.** Beyond the reading itself, their proofs in [look-ahead-weights §3–4](look-ahead-weights.md#3-lemma-e) need only two facts:

- every letter takes the front entry and pushes at least one;
- (S).

Both hold in the normal reading.

- Every normal letter pushes a word.
- Normalizing a rule word only removes letters and moves K's, so (S) for the rules gives (S) for the normal rules.

So own(y, s), the weight w(y | s) and the rank read the normal entries, and both statements hold as they stand. At the end of the proof of Theorem L, Corollary N takes the place of Lemma P. The rank falls along every edge of the normal tree of nf(W), so the tree of W is finite.

**Lemma Z.** The conditions read the normal rules: for each normal letter, the normal forms of the rule words left to it, built by a letter at level 1 and at level ≥ 2. (S) is checked on the rules. Two things change.

- **Stops.** A stop ends a front, as a restart does ([look-ahead-weights §3](look-ahead-weights.md#3-lemma-e)). So wherever the proof of Lemma Z ends a context at a restart, a stop ends it as well. Three conditions now accept either:
  - (NT)(b): the first rule word of every extender holds a restart or a stop;
  - (NT)(d): the first rule word of every restart holds a restart or a stop, and every letter of it up to that one has step ≤ −1;
  - the calls of kind 2 in (SC): no restart and no stop follows z′ in its block.

  In step 2 of the proof, the context of a letter in a block then still ends inside the blocks, below the top level.
- **Counts.** (NT)(b) quantifies over the counts that a chain of Lemma E can carry. A chain starts at the first rule word of a restart, built with its own K's, and runs through the first rule words of extenders. (NT)(c) and the blocks quantify over the counts on all entries.

The graphs of (SC) are read off the same normal forms:

- for a call of kind 1, with the letter's own K's;
- for a call of kind 2, with the count of the chain that the first rule word of y starts.

Where look-ahead-weights allowed both outcomes for a letter at step −1, the two builder levels now give the exact one.

**Corollary.** Suppose (S), (NT) and (SC) hold on the normal rules of a one-word head-X process. Then for every n the tree at level n is finite, and Fⁿ w has a normal form. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes.

## 4. The count

| Processes | All | In scope before | Accepted before | Accepted now | Refused now |
| --- | ---: | ---: | ---: | ---: | ---: |
| Theorem M, case (i) | 81 | 17 | 17 | 81 | 0 |
| Theorem M, case (ii) | 63 | 45 | 45 | 63 | 0 |
| Theorem M, case (iii) | 8 | 6 | 6 | 6 | 2 |
| Closed by separate arguments | 7 | 7 | 6 | 6 | 1 |
| Unbounded | 10 | 8 | 0 | 0 | 10 |
| **Total** | **169** | **83** | **74** | **156** | **13** |

"Before" is look-ahead-weights: its scope and its verdicts.

- **Accepted.** Of the 156, 88 have NEED, against 64 of the 74 before. The 82 newly accepted are:
  - the 75 closed processes among the 79 with a letter that pushes nothing: 64 of case (i) and 11 of case (ii);
  - the 7 whose folded letters did not close.
- **The unbounded ones.** The size-change test refuses 9 of the 10, and (NT) refuses λx y z.y y (λu v.x (x z)).
  - The two that were out of scope, λx y z.y (λu.x (x z)) (λu.y) and λx y z.y (λu v.x (x z)) y, fail the size-change test.
  - λx y z.y (λu.x (x z)) y now passes (NT). Its chains carry one pending K, and with it the block of Gv is Dv/1, a restart. It fails the size-change test instead, by a loop at (Gv/1, Dv).
  - In each of the 10, the recursion of the weight meets a call that it is already making (`cycles`).
- **The closed ones refused.** (NT) refuses all three:
  - the two of case (iii) in §5;
  - λx y z.y (λu v.y) (x (x z)), for the reason that look-ahead-weights §6 gives. On the 9,816 edges between its normal words with levels ≤ 3 and length ≤ 3, the recursion still ends and the rank falls (`check`).
- **The verdicts on the 83 in scope before** do not change (`check`).
- **Graphs.** The closure of size-change graphs never needs more than 424 of them, as before (`check`).

## 5. The obstacle

**The first process.** Take λx y z.y (x (x z)) (λu.y). Its rules are:

- Dv has three rule words: Dv Dv at step −1 on the taken word, K on the rest, and K Gv at step 0 on the rest;
- Gv has two: Dv at step −1 on the taken word, and K on the rest.

Read W = Dv_1 K K Dv_2:

1. Dv_1 takes ε. It pushes Dv_0 Dv_0, two stops built on ε. Then it pushes K K K Dv_2 and K Gv_1 K K Dv_2, built on its rest K K Dv_2.
2. The two K's take the first two words.
3. Dv_2 takes K Gv_1 K K Dv_2. It pushes Dv_1 Dv_1 K Gv_1 K K Dv_2, built on that word, and then K and K Gv_2, built on its empty rest.

So C = Dv_1 Dv_1 K Gv_1 K K Dv_2 is a child of W. In C, the first Dv_1 pushes K R on its rest R = Dv_1 K Gv_1 K K Dv_2, and that word stays on the stack to the end of C. So W′ = K Dv_1 K Gv_1 K K Dv_2 is a grandchild of W. In W′, Gv_1 K K reduces to one K, so W′ reduces to K Dv_1 K K Dv_2 = K W, and K's at the start of a word do nothing. So nf(W′) and nf(W) have the same normal word, Dv/2_1 Dv_2. By Corollary N, the tree of W′ is a copy of the tree of W. So the tree of W holds an infinite path W, C, W′, …

**The second process.** In λx y z.y (x (x z)) (λu v.y), each K of the first process is K K. W = Dv_1 K Dv_2 has the child Dv_1 Dv_1 K K K Dv_2. Dv has three rule words, so Dv_1 K K K reduces to one K, and the child reduces to W itself.

**What this rules out.**

- **No weight on every word.** Theorem L, with a recursion that ends, ranks every word, and so makes every tree finite. Here a tree is infinite, so no weight of this kind can exist, whatever check is used. Indeed, the recursion of the weight meets itself on Dv/2_1 Dv_2 (`obstacle`).
- **Lemma Z must refuse.** Lemma Z gives a weight that ranks every word. So it must refuse both processes, and it refuses them by (NT).
- **The roots never reach these words.** A word reached with this normal form would have an infinite tree, but Theorem M closes both processes. The script checks that the trees of the roots for n ≤ 6 hold no word with this normal form, exploring each tree whole.
- **What a check for them needs.** These words do not have their K's first, and Theorem M (iii) ranks only words whose K's come first ([letter-multisets §2](letter-multisets.md#2-theorem-m)). So a check for these two processes needs an invariant of the words reached.

  *(23 December 2026, #184: the front closure of [front-counts](front-counts.md) is such an invariant, computed from the rules. In both processes its letters are Dv and Gv alone, every front count is 0, and Lemma Z accepts both.)*

## 6. Validation

Each check reports PASS or FAIL. None is SKIPPED or NOT RUN.

| Check | Default run | Larger run |
| --- | --- | --- |
| All ten checks | 10 of 10 PASS, 32 s | 10 of 10 PASS, 265 s |
| `scope` | As in §2 | The same |
| `normal`: Lemma N on every word with levels ≤ 2 in all 169 | Length ≤ 4: 923,440 words agree, 271,388 of them with a folded letter that pushes nothing | Length ≤ 5: 9,435,599 words agree, 2,820,332 of them with such a letter |
| `check`: the verdicts of §4 | As in §4 | The same. For λx y z.y (λu v.y) (x (x z)), 45,984 edges at levels ≤ 2 and length ≤ 4 |
| `children` and `weight`: every normal word of the 156 accepted processes | Levels ≤ 3, length ≤ 3: 94,678 words, 308,296 edges | Levels ≤ 2, length ≤ 4: 365,900 words, 1,211,058 edges |
| `reached`: the trees of the roots of the 156 | n ≤ 6, at most 3,000 words a tree: 13,977 words, all 936 trees whole | n ≤ 8, at most 5,000 a tree: 70,620 words, 1,242 of 1,248 trees whole |
| `cycles` | The recursion meets itself in all 10 unbounded processes | The same |
| `obstacle` | The two words of §5, not reached for n ≤ 6 | Not reached for n ≤ 8 |
| `sample`: random normal words with levels ≤ 12 and length ≤ 12, seed 183 | 3,000 words, 26,796 edges | 20,000 words, 174,305 edges |
| `mutants` | 6 of 6 as expected, as listed below | The same |

The checks `children` and `reached` work as follows:

- **`children`.** In every normal word, each letter pays exactly for own(y, s). The other children are rests after stops, or have a lower top level.
- **`reached`.** The normal form commutes with the children, and the rank falls along every edge.

The checks `normal`, `children` and `weight` run over all short words, most of them never reached, so they test the lemmas themselves.

The mutants:

- **Three naive normal forms**, each of which fails Lemma N:
  - the one that carries m + c − n K's, forgetting that x takes a word itself, fails on λx y z.y (x (x z)) at Dv1 Dv1 K;
  - the one that carries no K's fails at the same word;
  - the one that carries K's past a stop fails on λx y z.y (x (x z)) at Dv1 Dv0 Dv1 K.

  With each of them, Lemma Z gives the same verdicts on all 169 (§7).
- **The 1 of the weight.** Without it, the rank stays put on an edge of λx y z.y (x (x y)).
- **Strict arcs.** With every arc strict, the size-change test accepts the 9 unbounded processes that it refuses.
- **(S).** Without it, the check accepts the rules of the (S) mutant of look-ahead-weights. There, w(Dv2 | Gv2^j) calls w(Dv2 | Gv2^(j+1)) for j = 1 to 40. With (S), the check refuses them.

The clean-clone run is recorded in the result comment on #183. It covers this script with both sets of parameters, `lookahead.py`, the defaults of `lastprocess.py`, `wordfamilies.py`, `wordcorpus.py`, `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`.

## 7. Failed and inconclusive attempts

- **H4 fails.** #183 guessed that a naive normal form would let Lemma Z accept one of the 2 unbounded processes among the 79, and so show what the normal form must keep. Three naive forms all fail Lemma N on words of four letters, yet all three give the same verdicts on all 169. The verdicts do not tell them apart; only Lemma N does.
- **The first closure.** It treated counts that reach 60 as counts that do not close, and refused 18 closed processes. The saturation of §2 replaced it.
- **The first obstacle check** looked for a word that reaches itself exactly. A local prototype found that Dv_1 K K Dv_2 does not reach itself within 5,000 expansions, since its descendants carry extra K's. The check now compares normal forms.
- **Calls through two blocks.** A local prototype replaced (NT) by size-change graphs for the calls that pass two or more blocks. It is not committed, so this result cannot be reproduced from the repository. It gave the same 156 verdicts:
  - it refuses the two processes of §5 by a loop at (Dv/2, Dv), as it must;
  - it refuses λx y z.y (λu v.y) (x (x z)) by a loop at (Dv, Dv/2) with no arc.
- **Not tried.**
  - States that record the second letter of the front, for λx y z.y (λu v.y) (x (x z)).
  - A check restricted to an invariant of the words reached, for the two processes of §5.

## 8. Limits

- **Review.** Not reviewed. Lemma N is short, but it is new, and the carry-over of §3 is argued, not re-proved line by line.
- **Scope.** All 169 one-word head-X processes are now in scope. The other 865 derived processes have a letter that does not take exactly one word, or a head other than X.
- **Refusals.** Lemma Z gives a sufficient condition, so a refusal settles nothing. The 10 unbounded processes are unbounded by the runs of `wordcorpus.py`, not by this check. §5 shows only that no weight of this kind exists for two of the processes.
- **The closure.** It gives every count up to 60 to the 18 processes whose counts saturate, and every count to every word built on a taken word. This can only add letters and graphs, so it is safe, but it may refuse more than it needs to.
- **Cited, not reproved.** The size-change principle, and Newman's lemma.
- **Bounded checks.** The brute-force checks are bounded: the short words, the trees for n ≤ 8, and the random samples.

## 9. Implications and next question

- **What #183 asked.**
  - H1 holds: Lemma N, with a proof and a check on every word of length ≤ 5.
  - H2 holds for all 169, by saturation.
  - H3 holds in part. The lemmas carry over with two small changes. Lemma Z accepts 75 of the 77 closed processes among the 79, and 156 of the 169 in all, and refuses every unbounded one.
  - H4 fails.
  - The issue also asked for a precise obstacle, and §5 gives one for two processes.
- **One check for the one-word head-X processes.** Lemma Z now reads all 169 from their rules. Of the 13 that it refuses:
  - 10 are unbounded;
  - 2 have words with infinite trees that the roots never reach;
  - 1 is λx y z.y (λu v.y) (x (x z)), whose weight holds on the short words checked but which (NT) refuses.
- **Uniform checks.** The normal form and the check are mechanical, so they can run on derived processes beyond size 14 without new arguments.
- **What does not change.** Nothing changes in the count, and #171 settles every operator through size 14 in any case.
- **Ranks on the words reached.** Theorem M (iii) and §5 point the same way. In some processes, only the words reached can be ranked, and a check that ranks every word must miss them.

**Next question:** can Lemma Z be restricted to the letters and fronts of words in an invariant set that is closed under children and holds the roots, such as the words whose K's come first, so that it accepts the two processes of §5?

*(23 December 2026, #184: yes. [front-counts](front-counts.md) restricts the closure to the counts on front entries. Lemma Z on that closure accepts 158 of the 169, the two processes of §5 included, and still refuses all 10 unbounded ones. λx y z.y (λu v.y) (x (x z)) is the only closed one that it refuses.)*

## Commands

```sh
python3 -B experiments/small-census/normalfold.py
python3 -B experiments/small-census/normalfold.py --normal 5 --levels 2 --length 4 --reach 8 --words 5000 --sample 20000
python3 -B experiments/small-census/normalfold.py --process 'λx y z.y (x (x z)) (λu.y)'
```

- The first runs the ten checks with the defaults and prints `10 of 10 checks PASS`.
- The second runs them with the larger parameters of §6.
- The third prints the normal rules of one operator, the counts of pending K's, the verdict of Lemma Z, and its size-change graphs if it reaches them.
