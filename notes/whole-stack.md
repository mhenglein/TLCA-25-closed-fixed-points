# Whole stack

23 December 2026 · [Issue #186](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/186) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/186#issuecomment-8006769325) · base 241812d · [script](../experiments/small-census/wholestack.py)

**Status: not reviewed.** Q001 stays open. Lemma Y is an ordinary proof about the reading of [word-processes §1](word-processes.md#1-derivation). Corollary Y feeds it to the front closure and Lemma Z of [front-counts](front-counts.md) (#184), which are not reviewed either. Lemma Z still rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which is cited and not reproved. The script imports `severalwords.py`, and through it the scripts that it loads, all unchanged. Nothing new is settled. Every process that the check accepts was already closed at every level, by Theorem M or by [word-families §4](word-families.md#4-l2), and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

#186 asks whether a front closure that tracks counts on the first two entries of the stack can cover the 48 head-X word processes that [several-words](several-words.md) (#185) does not reduce. This note covers all 48 without such counts, by the third outcome that the issue allows: a further reduction.

- **The whole stack (§1).** In all 48 the stack holds at most H = 2 entries when a letter is read, by Lemma Q, and every letter takes at least 2 words. So every letter takes the whole stack.
- **Lemma Y (§2).** In 24 of the 48, every letter builds only on its first taken word or on the rest. Let P₁ be the one-word process with the same rule words, in which every letter takes only its first word.
  - (a) Unless a word has the *factor* of the lemma, the children of the word in P are its first children in P₁, in order. The factor is a letter, before the first stop, that is followed by as many K's as it has rule words and then by a letter at level ≥ 1.
  - (b) The letter of a factor clears the stack of P. So the children in P of a word are those of its suffix after the last factor, and by (a) they are the first children of that suffix in P₁.
- **Corollary Y (§3).** If Lemma Z accepts the front closure of P₁, then the rank of Theorem L, with the weights of P₁, falls along every edge of every tree of P. So every tree of P is finite.
- **The count (§4).** Lemma Z on the front closure of P₁ accepts the 20 closed processes among these 24 and refuses the 4 unbounded ones. The 20 are:
  - 8 of case (i), 8 of case (ii) and 3 of case (iii) of [Theorem M](letter-multisets.md#2-theorem-m);
  - [L2](word-families.md#4-l2) = λx y z u.y (λv.y) (x (x z)).

  16 of the 20 have NEED.
- **Two taken words (§5).** In the other 24 a letter builds on two taken words. None of them builds a rule word on the rest. They are case (i) of Theorem M, whose proof reads letters that take several words directly, so they need no check.

So each of the 48 is accepted by the check after Lemma Y, refused by it and unbounded, or closed by Theorem M (i) with no rule word on the rest.

## 1. The whole stack

The reading is that of [several-words §1](several-words.md#1-lemma-j). The stack starts empty.

- A stop, a letter at level 0 other than K, returns the rest after it, followed by the stack.
- A letter x at level k ≥ 1 that takes s(x) words takes the first s(x) entries, with an empty word for each one missing. It pushes its n(x) rule words in front of the rest of the stack. Each is built at level k, on the rest or on one of the taken words.
- K takes one entry and pushes nothing.

In each of the 48, every head is X, no letter pushes more words than it takes, and no letter has more than two rule words. So by [Lemma Q](several-words.md#2-lemma-q) the stack holds at most H = 2 entries whenever a letter is read. Every letter other than K takes 2, 3 or 4 words.

Say that a letter x *takes the whole stack* if s(x) ≥ H. Such a letter takes every entry, and the stack after it holds exactly its n(x) rule words. In all 48 every letter takes the whole stack.

## 2. Lemma Y

Let P be a process in which every head is X, no letter pushes more words than it takes, and every letter takes the whole stack. Suppose also that every letter builds rule words only on its first taken word or on the rest.

Let P₁ have the same letters and rule words, with every letter taking one word. A rule word built on the first taken word in P is built on the word taken in P₁, and one built on the rest is built on the rest. K is unchanged. So n(x) is the same in P and P₁.

**The factor.** Say that a word W has the factor if, before its first stop, some letter x other than K is followed by m ≥ n(x) K's and then by a letter at level ≥ 1. Here m counts all the K's that follow x.

**Lemma Y.**

- (a) If W has no factor, the children of W in P are the first children of W in P₁, in order.
- (b) Let W = U x K^m R, where U holds no stop, x is a letter other than K, m ≥ n(x), and R is empty or begins with a letter other than K. Then the children of W in P are those of R.

So if W has the factor, let R be its suffix that begins with the letter after the last factor. Then the children of W in P are those of R, and they are the first children of R in P₁.

*Proof.* (a) Read W in P and in P₁ side by side, up to the first stop. Two things hold:

- before each letter, the stack of P is a prefix of the stack of P₁;
- before each letter at level ≥ 1, the stack of P is empty only if no letter other than K has been read yet, and then the stack of P₁ is empty too.

Both hold at the start, where both stacks are empty. Then:

- **K.** It takes the first entry of each stack, or nothing from an empty stack. If the stack of P is not empty, both take the same entry. If it is empty, P₁ may lose an entry. Either way the prefix stays a prefix, and the second point is unchanged.
- **A letter x other than K, at level ≥ 1.** In P, x takes the whole stack. Its first taken word a is the first entry of the stack of P, or ε if that is empty. The stack after x holds the n(x) rule words of x, each built on a or on the rest.

  In P₁, x takes the first entry of its stack, or ε. If the stack of P is not empty, that entry is a, since the stack of P is a prefix. If it is empty, the second point says that x is the first letter other than K and the stack of P₁ is empty too, so x takes ε in both.

  So x pushes the same n(x) words in both readings. The stack of P₁ after x is those words followed by the rest of its stack, so the prefix holds.

  The stack of P now holds n(x) entries, and each K after x takes one. A letter at level ≥ 1 that follows these K's comes after fewer than n(x) of them, since W has no factor. So the stack of P is not empty before it.

At the first stop, the children are the rest after the stop followed by the stack, in both readings. If there is no stop, they are the stack. So the children in P are the first children in P₁.

(b) U holds no stop, so the reading reaches x. x takes the whole stack and pushes n(x) words. The first n(x) of the m K's take them, and the others take nothing from the empty stack. So the stack after x K^m is empty, as at the start. The reading then goes through R exactly as the reading of R alone, with the same stacks and the same rests, so the children are the same.

For the last part, let x be the letter of the last factor. Then W = U x K^m R as in (b): U holds no stop, since x lies before the first stop. A factor of R would lie before the first stop of R, which is that of W, and after x. There is none, since the factor at x is the last. So (a) applies to R. ∎

**Examples.** In λx y z u.y z (x (x z)), Dv and Gv take 2 words. Each pushes two words built on its first word: the word itself, and the word with Dv one level lower in front of it.

- **Why (a) gives only the first children.** Read Dv₁ Dv₁. In P the first Dv₁ pushes ε and Dv₀. The second takes both, builds on ε, and pushes ε and Dv₀ again. The children are ε and Dv₀. In P₁ the second Dv₁ takes only ε, so the old Dv₀ stays on the stack, and the children are ε, Dv₀ and Dv₀. The extra child comes last. This is the obstacle of [several-words §5](several-words.md#5-the-other-48).
- **Why (b) is needed.** Read Dv₁ Dv₁ K K Dv₁. In P the two K's clear the stack, so the children are those of Dv₁: ε and Dv₀. In P₁ the stack before the last Dv₁ still holds the old Dv₀. The last Dv₁ takes it and builds on it, so the children are Dv₀ and Dv₀ Dv₀.

## 3. Corollary Y

**Corollary Y.** Let P be as in §2, and suppose Lemma Z accepts the front closure of P₁, taken with the roots of P. Then every tree of P is finite.

*Proof.* P₁ is a one-word process in which every head is X, with the steps of P. Let 𝓡 be the set of normal words whose letters at level ≥ 1 lie in the front closure of P₁, as in [front-counts §1](front-counts.md#1-front-entries-and-lemma-g). Lemma Z checks (S), (NT) and (SC) on the closure. So by Lemma Z on the front closure and [Theorem G](front-counts.md#2-the-check-on-the-front-closure), the rank of [Theorem L](look-ahead-weights.md#4-theorem-l) falls along every edge of the normal tree of P₁ from a word of 𝓡. By Lemma G, 𝓡 holds the normal word of every root of P.

For a word W, let V(W) be the normal word of nf(W), as in [normal-folds §1](normal-folds.md#1-lemma-n), and let ρ(W) be the rank of V(W). By induction down a tree of P, we show two things for every word W that the tree reaches: V(W) lies in 𝓡, and ρ(C) < ρ(W) for each child C of W in P.

Let W be such a word, with V(W) in 𝓡. Let W′ be the suffix R of Lemma Y if W has the factor, and W itself if not. When W′ is W, the first three points below are clear.

- **V(W′) is a suffix of V(W).** Write W = U x K^m W′ as in Lemma Y, and nf(W′) = (c, V(W′)). Reductions inside a suffix are reductions of the whole word. So W reduces to U x K^(m+c) followed by the letters of V(W′) with their K's. x lies before the first stop, so its level is at least 1, and m + c ≥ n(x). So x K^(m+c) reduces to K's, which go to the left, and every later reduction also lies to the left of V(W′). Normal forms are unique, so V(W′) is a suffix of V(W).
- **V(W′) lies in 𝓡.** A suffix of a normal word is normal, and it has no other letters.
- **ρ(W′) ≤ ρ(W).** The weight of a letter depends only on the letters after it, so each letter of V(W′) weighs the same there as in V(W). The top level of a suffix is at most that of the word.
- **The children fall below W′.** By Lemma Y, the children of W in P are first children of W′ in P₁. By [Lemma N](normal-folds.md#1-lemma-n), their normal words are children of V(W′) in the normal reading of P₁. So they lie in 𝓡 by Lemma G, and their ranks are below ρ(W′) by Theorem G.

So ρ(C) < ρ(W′) ≤ ρ(W). The ranks are pairs of natural numbers, compared from the first, so every path down a tree of P is finite. Each word has finitely many children, so by König's lemma every tree of P is finite. ∎

So by Lemma U of [word-processes §1](word-processes.md#1-derivation), Fⁿ w has a normal form for every n. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes.

P₁ is not derived from an operator. Corollary Y uses only the rules of P₁, its steps, and the roots of P, which is all that Lemma G, Theorem G and Lemma Z read. [several-words §3](several-words.md#3-the-check-on-the-reduced-processes) uses its reduced processes in the same way.

## 4. The count

| Theorem M | Rule words on the rest | Lemma Z on the front closure of P₁ |
| --- | --- | --- |
| (i) | none | accepts 8 |
| (ii) | some | accepts 8 |
| (iii) | some | accepts 3 |
| L2 | some | accepts 1 |
| unbounded | some | refuses 4 |

- **The front counts.** They are {0} in 18 processes and {0, 1} in 4. In the other 2, λx y z u.y (λv.z) (x (x z)) and λx y z u.y (λv.z) (x (x y)), the counts do not close, and the closure takes every count. A closure has at most 250 size-change graphs, in L2.
- **The unbounded ones.** The size-change test fails in all 4: λx y z u.y y (x (x z)), λx y z u v.y y (x (x z)), λx y z u.y y (λv.x (x z)) and λx y z u.y (λv.x (x z)) y. In each, the recursion of the weight meets a call that it is already making, at w(Dv₁ | Gv₂) in the first three and at w(Dk₁ | Dv₂) in the last.
- **L2.** P₁ has the letters Dk and Gk, with one rule word each, and Dv and Gv, with two each. The front closure is Dk, Dv, Dv/1, Gk, Gv and Gv/1, with the front counts {0, 1}. Corollary Y gives a second proof that every tree of L2 is finite, after Theorem L2 of [word-families §4](word-families.md#4-l2).
- **Case (iii).** The check accepts the 3 of case (iii) here. It refuses the 5 of case (iii) among the processes that several-words reduces ([several-words §4](several-words.md#4-the-count)).

**Where else Lemma Y applies.** In 187 of the 269 processes of several-words, every rule word is built on the first taken word or on the rest, so P₁ is defined. In 111 of these, every letter takes the whole stack. They are the 24 here, and 87 that several-words reduces, with H = 0 in 49, 1 in 30 and 2 in 8. Lemma Y gives the 87 a second reduction, which this note does not need.

## 5. The 24 that build on two taken words

None of the 24 builds a rule word on the rest, and all 24 are case (i) of Theorem M. The proof of Theorem M reads letters that take any number of words directly. Under (i), every word on the stack is a string of rule words followed by a fresh empty word. So every child other than the rest after the first stop lies below the word in the multiset order of [letter-multisets §1](letter-multisets.md#1-the-order), and so does that rest. No reduction is needed.

Say that a taken word beyond the first H is *padding*. It is always empty, since the stack holds at most H entries. Leaving out the padding words, the taken words that these letters build on are:

- the first two entries, in 16 processes, each with a letter that builds on both;
- the first entry alone, in 4;
- the second entry alone, in 4.

`severalwords.py` counts a rule word on a padding word as one that builds on it, so its reduction does not apply to the last 8, and neither does Lemma Y as stated. Reading such a rule word as one built on a fresh empty word might let them reduce. That is not needed here, since all 24 are case (i).

So in the derived corpus, no head-X process has a letter that builds on two taken words and also has a rule word on the rest. Counts on two entries, as #186 proposed, would be needed only for such a process.

## 6. Validation

`python3 -B experiments/small-census/wholestack.py` prints `8 of 8 checks PASS` in about 6 seconds. With `--levels 2 --length 4 --reach 8 --words 5000` it prints the same in about 16 seconds.

| Check | Default run | Larger run |
| --- | --- | --- |
| scope | 48 processes: H = 2 and the whole stack in all 48; 24 build on two taken words, none on the rest; P₁ defined in the other 24 | same |
| compare | Lemma Y on 502,560 words with levels ≤ 3 and length ≤ 4, 913,728 children; P₁ has more children in 216,432; 10,224 words have the factor, and without the cut P₁ reads 1,080 of them wrongly; 4,032 words with two factors | 2,001,072 words with levels ≤ 2 and length ≤ 5, 3,660,664 children; 60,032 with the factor, 9,456 read wrongly without the cut; 2,688 words with two factors |
| check | accepts 20: (i) 8, (ii) 8, (iii) 3, L2; refuses the 4 unbounded | same |
| reached | 1,455 words for n ≤ 6, at most 3,000 a tree; 144 of 144 trees whole; none has the factor; the rank falls along every edge in the 120 trees of the accepted | 3,962 words for n ≤ 8, at most 5,000 a tree; 192 of 192 whole; 160 trees of the accepted |
| invariant | Lemma G on 19,844 normal words of the closures, 37,785 entries taken | 93,256 words with levels ≤ 2 and length ≤ 4, 182,372 entries |
| weight | Lemma E on 16,629 normal words; the rank falls along 35,763 edges | 83,914 words, 183,484 edges |
| cycles | 4 of 4 unbounded | same |
| mutants | all four fail | same |

The mutants:

- Lemma Y without the cut of (b) fails in all 24, first λx y z u.y z (x (x z)) at Dv₁ Dv₁ K K Dv₁.
- The cut at the first factor in place of the last fails in all 24, on the words with two factors, first λx y z u.y z (x (x z)) at Dv₁ K K Dv₁ Dv₁ K K Dv₁.
- P₁ with the rule words on the taken word built on the rest fails in all 24, first at Dv₁ Dv₀.
- Lemma Y fails in all 76 processes where P₁ is defined and some letter can take fewer words than the stack holds, first λx y.y (x (x y)) at Dv₁ Dv₁.

The mutants fail on words with levels ≤ 2 and length ≤ 5, except the cut at the first factor, which needs two factors. In the trees of the roots, no word reached has the factor. So (b) is needed for the proof, but no word reached for n ≤ 8 uses it.

`severalwords.py`, `frontcounts.py`, `normalfold.py`, `lookahead.py` and `wordcorpus.py` are unchanged.

From a clean clone of 93ea79d, both runs print `8 of 8 checks PASS`, in 11 and 27 seconds, and the larger run matches the one above line for line. The scripts that `wholestack.py` loads, and the other scripts of small-census, still print all their checks PASS. `scripts/reproduce.py` reports `PASS`, with the formal step `NOT_RUN`, since Lean is not installed. The checkout has no changes before or after. The clean-clone run of this note's final commit is recorded on #186.

## 7. Failed and inconclusive attempts

- **A condition in place of the cut.** The claim proposed to keep the factor out of the words reached, by a condition (NP) on the front closure of P₁: each letter at level ≥ 1 of a rule word that the closure builds is followed by fewer K's than it has rule words, counting the K's of the entry it is built on. (NP) holds in 23 of the 24. It fails in λx y z u.y (λv.z) (x (x z)), of case (i), whose closure takes every count. There Dk has one rule word, Dk one level lower, built on the taken word. Built on an entry with one K, it puts Dk in front of that K, and Dk/1 pushes nothing. Lemma Y (b) needs no such condition. `--process` still prints (NP).
- **The rule words on the rest.** Building the rule words on the taken word on the rest instead fails at once (the mutant `rest`).
- **Counts on two entries.** H1 to H3 of #186 were not tried, since §5 shows that the corpus does not need them.
- **Two gaps in the first version of this note** (commit 93ea79d), repaired here.
  - In §2 the second point of the proof of (a) was stated before every letter other than K. It can fail before the first stop, and the proof uses it only before letters at level ≥ 1.
  - In §3 the normal word of W′ was said to be a suffix of that of W, because the normal form is computed from the right. That passed over the K's pending in front of W′, which join the K's of x. §3 now reduces x K^(m+c) explicitly.
  - Neither repair changes a statement or a count.

## 8. Limits

- The brute force is bounded. The general claims rest on Lemma Y, Corollary Y and the earlier notes.
- Corollary Y applies Lemma G, Theorem G, Corollary N and Lemma Z to P₁, which no operator derives (§3).
- No closure on two entries is built. A process with a letter that builds on two taken words and a rule word on the rest would need one, or another argument. None occurs in the derived corpus.
- The check still refuses the 5 of case (iii) and the two closed by Lemma S among the processes that several-words reduces, and λx y z.y (λu v.y) (x (x z)) among the one-word processes.
- No operator is newly settled.

## 9. Implications and next question

- **What #186 asked.**
  - H1 and H2, counts and payers on two entries, are not needed for the 48. Every letter takes the whole stack. The 24 that build on two taken words have no rule word on the rest, and the other 24 reduce to P₁, where Lemma E holds as it stands.
  - H3 holds for the reduced form: Lemma Z on the front closure of P₁ accepts the 20 closed processes among the 24 that Lemma Y covers.
  - H4 holds: the check refuses the 4 unbounded ones, and the recursion of the weight finds a cycle in each.
  - The third acceptable outcome of #186 holds for 24 of the 48. The other 24 need no check.
- **One check from the rules.** With front-counts and several-words, the check now accepts 389 of the 438 head-X processes: 158 one-word, 211 reduced by Lemmas J and Q, and 20 by Lemma Y. It refuses all 17 unbounded ones. The 32 closed head-X processes that it does not accept are:
  - the 24 of §5, which it does not read and which Theorem M (i) closes;
  - the 5 of case (iii) and the two closed by Lemma S among the processes that several-words reduces;
  - λx y z.y (λu v.y) (x (x z)).

**Next question:** can Lemma Z be refined so that the check accepts the 8 closed head-X processes that it refuses: the 5 reduced processes of case (iii), the two closed by Lemma S, and λx y z.y (λu v.y) (x (x z))?

*(23 December 2026, #187: yes, by [refined-check](refined-check.md). Lemma V uses pairs of adjacent letters and states with two letters of the front. It accepts all 397 closed head-X processes that it reads, and refuses the 17 unbounded ones.)*

## Commands

```sh
python3 -B experiments/small-census/wholestack.py
python3 -B experiments/small-census/wholestack.py --levels 2 --length 4 --reach 8 --words 5000
python3 -B experiments/small-census/wholestack.py --process 'λx y z u.y (λv.y) (x (x z))'
```

- The first runs the eight checks with the defaults and prints `8 of 8 checks PASS`.
- The second runs them with the larger parameters of §6.
- The third prints P and P₁ for one operator, the front closure of P₁, the condition (NP) of §7, the verdict of Lemma Z, and its size-change graphs if it reaches them.
