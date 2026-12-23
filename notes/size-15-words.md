# Size 15 word processes

24 December 2026 · [Issue #188](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/188) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/188#issuecomment-8011484174) · base 3bed496 · [script](../experiments/small-census/size15words.py) · [results](../results/size15-words/)

**Status: not reviewed.** Q001 stays open. Lemma I is an ordinary proof about the reading of [several-words §1](several-words.md#1-lemma-j). The other results that this note applies are not reviewed either: Lemmas U, S and O of [word-processes](word-processes.md), Theorem M with case (iv) of [derived-corpus](derived-corpus.md), Lemma V of [refined-check](refined-check.md), and the NEED certificates of `need.py`. The script imports `refinedcheck.py`, and through it the scripts that it loads, all unchanged. No other note or branch records verdicts at size 15, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) stops at size 14.

## Result

[#188](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/188) asks whether Theorem M or Lemma V closes every word process of size 15 that the runs do not find unbounded. The answer is **no** for those two checks alone: 8 processes pass neither. With Lemma S and a new family of words, Lemma I, **every** derived process of size 15 that the runs do not find unbounded is closed at every level.

- **Enumeration (§1).** `census.normals` lists all 2,369,982 closed normal terms of size 15, in 17 seconds and 0.9 GB. 58,285 of them have a nested call x (x S) with x not free in S, and `wordproc.py` derives a word process from 2,126.
- **Theorem M (§2).** It accepts 2,036:
  - (i) 425;
  - (ii) 292;
  - (iii) 25;
  - (iv) 1,294.

  It refuses 90, every one of them head-X. The runs find 35 of the 90 unbounded: in 31 a word reaches itself, and in 4 a word grows past 1,000 letters, for some n ≤ 5.
- **Lemma V (§3).** It reads 736 of the 832 head-X processes. It accepts all 705 of those that the runs do not find unbounded, and refuses the 31 unbounded ones that it reads. Among the 90 that Theorem M refuses, it accepts 47.
- **The eight (§4).** In 12 of the 90, a letter builds letters both on a taken word and on the rest. No reading of Lemma V covers that shape. 4 of the 12 are unbounded. Of the other 8:
  - Lemma S, the invariants of `wordproc.py`, closes 4;
  - Lemma I (§5) closes the other 4: λx y z u.y z (x (x u)) y, λx y z u.y y (x (x u)) z, λx y z u.y (x (x z)) u y and λx y z u.y (x (x z)) y u.
- **Lemma I (§5).** In those four, every word that the root reaches is ε, Dvₖᵐ or Gvₖ Dvₖᵐ, with all its letters at one level k. The children of each are known in closed form, and (k, m, g) falls along every edge, where g = 1 if Gv is present. The tree at level n has 3·2ⁿ⁻¹ − 1 words.
- **NEED (§6).** `need.py` certifies NEED for 1,474 of the 2,126 processes. 1,446 of these are closed at every level, so Lemma O gives each of their operators infinitely many closed fixed classes. The other 28 are among the 35 unbounded processes.

## 1. Enumeration

`census.normals(15, 0)` builds every closed normal term of size 15, caching every smaller size and context that it uses. The script counts the terms again with the same recurrence, without building them, and both give 2,369,982. The recurrence gives 563,907 at size 14, as in #171. Listing the size-15 corpus with `wordcorpus.py --list --sizes 15` takes 17 seconds and 0.9 GB. The checks of `size15words.py` take 52 seconds and 3.9 GB, since they also load the readings.

| Size | Closed normal terms | With a nested call | Derived |
| ---: | ---: | ---: | ---: |
| 13 | 138,606 | 3,595 | 230 |
| 14 | 563,907 | 14,262 | 702 |
| 15 | 2,369,982 | 58,285 | 2,126 |

The counts for sizes 13 and 14 are those of [word-processes §4](word-processes.md#4-corpus) and `wordcorpus.py`.

`wordproc.py` refuses the other 56,159 operators with a nested call. The most common reasons are:

- x occurs outside a nested call (22,696);
- a call of level n − 1 is applied to arguments (9,742);
- F binds fewer than two variables (8,901).

So the existing code lists size 15 whole. Hypothesis H1 holds, and no streaming variant is needed.

## 2. Theorem M and the unbounded runs

The conditions of Theorem M, with case (iv) for heads that move, are those of `wordcorpus.py`.

| Verdict | Processes | With NEED |
| --- | ---: | ---: |
| (i) | 425 | 171 |
| (ii) | 292 | 198 |
| (iii) | 25 | 19 |
| (iv) | 1,294 | 1,009 |
| refused | 90 | 77 |

Every head of the 90 is X. Theorem M refuses them for three reasons:

- 43 because a letter may build letters on a word built on the rest;
- 42 because a rule builds a K and letters on arguments, and a rule builds on the rest;
- 5 because a letter builds a K behind a letter on the rest.

The unbounded runs are those of the corpus. They explore the tree for each n ≤ 5, with a cap of 20,000 words. They find 35 of the 90 unbounded:

- In 31 a word reaches itself, so the tree at that level is infinite.
- In 4 a word grows past 1,000 letters. This does not prove that the tree is infinite. The four are λx y z.y y z (x (x (λu.z))), λx y z.y (λu.y) z (x (x z)), λx y z.y (λu.x (x z)) (λu v.y) and λx y z.y (λu v.x (x z)) (λu.y). In the second, the tree at n = 2 has 7 words, all of at most 2 letters, and a word at n = 3 passes 1,000 letters.

## 3. Readings and Lemma V

Lemma V reads a head-X process in one of three ways:

- directly, when every letter takes one word;
- through the reduction of [several-words](several-words.md), by Lemma J or Q;
- as P₁ of [whole-stack](whole-stack.md), by Lemma Y.

| Head-X processes | Theorem M accepts | Theorem M refuses | Lemma V accepts |
| --- | ---: | ---: | ---: |
| one-word | 253 | 40 | 277 |
| reduced by Lemma J or Q | 364 | 22 | 379 |
| P₁ by Lemma Y | 41 | 16 | 49 |
| a letter builds on two taken words | 84 | 12 | not read |
| **all** | **742** | **90** | **705** |

Lemma V, with the pair closure and d = 2, accepts every read process that the runs do not find unbounded, with at most 1,295 size-change graphs. It refuses the 31 unbounded ones that it reads: 16 one-word, 7 reduced and 8 P₁. Through size 14 the same check reads 414 processes, accepts 397 and refuses 17.

Through size 14, every letter that builds on two taken words builds no rule word on the rest, and Theorem M (i) closes all 24 such processes ([several-words §5](several-words.md#5-the-other-48)). At size 15 there are 96, of three kinds:

- in 78 no such letter builds on the rest, and Theorem M accepts them by (i);
- in 6 the letters push their taken words bare and build letters only on the rest, and Theorem M accepts them by (ii);
- in 12 such a letter builds letters both on a taken word and on the rest, and Theorem M refuses them.

## 4. The eight that neither check closes

The 12 of the last kind all have the shape λx y z u.y A B C. Each has letters Gv and Dv that take two words, and a K that no rule builds.

| Operator | Runs | Lemma S | Lemma I |
| --- | --- | --- | --- |
| λx y z u.y u y (x (x z)) | 12 words for n ≤ 6 | closed | – |
| λx y z u.y y z (x (x u)) | 12 words for n ≤ 6 | closed | – |
| λx y z u.y u (x (x z)) y | 12 words for n ≤ 6 | closed | – |
| λx y z u.y (x (x u)) z y | 12 words for n ≤ 6 | closed | – |
| λx y z u.y z (x (x u)) y | 95 words for n ≤ 6 | not run | closed |
| λx y z u.y y (x (x u)) z | 95 words for n ≤ 6 | not run | closed |
| λx y z u.y (x (x z)) u y | 95 words for n ≤ 6 | not run | closed |
| λx y z u.y (x (x z)) y u | 95 words for n ≤ 6 | not run | closed |
| λx y z u.y z y (x (x u)) | cycle at Dv₁ Gv₂ | – | – |
| λx y z u.y y u (x (x z)) | cycle at Dv₁ Gv₂ | – | – |
| λx y z u.y y (x (x z)) u | cycle at Dv₁ Gv₂ | – | – |
| λx y z u.y (x (x u)) y z | cycle at Dv₁ Gv₂ | – | – |

All 12 have NEED. Here is why each check refuses the 8:

- **Theorem M.** A letter may build letters on a word built on the rest. In λx y z u.y (x (x z)) u y, Dvₖ pushes Gvₖ on the rest.
- **Lemma V.** It cannot read them.
  - Lemma J needs every letter to build on at most one of its taken words. Dv builds on both of its taken words.
  - Lemma Y needs letters that build only on their first word or on the rest. Dv also builds on its second word.
  - Lemma Q does not help, since the obstacle is the second taken word, not the size of the stack.
- **Lemma S.** It closes the first 4 at every level: no kind repeats along a word, and the levels of a word span at most 0. In the other 4 it does not run, since Dv builds Gv at step 0 and Gv builds Dv at step −1, so a step 0 lies on a cycle of kinds.

Lemma S closes none of the 4 unbounded processes, since their runs stop at the cycle.

## 5. Lemma I

In the reading of [several-words §1](several-words.md#1-lemma-j), a letter at level k ≥ 1 takes the first two entries a₀ and a₁ of the stack, with ε for each one missing. It then pushes its rule words in front of what is left. A stop returns the rest of the word, followed by the stack. The children are the stack at the end of the word. Write R for the rest of the word after the letter, Dv Dv a for Dvₖ₋₁ Dvₖ₋₁ a, and Gv R for Gvₖ R. The rule words of the four processes are:

| Operator | Dvₖ pushes | Gvₖ pushes |
| --- | --- | --- |
| P₁ = λx y z u.y z (x (x u)) y | a₀, Dv Dv a₁, R, Gv R | a₀, Dv a₁, R |
| P₂ = λx y z u.y y (x (x u)) z | R, Dv Dv a₁, Gv R, a₀ | R, Dv a₁, a₀ |
| P₃ = λx y z u.y (x (x z)) u y | Dv Dv a₀, a₁, R, Gv R | Dv a₀, a₁, R |
| P₄ = λx y z u.y (x (x z)) y u | Dv Dv a₀, R, Gv R, a₁ | Dv a₀, R, a₁ |

K takes one entry and pushes nothing, but no rule builds it, so it occurs in no word below.

**Lemma I.** In each of P₁ to P₄, the children of the following words are, as multisets:

- for k ≥ 1 and m ≥ 1, those of Dvₖᵐ are Dvₖ₋₁²ᵐ, ε twice, Dvₖʲ for 1 ≤ j < m, and Gvₖ Dvₖʲ for 0 ≤ j < m;
- for k ≥ 1 and m ≥ 0, those of Gvₖ Dvₖᵐ are Dvₖ₋₁²ᵐ⁺¹, ε twice, Dvₖʲ for 1 ≤ j ≤ m, and Gvₖ Dvₖʲ for 0 ≤ j < m;
- for m ≥ 1, the only child of Dv₀ᵐ is Dv₀ᵐ⁻¹;
- ε has none.

*Proof.* Take P₃ and the word Dvₖᵐ with k ≥ 1, and write Rⱼ = Dvₖᵐ⁻ʲ for the rest after its j-th letter.

1. The first letter takes ε and ε, and leaves the stack Dvₖ₋₁², ε, R₁, Gv R₁.
2. Suppose that after the j-th letter the stack is Dvₖ₋₁²ʲ, ε, Rⱼ, Gv Rⱼ, Rⱼ₋₁, Gv Rⱼ₋₁, …, R₁, Gv R₁. The next letter takes Dvₖ₋₁²ʲ and ε. It pushes Dvₖ₋₁²ʲ⁺², ε, Rⱼ₊₁ and Gv Rⱼ₊₁ in front of the rest, which is the same statement for j + 1.
3. At the end Rₘ = ε. So the children are Dvₖ₋₁²ᵐ, ε, ε, Gvₖ, and Rⱼ and Gv Rⱼ for 1 ≤ j < m.

For Gvₖ Dvₖᵐ, write R₀ = Dvₖᵐ for the rest after Gv.

1. Gv takes ε and ε, and leaves the stack Dvₖ₋₁, ε, R₀.
2. The m letters Dv then go as above. Each adds two Dv's to the first entry, which therefore ends as Dvₖ₋₁²ᵐ⁺¹, and R₀ stays at the bottom.
3. So the children are those of Dvₖᵐ, with Dvₖ₋₁²ᵐ⁺¹ in place of Dvₖ₋₁²ᵐ, and with R₀ = Dvₖᵐ added.

For m = 0 the stack Dvₖ₋₁, ε, ε left by Gv is the answer.

The other three processes differ only in the order of the pushes. In each, the first two rule words, in the order of the taken words, are:

- the Dv's on one taken word aₜ, with t = 1 in P₁ and P₂ and t = 0 in P₃ and P₄;
- a bare word in the other place: the other taken word in P₁ and P₃, and R in P₂ and P₄.

So the next letter again takes the word of Dv's as its aₜ, and lengthens it by two. In P₂ and P₄ the bare word that it takes is the rest Rⱼ of the letter before. It pushes that word back, bare, after its own rule words. After the j-th letter, the stack of Dvₖᵐ is:

- in P₁: ε, Dvₖ₋₁²ʲ, Rⱼ, Gv Rⱼ, Rⱼ₋₁, Gv Rⱼ₋₁, …, R₁, Gv R₁;
- in P₂: Rⱼ, Dvₖ₋₁²ʲ, Gv Rⱼ, Rⱼ₋₁, Gv Rⱼ₋₁, …, R₁, Gv R₁, ε;
- in P₄: Dvₖ₋₁²ʲ, Rⱼ, Gv Rⱼ, Rⱼ₋₁, Gv Rⱼ₋₁, …, R₁, Gv R₁, ε.

The same induction proves each of these. Each gives the same multiset at j = m, and so does the case Gvₖ Dvₖᵐ.

Dv₀ is a stop, so Dv₀ᵐ returns its rest Dv₀ᵐ⁻¹ before the empty stack. ∎

**Corollary I.** In P₁ to P₄, the tree of the root at every level n ≥ 1 is finite, with exactly 3·2ⁿ⁻¹ − 1 words, and the longest has 2ⁿ⁻¹ letters.

*Proof.* The root word at level n is Dvₙ₋₁. Measure ε below every other word, Dvₖᵐ by (k, m, 0) and Gvₖ Dvₖᵐ by (k, m, 1), in the lexicographic order. By Lemma I every child lies below its parent:

- the child Dvₖ₋₁… lowers k;
- Dvₖʲ and Gvₖ Dvₖʲ with j < m lower m;
- the child Dvₖᵐ of Gvₖ Dvₖᵐ lowers g;
- Dv₀ᵐ⁻¹ lowers m.

The order is a well-order, and each word has finitely many children, so every tree is finite.

Let Mₖ be the largest m with Dvₖᵐ in the tree. Mₙ₋₁ = 1. The largest word of the next level down comes from Dvₖ^Mₖ, so Mₖ₋₁ = 2Mₖ and Mₖ = 2ⁿ⁻¹⁻ᵏ. At each level k ≥ 1, the word Dvₖ^Mₖ reaches every Dvₖʲ with j ≤ Mₖ and every Gvₖ Dvₖʲ with j < Mₖ, and no word of level k reaches a larger one. So the tree holds:

- ε;
- 2ⁿ⁻¹ words Dv₀ᵐ;
- 2·2ⁿ⁻¹⁻ᵏ words at each level k from 1 to n − 1.

That is 1 + 2ⁿ⁻¹ + 2(2ⁿ⁻¹ − 1) = 3·2ⁿ⁻¹ − 1 words. ∎

By Lemma U, Fⁿ w then has a normal form for every n, for each of the four operators. All four have NEED, so Lemma O gives each of them infinitely many closed fixed classes.

**Why the measure needs g.** The child Gvₖ Dvₖᵐ⁻¹ of Dvₖᵐ has as many letters as its parent, so (k, length) does not fall. Putting g before m fails too: (k, 1, m − 1) lies above (k, 0, m).

**Why not the four unbounded processes.** Their rule words differ. In λx y z u.y z y (x (x u)), Dvₖ pushes a₀, R, Dvₖ₋₁ Gvₖ R and Dvₖ₋₁ a₁. So it puts a letter of the level below in front of Gv on the rest, and only one Dv on a taken word. Then Dv₂ Dv₂ has the children ε, ε, Dv₁ Gv₂, Dv₁ Dv₂, Dv₁ Gv₂ Dv₂ and Dv₁, which mix two levels. The runs find Dv₁ Gv₂ reaching itself, and the children of Lemma I already fail there for k, m ≤ 3.

## 6. NEED and Lemma O

`need.py` certifies NEED for 1,474 of the 2,126 processes. For 1,446 of them the process is closed at every level, and Lemma O gives the operator infinitely many closed fixed classes:

| Closed by | Processes with NEED |
| --- | ---: |
| Theorem M (i) | 171 |
| Theorem M (ii) | 198 |
| Theorem M (iii) | 19 |
| Theorem M (iv) | 1,009 |
| Lemma V | 41 |
| Lemma S | 4 |
| Lemma I | 4 |
| **all** | **1,446** |

The other 28 processes with NEED are among the 35 that the runs find unbounded. The word-process route gives no verdict of one fixed class. So the remaining 2,368,536 closed normal terms of size 15, and every term of size 15 with a redex, stay open by this route.

## 7. Validation

`size15words.py` prints 9 checks, each PASS or FAIL, and exits 1 if one fails. Its default run takes 52 seconds and 3.9 GB.

| Check | What it tests |
| --- | --- |
| `count` | 2,369,982 terms listed and counted, 563,907 counted at size 14, 58,285 with a nested call, 2,126 derived |
| `theorem` | the verdicts of Theorem M by case, the 90 refused all head-X, 35 unbounded: 31 by a word that reaches itself, 4 by length |
| `readings` | the 832 head-X processes by reading, and the three kinds of the 96 that build on two taken words |
| `lemmaV` | 705 of 705 accepted, 47 of them refused by Theorem M; 31 of 31 unbounded refused |
| `left` | the 8 that neither check closes; Lemma S closes 4, the four of Lemma I are the others, Lemma S closes none of the 4 unbounded ones, and every derived process not found unbounded is closed |
| `family` | the children of Lemma I for k, m ≤ 40 in P₁ to P₄, the fall of the measure, and the trees for n ≤ 10 against the family, with 3·2ⁿ⁻¹ − 1 words (1,535 at n = 10); mutants: the orders (k, length) and (k, g, m) fail, and the children are not those of Lemma I in the 4 unbounded processes |
| `reached` | for the 2,091 closed processes and n ≤ 6: 171,648 words, no tree past 200,000 words, no word that reaches itself; the key of Theorem M falls along all 308,020 of its edges, and the rank of Lemma V along the edges of 18,282 normal words where only Lemma V accepts |
| `need` | 1,474 with NEED, 1,446 of them closed, the other 28 unbounded |
| `digest` | the counts and the SHA-256 of the listing, against [summary.json](../results/size15-words/summary.json), and [refused.tsv](../results/size15-words/refused.tsv) against the 90 that Theorem M refuses |

The listing of `--list` has one line per derived process: the operator, NEED, the verdict of Theorem M, the runs, the reading, Lemma V, and Lemma S or I. Its SHA-256 is `4a3c6eaef99c67e2fdeb91d4091e48d62c15f76bb7221237e5000bd428dcc1fb`.

The clean-clone run is recorded on [#188](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/188).

## 8. Failed and inconclusive attempts

- **The kinds of the 96, repaired.** The first version of `readings` asserted that no letter of the 84 accepted processes with two taken words builds on the rest, as through size 14. It failed. In 6 of them the letters push their taken words bare and build letters on the rest, and Theorem M accepts them by (ii). The check now separates the three kinds of §3.
- **The four found unbounded by length, inconclusive.** For λx y z.y (λu.y) z (x (x z)), the jump from 7 short words at n = 2 to a word of over 1,000 letters at n = 3 points to a word that keeps growing. No pumping argument is given here, so the four stay unbounded only in the sense of the runs. They are counted with the 35, as through size 14.

## 9. Limits

- **The route.** Only 2,126 of the 2,369,982 closed normal terms of size 15 have a derived word process, and the route gives only INF. Terms with redexes are not considered.
- **Bounded runs.** Each run is bounded:
  - the unbounded runs: n ≤ 5, a cap of 20,000 words, words of up to 1,000 letters;
  - `reached`: n ≤ 6, a cap of 200,000 words;
  - the children of Lemma I: k, m ≤ 40;
  - the trees of Lemma I: n ≤ 10, since at n = 11 the longest word passes the 1,000 letters that `wordproc.py` allows.
- **Proofs.** Lemma I is a hand proof. The script checks its statement on a bounded family only. The verdicts of §6 rest on unreviewed proofs, and on the certificates of `need.py`.

## 10. Implications and next question

- **What #188 asked.**
  - H1 holds.
  - H2 fails for Theorem M and Lemma V alone, by the 8 of §4. It holds with Lemma S and Lemma I.
  - H3 fails. 12 head-X processes of size 15 have a letter that builds letters both on a taken word and on the rest. That shape is new, and no reading of Lemma V covers it. For the 8 among them that are closed, Lemma S or Lemma I takes the place of a new reading.
  - H4 holds within its bounds. No process that the runs find unbounded passes any of the four checks, and every tree of a closed process explored for n ≤ 6 stays finite, with the key or the rank falling.
- **Size 15.** The word-process route gives 1,446 operators of size 15 infinitely many closed fixed classes, conditional on unreviewed proofs. No other note or branch records verdicts at size 15. These cover 0.06% of the closed normal terms of size 15.
- **What it does not change.** Q001 stays open. Nothing here bounds the number of fixed classes of any other operator of size 15.

**Next question:** which closed normal operators of size 15 do the routes of the size-14 census of #171 leave undecided? Those routes are TAG-N, the flow tests, the template certificates and the erasure test. The 1,446 operators of §6 are already settled by this route. A size-15 operator with a finite number of fixed classes other than 1 would answer Q001. The census would narrow the search for one to the operators it leaves undecided.

## Commands

```bash
cd experiments/small-census
python3 size15words.py
python3 size15words.py --list > listing.tsv
python3 size15words.py --write
python3 wordcorpus.py --list --sizes 15
python3 wordproc.py --operator 'λx y z u.y (x (x z)) u y'
```
