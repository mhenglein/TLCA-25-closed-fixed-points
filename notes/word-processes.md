# Word processes by script

19 December 2026 · [Issue #167](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/167) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/167#issuecomment-7876401030) · base 4d725ef · [script](../experiments/small-census/wordproc.py) · repaired on 20 December for [#176](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/176)

**Status: not reviewed.** Q001 stays open. The script imports `nbe.py` and `need.py`, and through them `census.py` and `template.py`, all unchanged. NEED is not reviewed either.

## Result

[iterate-normalization](iterate-normalization.md) (#166) showed by hand that Fⁿ w has a normal form for every n when F is A = λx y z.y (λu.y) (x (x z)) or B = λx y z.y y (x (x (λu.z))). Its proof has letters (§1), a tree of words (§2), a measure (§3) and invariants that bound the length of a word (§4). This note does the same steps by a script, for every closed normal operator in which x occurs only in nested calls x (x S).

- **Derivation (§1).** The script derives the letters and rules by symbolic unfolding at a level k, with the calls of level k − 1 left opaque. For A and B it finds exactly the letters and rules of #166, and on every word reached for n ≤ 6 the children it computes equal those of `nbe.py`. For A and B its tree rebuilds nf(Fⁿ w) term for term for n ≤ 4, and for every other operator it derives, for n ≤ 3.
- **Lemma M (§2).** Three conditions on the rules imply Lemma 3 of #166 at every level, with an order of the kinds that the script finds. A and B meet them, with the orders of #166 §3.
- **Lemma S (§3).** Suppose no kind repeats along a word of the invariants. Then closure at one level bound, computed from the invariants, gives closure at every level. With Lemma U and Lemma M or the closure check, Fⁿ w then has a normal form for every n. With NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives infinitely many classes.
- **Corpus (§4).** Through size 14 there are 19,160 closed normal operators with a nested call: 4,898 through size 13 and 14,262 of size 14. The script derives 1,034 of them (332 and 702) and refuses the rest, each with a reason. For 646 (195 and 451) the invariants close at every level by Lemma S. Of these, 524 (159 and 365) have NEED, so Theorem W and Lemma O give them infinitely many classes.
  - Through size 13 each of the 159 already had a route: 158 by TAG-N, and one by the certificates of [need-of-z §6](need-of-z.md#6-run-through-size-13). None of them has one class in the census.
  - At size 14 none of the 365 is among the 54 normal operators that [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) left for its last proofs, or among its 197 flow refusals. All 365 have TAG-N as well, by `tagneed.py`, so they too get a second route.
- **Open.** For 286 derived operators through size 14 (106 and 180), A and B among them, the kinds repeat or the steps grow with n. For 245 of them (91 and 154) the invariants close only at levels ≤ 3. For the other 41 (15 and 26) the invariants have a level step 0, and the script runs no closure (§3). A and B have Lemma 4 of #166 by hand. The others have no argument for all levels. They include four of the 54 that #171 left. *(20 December 2026: [repeated-kinds](repeated-kinds.md) (#173) closes the 216 local processes among them at every level, with the signs of their level steps, and 129 of these have NEED. For 199 of the 286 the exact steps read off n ≤ 5 fail at level 5, so the closure at levels ≤ 3 was weak evidence. For 41, all passing, the invariants have a level step 0, and this closure skipped the words with a step 0, so for them it is not evidence (#176). The 70 passing processes, A and B among them, remain open (#177).)* *(20 December 2026, #176: until this repair the size runs reported the 41 as closed at levels ≤ 3 with the signs of the steps, and this bullet counted them among the operators whose invariants close at levels ≤ 3. That closure skipped their words with a step 0 (§6).)* *(20 December 2026, #177: [passing-processes](passing-processes.md) gives an argument for every level for 18 of the 70 passing processes, A and B among them. 52 remain.)*

## 1. Derivation

Let F = λx y₁…yₘ.H be closed and normal with m ≥ 1, where x occurs only in nested calls x (x S) with x not free in S. Write G_k = Fᵏ w and D_k P = G_k (G_k P). For k ≥ 1,

    G_k P →β (λy₂…yₘ.H)[x := G_(k−1), y₁ := P],

and every nested call of H becomes D_(k−1) S. An argument P has shape k if P = λu.T with u not free in T, with content T, and shape v otherwise, with content P.

**Letters.** For each shape σ that occurs, the script computes the head normal forms of G_k P and D_k P for P of shape σ with content a variable X. It never looks inside a call D_(k−1) S, and it unfolds G_k only through the head normal form it found for G_k. The same β-steps therefore hold at every k ≥ 1. A call D_(k−1) S that reaches the head stops the derivation, and so does a head that is neither X nor a variable bound by the letter. Every argument of the head normal form must be a *word*: a chain of letters ending in a variable. The letters are G_k and D_k for each shape, and K = λu.[ ] with u not free. A call D_(k−1) S inside a result is read as a D letter of the shape of S, after every substitution. At level 0, G_0 P = w P and D_0 P = w (w P) are stops.

In the script's names Gv and Dv take an argument of shape v, and Gk and Dk one of shape k. For A, D = Dv, E = Dk, U = Gv and C = Gk. For B, E = Dk and V = Gk. The rules come out as in #166 §2, for instance for A

    Dv_k with a, r… → rest with K rest, Dk_(k−1) Gv_k rest, Dv_(k−1) a, r…
    Gk_k with a, r… → rest with Dv_(k−1) a, r…

**The root.** Fⁿ w →β λy₁…yₘ.H[x := G_(n−1)]. Its skeleton keeps H, with every nested call a hole that holds the word D_(n−1)… of its argument. A nested call applied to further arguments stops the derivation.

**Lemma U (unfolding).** Let n ≥ 1. If the tree of words from the holes of the root at level n is finite, then Fⁿ w has a normal form, the one the tree rebuilds.

*Proof.* This is Lemmas 1 and 2 of #166 with the derived letters. The term of a word is L₁ (L₂ (… (Lᵣ b))). Its first letter of level ≥ 1, applied to its arguments, reduces by its head normal form to its head, the rest, applied to words. The next letter then takes these words as its arguments, and so on down the word. A letter of level 0 is a stop, and b ends the word. The term reduces to a head variable applied to the terms of the children, under fresh binders. A finite tree gives a finite normal form. ∎

**Refusals.** The script refuses operators that bind only x, that have no nested call, where x occurs outside a nested call, where a nested call takes further arguments, where a call of level k − 1 reaches a head, where an argument is not a word, and where a head moves into an argument word.

## 2. Lemma M

The order is that of #166 §3. Compare the highest levels of two words first. If they are equal, read both words from the variable end. A letter of level j and kind κ counts as the pair (j, rank κ), and K counts as lower than every such pair. The first pair that differs decides, and a word that ends first is the smaller.

A rule of a kind κ at level k builds each of its words on *the rest* (the word after the letter) or on one of its arguments. Conditions on every word t that a rule builds:

- **(M1)** If t is built on the rest, it has at least one letter, and the letter next to the rest is K, or has level k − 1, or has level k and a kind of lower rank than κ.
- **(M2)** Every letter of t has level k or k − 1, or is K.
- **(M3)** If t is built on an argument, each of its letters is K or has level k − 1.

The script reads the ranks off M1 by a topological sort.

**Lemma M.** If the rules meet M1–M3, then at every level every child of a word W is below W.

*Proof.* Each letter takes the first words that the letters before it pushed, or fresh variables. So a child of W is either

- the rest after a stop, a proper suffix of W, so it ends first in the reading; or
- a word t_q … t₁ t₀ B. Here t₀ is built by a letter W[i] on the rest B = W[i+1…] or on a fresh variable, with B empty. Each later tⱼ is built on the word before it by a letter further along W.

By M2 no letter lies above its maker, so the child's highest level is at most that of W. In the first case the child is below W. If t₀ is built on the rest, the two words agree on B. The next letter is the letter of t₀ next to the rest on one side and W[i] on the other, and by M1 the first is lower. If t₀ is built on a fresh variable, every letter of the child is K or has level at most the level of its maker minus one, by M3. So the child's highest level is lower than that of W. ∎

A and B meet M1–M3 with the orders C < U < E < D and V < E of #166 §3. Without a length bound the order does not terminate: read from the variable end, b > ab > aab > … descends for ever. In 43 derived operators through size 13, and 105 of size 14, a Gv letter passes the bare rest as an argument, so M1 fails. For those, and whenever M1–M3 fail but the kinds can still be ordered, the script checks the order on every edge it meets.

## 3. Invariants and Lemma S

The script reads invariants of the form of #166 §4 off the words reached for n ≤ 5. In the default run it reads them for n ≤ 6.

- the pairs of neighbouring letters other than K, with their level step and the number of K's between them;
- the runs of K, with what stands on either side;
- the first and the last letter other than K;
- the lowest level of each kind;
- decreasing peaks, read from the variable end, when the kinds repeat.

Let I be the set of words with these invariants. The script checks that I is closed: every child of every word of I with levels ≤ L is in I and below its parent.

**Span mode.** Suppose the graph of neighbouring kinds has no cycle, so no kind repeats along a word of I. Then a word of I has at most p + 1 letters other than K, where p is the number of edges of a longest path in that graph, and its levels span at most s = p · (largest step).

**Lemma S.** In span mode, let m be the largest lowest level, at least 1. If I is closed at levels ≤ L₀ = s + m, it is closed at every level.

*Proof.* If the highest level T of a word W in I is at most L₀, the check covers W. Let T > L₀. The lowest level of W is at least T − s ≥ m + 1. Let W′ be W with every level lowered by d = T − L₀. Then W′ has levels from m to L₀. Steps, pairs, runs, first and last letters do not change under the shift, so W′ is in I. Neither W nor W′ has a letter of level 0. The rules are the same at every level ≥ 1, so the children of W are those of W′ raised by d. By the check they are in I and below W′. Raising keeps them in I and keeps the order, since the order compares levels only with each other and K stays below them. ∎

**Theorem W.** Suppose the invariants read off the words reached for n ≤ R are in span mode and closed at L₀. Then Fⁿ w has a normal form for every n ≥ 1. If NEED also holds, F has infinitely many fixed classes.

*Proof.* For n ≤ R the roots were reached, so they are in I. For n > R the roots are those for R raised by n − R, and raising keeps I. By Lemma S every word below a root is in I, and every edge descends. The words of I with levels ≤ n − 1 are finitely many, since their length is bounded. So the tree is finite, and Lemma U gives the normal form. NEED says that every reduct of Fⁿ w has w free, so the normal form contains w, and Lemma O applies. ∎

Lemma M is not used here. The closure check compares every child with its parent, and Lemma S carries the comparison to all levels.

**Kinds that repeat.** If the kinds repeat, nonzero steps and decreasing peaks bound the length, as steps of ±1 do in Lemma 5 of #166, and the closure is checked at levels ≤ 3. That is evidence, not a proof. For A and B, Lemma 4 of #166 gives the closure at every level by hand. Steps of one sign that grow with n are read again with their signs only, still at levels ≤ 3. An example is λx y z u.y u (x (x y)), whose words are Dv_j Gv_m with any j < m. A level step 0 on a cycle of kinds gives no length bound, and the script says so. It refuses a step 0 also when it reads the steps with their signs only. `Invariant.words` builds no word with two equal levels, which the invariants accept, so the closure would check only part of them. The result is then `closure not run` (#176, §6).

## 4. Corpus

`wordproc.py --sizes` takes every closed normal operator with a nested call x (x S), x not free in S, from `census.normals`. Sizes up to 6 have none.

| Size | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| With a nested call | 2 | 6 | 21 | 73 | 253 | 948 | 3,595 | 14,262 |
| Derived | 0 | 0 | 1 | 6 | 22 | 73 | 230 | 702 |
| Rules meet M1–M3 | 0 | 0 | 1 | 6 | 20 | 63 | 199 | 597 |
| Tree finite for n ≤ 5 | 0 | 0 | 1 | 6 | 22 | 72 | 226 | 690 |
| Closed at every level (Lemma S) | 0 | 0 | 0 | 2 | 12 | 42 | 139 | 451 |
| … with NEED: Lemma O | 0 | 0 | 0 | 2 | 10 | 34 | 113 | 365 |
| Closed at levels ≤ 3 only | 0 | 0 | 1 | 3 | 7 | 21 | 59 | 154 |
| A level step 0: closure not run | 0 | 0 | 0 | 1 | 1 | 3 | 10 | 26 |
| Not closed | 0 | 0 | 0 | 0 | 2 | 6 | 18 | 59 |
| A word reaches itself | 0 | 0 | 0 | 0 | 0 | 1 | 4 | 11 |
| A word of over 1,000 letters | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 |

*(20 December 2026: of the 286 in these two rows, [repeated-kinds](repeated-kinds.md) (#173) closes the 216 local ones at every level. Until #176 the first row read 1, 4, 8, 24, 69 and 180 for sizes 9 to 14 and included the 41 of the second. The closure with the signs of the steps skipped their words with a step 0, so for them it was not evidence (§6).)* *(20 December 2026, #177: [passing-processes](passing-processes.md) closes 18 of the 70 passing ones at every level.)*

*(20 December 2026, #178: [derived-corpus](derived-corpus.md) closes 82 of the 85 in the row "Not closed" at every level by an order on letters, and 1 more by hand. Of the 704 derived processes with NEED, 692 are now closed at every level.)* *(Later that day, #178: [word-families](word-families.md) closes one more with NEED, λx y z.y y (λu.x (x (λv.z))), and two without NEED, λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)), both of #171. So 693 of the 704 with NEED, and 1,016 of the 1,034, are closed at every level.)* *(22 December 2026, #179: [last-process](last-process.md) closes λx y z.y (λu.y) (x (x (λu.z))), the last one with NEED that was open. So 694 of the 704 with NEED, and 1,017 of the 1,034, are closed at every level.)*

| Refused because | Through 13 | Size 14 |
| --- | ---: | ---: |
| F binds only x | 995 | 2,452 |
| x occurs outside a nested call | 1,426 | 5,056 |
| An argument is not a word | 1,276 | 3,644 |
| A nested call takes further arguments | 785 | 2,372 |
| A call of level k − 1 reaches a head | 84 | 36 |

- Where M1–M3 fail, a Gv letter passes the bare rest (43 through size 13, 105 at size 14). The order is then checked on the edges, and Lemma S carries it to every level.
- In all but one of the 524 with the route, the levels of a word span 0. In the remaining one, of size 14, they span 1.
- If a word reaches itself, the tree is infinite, and Fⁿ w has no normal form for that n ≤ 5. The five through size 13 all have infinitely many classes in the census.
- No tree rebuilt for n ≤ 3 differs from NbE. Thirteen operators exceed the NbE budget at n ≤ 3 (four through size 13, nine at size 14). None of them has the route.
- **Census.** Through size 13 the script's results were joined with the table of [tag-need §6](tag-need.md#6-run-through-size-13).
  - Of the 159 with the route, 155 have infinitely many classes in the census and TAG-N.
  - Three more have TAG-N only.
  - The last, λx y z.y (x (x (λu.z))) z, has neither. TAG-N's flow check refuses it, and it is one of the 124 that [census-13](census-13.md) left, all since settled.
  - The 36 closed at every level without a NEED certificate all have one class in the census.
- **#171.** Nine of its 54 normal operators have a nested call. The script refuses five because an argument is not a word. In two it is a closed term, λu v.v or λu v.u. In the other three it is an abstraction whose variable is used, or an application, as in λx y.y (x (x (λz u.y (λv.u)))) and λx y z.y (x (x (z (λu v.y)))). The other four are λx y z.y (x (x (λu.y))) (λu.z), λx y z u.y y (x (x (λv.z))), λx y z u.y (x (x (λv.y))) z and λx y z u.y (λv.y) (x (x z)). The script derives them, and their invariants close at levels ≤ 3. Their kinds repeat as in A and B, and need.py finds no NEED certificate for them. So this note gives them evidence, not a route.

## 5. Validation

| Check | Result | Time |
| --- | --- | --- |
| `wordproc.py` | PASS: 14 of 14 checks, listed below. Before #176, 13 of 13, without `step0` | 17 s in a clean clone; 4 s for the 13 |
| `wordproc.py --sizes …` | 4,898 lines through size 13 in four shards, 14,262 at size 14 in eight | 15 s on twelve processes |
| `wordproc.py --recheck` | PASS: all 195 and 451 operators closed at every level are also closed four levels above the bound, and every word for n ≤ 9 has their invariants | under 1 s each |
| The size runs again, at 360af08 and at 50cf9f5 (#176) | At 360af08 they equal those of §4 line for line. At 50cf9f5 exactly 41 lines differ, all in the column of the invariants: `closed at levels <= 3 with the signs of the steps only` becomes `closure not run: a level step 0 on a cycle of kinds`. They are the 41 of [repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds). `--recheck` on them: 646 operators, 0 failures | 138 s each, four processes at a time, on a busy machine |
| `wordlevels.py` of #173 on the new size runs | It takes the same 286 lines, in the same order and with the same modes, as on the old. Without its change for #176 it would take 245. Its default run: PASS, 6 of 6 | 41 s |
| Join with the census and #171 | PASS: §4. The census side is the output of `tagneed.py` of tag-need §6, and #171's lists are those of its branch at 9860f70 | local |
| TAG-N for the 365 of size 14 | PASS: `tagneed.py` gives need and (ii⁺) for all 365 | under 1 s |
| `scripts/check.py` | PASS: 35 tests, infrastructure and gate PASS; research experiments and formal NOT RUN | 7 s |
| `git diff --check` | PASS | |
| `scripts/reproduce.py` from a clean clone, after #176 | PASS at 50cf9f5: gate, infrastructure and research experiments E001–E004 PASS, formal NOT RUN. In the same clone `wordproc.py` gives 14 of 14 PASS and `wordlevels.py` 6 of 6, and shard 2 of 4 through size 13 equals the run in the checkout line for line | 112 s, 17 s, 43 s, 13 s |
| `scripts/reproduce.py` from a clean clone | PASS at 31f6fd9. In the same clone `wordproc.py` gives 13 of 13 PASS, `--operator` gives the route for λx y z.y (x (x (λu.z))) z, and shard 2 of 4 through size 13 equals that of §4 line for line | 20 s, 3 s, 3 s |

The 14 checks of the default run:

- **derive-A, derive-B.** The letters and rules are those of #166 §1–§2.
- **agree-A, agree-B.** Children and own sizes equal those of `nbe.py` on all 976 and 1,305 words reached for n ≤ 6.
- **words-A, words-B.** The tree rebuilds nf(Fⁿ w) term for term for n ≤ 4.
  - Sizes for n ≤ 5, A: 12, 35, 298, 468,133 and 84,130,911,969,984,334,774.
  - Sizes for n ≤ 5, B: 12, 30, 150, 9,918 and 22,749,064,030,021,606.
  - #166 gives about 8.4·10¹⁹ and 2.3·10¹⁶ for n = 5.
- **measure-A, measure-B.** The rules meet M1–M3 with the orders C < U < E < D and V < E.
- **inv-A, inv-B.** The kinds repeat. The invariants read off n ≤ 6 close on all 2,684 and 1,551 words with levels ≤ 3.
  - For B they give the words of I0–I3.
  - For A they imply J0, J2–J5. The 419 words of §4 that they exclude begin with K C or K U, which no word reached does.
- **all-levels.** λx y z.y (x (x (λu.z))) z and λx y z.y (λu v.x (x z)) have span 0. Each closes at its bound 3 and at 7, and all 11 and 21 words for n ≤ 10 have the invariants. With the D letter on the argument doubled, the kinds of the first repeat, and the script makes no claim for all levels.
- **refusals.** Five operators are refused, each for the reason expected.
- **mutations.** Each of seven mutated rule sets of A and B is caught:
  - K keeps its argument: a word over 1,000 letters;
  - D_(k−1) on the argument becomes D_k: M3, for A and B;
  - the bare rest is passed: M1, for A and B;
  - G_k and D_(k−1) swap places: a step 0 on a cycle of kinds, for A and B.
- **step0** (#176). λx y z u.y (x (x z)) (λv.u) is read with the signs of its steps, which are all 0.
  - Its invariants accept Dv1 repeated 1 to 39 times.
  - Their enumeration builds 8 words at levels ≤ 3, none with a step 0, and a closure on these passes.
  - Yet a run of 32 K, reached for n = 6, lacks the invariants read off n ≤ 5.
  - The size run reports `closure not run: a level step 0 on a cycle of kinds`. With `invariants()` as it was before #176, the check fails.

## 6. Failed and repaired attempts

- **Steps of ±1 only.** The first run accepted only invariants with steps ±1 and decreasing peaks, as in #166, and rejected 96 of the 332 derived operators through size 13 for their steps. Most of those words never repeat a kind. Span mode, with any steps, replaced the rule, and the sign mode took the growing one-signed steps.
- **The comparison with #166 §4.** The first `inv-A` asked for the same words as J0, J2–J5 at levels ≤ 3. It failed, because 419 words of §4 begin with K C or K U, and no word reached does. The invariants read off are stricter. The check now asks that they imply those of §4 and are closed. For B the words are the same.
- **A third control for span mode.** λx y z u.y u (x (x y)) was meant as a control with steps. Its exact steps grow with n, the invariants read off are not closed, and its span is unbounded. Its control was dropped. The operator stays in the corpus with the sign mode.
- **Closure with a step 0** (#176). The size runs reported 41 operators as closed at levels ≤ 3 with the signs of the steps. All their steps are 0.
  - `Invariant.words` builds no word with a step 0, since `step_peaks` refuses two equal levels. `Invariant.holds` accepts such words, as a run of equal levels has no peak.
  - With exact steps, `Invariant.problem` refused the step 0. The sign mode did not ask it, so for these 41 the closure checked only part of the invariants.
  - [repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds) found the gap. The sign mode now asks `Invariant.problem` too. The result is `closure not run`, and the check `step0` tests it.
  - Run again, the size runs change in exactly these 41 lines. No claim for every level changes: span mode builds the words with a step 0, and with exact steps the script refused them already.

## 7. Limits

- Not reviewed. Lemma U rests on the script's symbolic head normal forms, which are checked against NbE only for n ≤ 3 or 4 on each operator.
- Only operators in which x occurs only in nested calls x (x S), with x not free in S, are derived. Calls side by side, x x, and x applied to further arguments are refused.
- The invariants are read off words reached for n ≤ 5. In span mode that does not matter, since the closure check makes them inductive, whatever their source.
- The size-14 operators come from `census.normals`, run here independently of [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171).
- NEED comes from `need.py`, which is not reviewed.
- With a level step 0 the script runs no closure. For the 41 operators of §4 that have one, it shows nothing beyond the trees for n ≤ 5.

## 8. Implications and next question

- **What #167 asked for.**
  - The script derives the letters and rules (route 1).
  - For every derived operator it checks Lemma 3 at every level by M1–M3 (route 2).
  - It checks the invariants by closure (route 3). The argument for all levels, Lemma S, covers words in which no kind repeats.
  - It reports why it stops when it cannot derive an operator.
  - Mutated rules do not pass.
- **What it settles.** Nothing new. Through size 13 the 159 operators get a second route, and at size 14 the 365 do, since they have TAG-N too. The route shares only NEED with TAG-N. It uses neither #171's tables nor any census certificate.
- **What it leaves.** Operators in which the kinds repeat, like A and B, still need an argument for all levels. So do the four of #171's 54 above. The derivation refuses 95 % of the nested calls. The largest groups have x outside a nested call (6,482), an argument that is not a word (4,920), or bind only x (3,447). Closed arguments such as λu v.v could be added as constant letters, which would cover two of the five refused operators among #171's 54. The other three need letters that bind a variable used in the word.

**Next question:** when the kinds repeat, is closure at every level decidable from closure at a bound? One route is a pumping lemma for the monotone runs between peaks. Another is a finite abstraction of the level steps, with exact values for small steps and a sign above a threshold. Either would settle the remaining derived operators, A and B among them, without a hand Lemma 4. *(20 December 2026: [repeated-kinds](repeated-kinds.md) answers this for local processes, in which no rule puts letters in front of an argument, by the second route: a finite check with the signs of the level steps. A and B are not local; #177 asks the question for passing processes.)* *(20 December 2026, #177: [passing-processes](passing-processes.md) answers it for 18 of the 70 passing processes, A and B among them, with Lemma C and a finite walk along chains of argument words.)*

## Commands

```sh
python3 -B experiments/small-census/wordproc.py
python3 -B experiments/small-census/wordproc.py --operator 'λx y z.y (x (x (λu.z))) z' --explain
python3 -B experiments/small-census/wordproc.py --sizes 1 2 3 4 5 6 7 8 9 10 11 12 13 --reach 5 --closure 3 --shard I --of 4 --out OUT13-I.tsv
python3 -B experiments/small-census/wordproc.py --sizes 14 --reach 5 --closure 3 --shard I --of 8 --out OUT14-I.tsv
```

- The first runs the 14 checks and prints `14 of 14 checks PASS`. Before #176 it ran 13 checks in about 4 s.
- The second prints the rules and the results for one operator.
- The third and fourth write one line per operator. With four shards through size 13 and eight at size 14 they take 15 s in all, on twelve processes. §4 counts these lines.
- `--recheck FILE --reach 5 --closure 3` rechecks the operators that a size run closes at every level, in under a second.
