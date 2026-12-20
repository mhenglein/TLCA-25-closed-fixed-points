# Weighted letters

20 December 2026 · [Issue #177](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177#issuecomment-7893709560) · base c1771e9 · [script](../experiments/small-census/wordweights.py)

**Status: not reviewed.** Q001 stays open. Theorem P and Corollary P are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordchains.py`, and through it `wordlevels.py` and `wordproc.py`, unchanged. Through size 14 nothing new is settled, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[passing-processes](passing-processes.md) closes 18 of the 70 passing processes through size 14 at every level and refuses 52. 41 of the 52 have a level step 0. In each, a rule builds two letters at the same level, such as Dv_(k−1) Dv_(k−1), in front of an argument, so the words of Fⁿ w hold more and more letters at one level. For λx y z.y (x (x z)) and each n ≤ 8, Fⁿ w reaches a word with 2^(n−1) letters at one level, and in each of the 41 the most letters at one level grows with n (§4). So the invariants of #173 do not bound the length of a word at a fixed level ([repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds)), and the checks of #173 and #177 refuse these processes.

This note closes all 41 at every level without invariants, by a weight on the letters that every edge of a tree of words lowers.

- **Theorem P (§2).** Weigh a word by Φ(W), the sum of c^k over its letters other than K, k their level. Here c is one more than the most letters other than K in one rule word. Let every head be X, and let every letter that a rule builds in front of an argument lie one level below its maker.
  - (a) If no rule builds a word on the rest, every child of every word weighs less than its parent.
  - (b) If some rule does, five more conditions on the rules and the root words do the same for words whose K's come first. Each child keeps its K's first. It weighs less than its parent, or as much with a lower first letter in a fixed order of the kinds.
- **Corollary P (§2).** Then every tree of words is finite. By Lemma U, Fⁿ w has a normal form for every n. With NEED, Lemma O gives infinitely many closed fixed classes.
- **The 41 (§3).** 29 meet (a) and 12 meet (b), all with c = 3. 22 of the 41 have NEED, so each of these 22 has infinitely many closed fixed classes. Like A and B in passing-processes, they reach this without Lemma 4 of #166.
- **The other 29 passing processes** are refused by the conditions. The weight alone has an edge that does not fall in each of them.
- **The count.** With the 18 of passing-processes, 59 of the 70 are closed at every level. 11 remain: the 7 whose argument words are runs of K, and the 4 with a letter of two arguments. *(20 December 2026: [letter-multisets](letter-multisets.md) closes 9 of the 11 by an order on letters, Theorem M, which contains Theorem P. So 68 of the 70 are closed, and the 2 left lack NEED.)*

The conditions read the rules and the root words only, not words reached for small n, so the check takes no time. The script tests the proof by brute force on every short word, on the words reached for n ≤ 8, and on random and mutated rules (§4).

## 1. The reading and the weight

`Process.children` reads a word W from the left with a stack of words ([word-processes §1](word-processes.md#1-derivation), [passing-processes §1](passing-processes.md#1-lemma-c-the-children-when-every-letter-takes-one-argument)).

- A letter other than K, at level k ≥ 1, takes s words from the front of the stack, s fixed by its kind. Once the stack is empty it takes fresh empty words.
- Its rule then pushes one word for each of its rule words, the first in front. That word is the rule word's letters, at level k plus their steps, followed by one of two things:
  - one of the words taken: the word is *built on an argument*;
  - the rest of W after the letter: the word is *built on the rest*.
- K takes one word and pushes nothing.
- A letter of level 0 other than K is a *stop*.
- The children of W are the rest of W after its first stop, followed by the stack at that point. Without a stop, they are the stack at the end of W.

This is the reading when the heads are X. When the head of a kind moves into an argument, the reading ends at that letter. In all 41 the heads are X. A word of K's only has no children: its K's take fresh words, and nothing is pushed.

**The weight.** Let m be the most letters other than K in one rule word, and at least 1. The count covers the words built on an argument, and those built on the rest whose letters are all at step −1. Let c = m + 1, and for a word W let

  Φ(W) = Σ c^k, over the letters of W other than K, k their level.

K weighs 0. A rule word of j ≤ m letters, one level below its maker at level k, weighs j c^(k−1) ≤ (c − 1) c^(k−1) = c^k − c^(k−1). That is less than its maker weighs. With c = m, a rule word of m letters would weigh as much as its maker. In all 41, m = 2, from Dv_(k−1) Dv_(k−1), and c = 3.

**The tie order.** Fix an order of the kinds, with ranks 0, 1, 2, … Let Ψ(W) be the rank of the first letter of W other than K, or −1 if there is none.

## 2. Theorem P

**Theorem P.** Let every kind have its head at X. Let every letter other than K, in every rule word built on an argument, have step −1.

- **(a)** If no rule word is built on the rest, then Φ(C) < Φ(W) for every child C of every word W.
- **(b)** Otherwise, suppose also:
  - **b1.** No rule word built on an argument holds a K.
  - **b2.** Every rule word built on the rest is a run of K's followed by one of two things:
    - letters at step −1 only;
    - one letter at step 0, of a kind other than its maker's.

    Write x ≺ κ when the rule of κ builds x at step 0 on the rest.
  - **b3.** ≺ has no cycle, and the order of the kinds ranks x below κ whenever x ≺ κ.
  - **b4.** In every root word, the K's come before the other letters.
  - **b5.** R1 or R2 holds:
    - **R1.** For any kinds κ and λ, if the i-th rule word of κ is built on the rest, then i < s_λ, and no rule word of λ is built on its argument i.
    - **R2.** Every kind takes one word, and its first rule word is built on that argument.

  Take a word W whose K's come first, and a child C of W. Then the K's of C come first, and either Φ(C) < Φ(W), or Φ(C) = Φ(W) and Ψ(C) < Ψ(W).

*Proof of (a).* Every word A on the stack has a set S_A of positions of letters other than K read before it, with

  Φ(A) ≤ Σ over t in S_A of (c^(k_t) − c^(k_t − 1)),

where k_t is the level of the letter at t. This holds by induction along the reading.

- A fresh empty word has S = ∅ and weighs 0.
- Let the letter at t, of level k ≥ 1, take words a_0, …, a_(s−1).
  - For a rule word P built on argument i, it pushes P′ a_i, where P′ is the letters of P at level k − 1. Put S = S_(a_i) ∪ {t}.
  - P has j ≤ m letters other than K, so Φ(P′ a_i) ≤ m c^(k−1) + Φ(a_i) ≤ (c^k − c^(k−1)) + Φ(a_i). With the bound for a_i, this is the bound for S.
  - Every position in S_(a_i) is read before t, so S is again a set of distinct positions.
- K only removes a word.

Every pushed word holds its maker in S, so S_A is never empty for a word on the stack. So a child A from the stack weighs less than the sum of c^(k_t) over S_A, which is at most Φ(W). The one other kind of child is the rest after a stop at t. It weighs Φ(W) minus the weight of W up to t, at most Φ(W) − 1, since the stop weighs c^0 = 1. ∎

*Proof of (b).* Write W = K^a V with V free of K. The front K's find the stack empty and take fresh words. Call a word on the stack an *argument word* if it was built on an argument, and a *rest word* if it was built on the rest.

*No letter builds on a rest word.*

- **Under R1.** Let the letter κ push a rest word as its i-th word. No K follows κ in W. If the next letter λ is not a stop, the rest word is then the i-th from the front, and since i < s_λ, λ takes it. Since λ builds nothing on its argument i, the word is dropped. So the only rest words on the stack are those of the letter just read, and no letter builds on one. A stop, or the end of W, returns them as children.
- **Under R2.** Every letter takes the front word. Its first rule word is built on that word and becomes the new front word. So the front word is always an argument word, or a fresh word before the first letter, and no letter takes a rest word.

So every argument word is built on a fresh word or on an argument word.

*K's first.*

- By b1 and the step above, every argument word is free of K.
- A rest word built by the letter at t is K^j P′ Y_t. Here P′ is free of K by b2, and Y_t, the rest of W after t, is a suffix of V.
- The rest after a stop is also a suffix of V.

So every child has its K's first.

*The weight.* Argument words are built on fresh or argument words, so they keep the bound of (a), with the same proof. So argument words, and the rest after a stop, weigh less than W.

Take a rest word built by the letter at t, of kind κ and level k. It is K^j P′ Y_t, and it weighs

  Φ(P′) + Φ(Y_t) = Φ(W) − Φ(W before t) − c^k + Φ(P′).

- If the letters of P are all at step −1, then Φ(P′) ≤ m c^(k−1) < c^k, so the child weighs less than W.
- If P is one letter x at step 0, then Φ(P′) = c^k, so the child weighs Φ(W) − Φ(W before t).
  - That is less than Φ(W) unless no letter other than K comes before t, that is, unless the letter at t is the first letter of W other than K.
  - In that case Ψ(W) is the rank of κ and Ψ(C) is the rank of x. Since x ≺ κ, b3 ranks x lower. ∎

**Depth.** Under (a), a path down from W has at most Φ(W) edges. Under (b), Ψ takes at most r + 1 values for r kinds, so at most r edges in a row keep Φ. A path then has at most Φ(W) + (Φ(W) + 1) r edges.

**Corollary P.** Let F derive a process that meets (a), or (b). Then Fⁿ w has a normal form for every n ≥ 1. If NEED also holds, F has infinitely many closed fixed classes.

*Proof.*

- The root words at level n have the same letters for every n, at levels n plus their steps (`Process.roots`). So b4 holds at every n if it holds at one.
- Under (b), by b4 and Theorem P, every word of the tree has its K's first, so Theorem P applies to each of them.
- Every word has finitely many children, and by Theorem P every path down from a root is finite. So the tree of words is finite (König's lemma), and Lemma U of [word-processes §1](word-processes.md#1-derivation) gives the normal form.
- NEED says that every reduct of Fⁿ w has w free. So the normal form contains w, and Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) applies, as in Theorem W of [word-processes §3](word-processes.md#3-invariants-and-lemma-s). ∎

Unlike Theorem W, Theorem W′ and Theorem W″, Corollary P needs no invariants and no closure at a level bound.

## 3. The 41

| The 41 | With NEED | Without | Rule words on the rest |
| --- | ---: | ---: | --- |
| (a) | 16 | 13 | none |
| (b) under R2 | 6 | 0 | Gv_k at step 0, and the rest, each behind up to two K's; the tie order is Gv < Dv |
| (b) under R1 | 0 | 6 | the rest, bare or behind one K, which the next letter takes and drops |
| All | 22 | 19 | |

Three of them, with their rules as `--operator` prints them:

- **λx y z.y (x (x z)), case (a).**

  ```
  Gv_k with a, r… → rest with Dv_k-1 a, r…
  Dv_k with a, r… → rest with Dv_k-1 Dv_k-1 a, r…
  ```

- **λx y z.y (x (x z)) y, case (b) under R2.**

  ```
  Gv_k with a, r… → rest with Dv_k-1 a, rest, r…
  Dv_k with a, r… → rest with Dv_k-1 Dv_k-1 a, rest, Gv_k rest, r…
  ```

  The rule of Dv builds Gv at step 0 on the rest, so Gv ≺ Dv. A word Dv_k Y has the child Gv_k Y, of the same weight. The order Gv < Dv breaks the tie.
- **λx y z u.y (x (x z)) y, case (b) under R1.**

  ```
  Gv_k with a, b, r… → rest with Dv_k-1 a, rest, r…
  Dv_k with a, b, r… → rest with Dv_k-1 Dv_k-1 a, rest, r…
  ```

  Each letter takes two words. The bare rest that it pushes second is taken by the next letter and dropped.

**(a), with NEED (16):**

- λx y z.y (x (x z)) z
- λx y z u.y (x (x z)) z
- λx y z u.y u (x (x u))
- λx y z.y (x (x z)) (λu.z)
- λx y z.y (λu.x (x z)) z
- λx y z u v.y (x (x z)) z
- λx y z u v.y u (x (x u))
- λx y z u.y (x (x z)) (λv.z)
- λx y z u.y (λv.u) (x (x u))
- λx y z u.y (λv.x (x z)) z
- λx y z u.y u (x (x (λv.u)))
- λx y z u.y y (x (x (λv.u)))
- λx y z u.y z (x (x (λv.u)))
- λx y z.y (x (x z)) (λu v.z)
- λx y z.y (x (x z)) z z
- λx y z.y (λu.x (x z)) (λu.z)

**(a), NEED not shown (13):**

- λx y z.y (x (x z))
- λx y z u.y (x (x z))
- λx y z u v.y (x (x z))
- λx y z u v w.y (x (x z))
- λx y z u v w a.y (x (x z))
- λx y z u.y (x (x z)) u
- λx y z u.y z (x (x u))
- λx y z u v.y (x (x z)) u
- λx y z u v.y (x (x z)) v
- λx y z u v.y v (x (x u))
- λx y z u v.y z (x (x u))
- λx y z u.y (x (x z)) (λv.u)
- λx y z u.y (λv.z) (x (x u))

**(b) under R2, all with NEED (6):**

- λx y z.y (x (x z)) y
- λx y z.y (x (x z)) (λu.y)
- λx y z.y (x (x z)) (λu v.y)
- λx y z.y (x (x z)) y y
- λx y z.y (x (x z)) y z
- λx y z.y (x (x z)) z y

**(b) under R1, NEED not shown (6):**

- λx y z u.y (x (x z)) y
- λx y z u.y y (x (x u))
- λx y z u v.y (x (x z)) y
- λx y z u v.y y (x (x u))
- λx y z u.y (x (x z)) (λv.y)
- λx y z u.y (λv.y) (x (x u))

The other 29 passing processes are refused:

- 14 because a head moves into an argument;
- 14 because a rule builds a word that b2 does not allow on the rest, such as Dv_(k−1) Gv_k;
- 1 because a rule builds a K behind a letter on the rest.

A step 0 behind a step −1 makes the word on the rest weigh c^(k−1) + c^k, more than its maker.

## 4. Validation

`python3 -B experiments/small-census/wordweights.py` prints `5 of 5 checks PASS`, in one to two minutes.

- **corpus.**
  - Of the 41, 29 meet (a) and 12 meet (b), and 22 have NEED.
  - All 41 rebuild nf(Fⁿ w) for n ≤ 3, as the size runs of #167 ask before Lemma O.
  - The other 29 are refused: a head 14, a rest word 14, a K on the rest 1. At levels ≤ 2 and length ≤ 4, the weight alone has an edge that does not fall in each of the 29.
- **brute.** For each of the 41 the script takes every word at levels ≤ 3 and length ≤ 4, and at levels ≤ 2 and length ≤ 5; under (b), every such word whose K's come first. That is 2,373,179 words and 6,193,311 edges, and every child lies below its parent.
- **reached.**
  - The words reached for n ≤ 8 number 17,475, with 211,509 edges. Every edge falls, and every word under (b) has its K's first.
  - On 2,167 edges, all in the 6 processes under R2, the weight ties and Ψ falls.
  - Every tree is within the depth bound. The deepest has 135 edges, with bound 2,187, for λx y z.y (x (x z)) at n = 8.
  - In each of the 41 the most letters at one level grows with n: 1, 2, 4, …, 128 for λx y z.y (x (x z)) at n = 1, …, 8.
- **random.**
  - The script draws random rules of 2 or 3 kinds. 250 rule sets that meet (a) and 250 that meet (b) all pass the brute force, at levels ≤ 2 and length ≤ 4, or length ≤ 3 with three kinds.
  - Of every tenth refused rule set, 208 of 216 have an edge that does not fall under the weight alone.
- **mutations.**
  - The script makes small changes to the rules of four of the 41: a step changed, a letter added in front of a rule word, a K added behind one, another base, a rule word left out, the rule words rotated, an argument more or less, a letter at step 0 added on the rest.
  - 100 mutations meet the conditions, and all pass the brute force.
  - 143 are refused, and the weight alone fails on 142 of these.

The default checks of `wordproc.py` (14 of 14), `wordlevels.py` (6 of 6) and `wordchains.py` (4 of 4) pass unchanged. `scripts/reproduce.py` passes from a clean clone of the commit.

The run over files reads the 286 lines of the run of #173 over the operators whose kinds repeat. It accepts exactly the 41: (a) 29, (b) 12, and 245 refused.

## 5. Failed and repaired attempts

- **The weight alone, under R2.** Without Ψ, the 6 processes under R2 have edges on which Φ ties: Dv_k Y has the child Gv_k Y. The run for n ≤ 8 finds 2,167 such edges. The order Gv < Dv breaks every one of them.
- **c = m.** With c = 2, the word Dv_(k−1) Dv_(k−1) that Dv_k builds on an argument weighs as much as its maker, and Φ ties on those edges. This was seen in a scratch run before the script, and it follows from §1.
- **The names of random kinds.** The first full run of the default checks failed with an IndexError in the check `random`. Its random rule sets named their kinds A, B and C, but `wordproc.py` reads the shape of a stop from the name of its kind. They are now named Gv, Dv and Dk. The three checks before it had passed. The repaired run passes all five.
- **The tie order without ties.** The first verdicts printed an order of the kinds for the 6 processes under R1, where no rule builds a letter at step 0 on the rest and nothing ties. They now say so instead.

## 6. Limits

- Not reviewed. Theorem P is about the processes of `wordproc.py`. Lemma U rests on their symbolic head normal forms, which are checked against NbE only for small n. Here each of the 41 rebuilds nf(Fⁿ w) for n ≤ 3.
- NEED comes from `need.py`, which is not reviewed.
- The brute force covers short words only: levels ≤ 3 and length ≤ 4, and levels ≤ 2 and length ≤ 5, for the 41, and levels ≤ 2 and length ≤ 4 (3 with three kinds) for random and mutated rules. It tests the proof; it does not replace it.
- The conditions are sufficient, not necessary. They ask for heads at X, argument words at step −1, and a narrow shape of words on the rest. They refuse all 11 processes left, and on one refused mutation the weight alone passes the brute force.
- The run over files reads the output of `wordlevels.py --from`, which is not committed. The commands of [repeated-kinds](repeated-kinds.md#commands) produce it.
- Nothing new is settled through size 14, since #171 settles every operator.

## 7. Implications and next question

- **What #177 asked.** The 41 with a level step 0 need no bound on the length of a word at a fixed level. Every rule word weighs less than the letter that builds it, so the weight falls along every edge, however long the words grow.
- **What it settles.** Nothing new through size 14. 22 operators get a second, mechanical route to infinitely many classes, through NEED and Lemma O, without Lemma 4 of #166. With the 18 of passing-processes, 59 of the 70 passing processes are closed at every level, and 26 of the 59 have NEED.
- **Beyond the corpus.** The conditions read the rules and the root words only. So they apply at any size, to any operator that `wordproc.py` derives, at no cost.
- **What it leaves.** 11 of the 70: the 7 whose argument words are runs of K, and the 4 with a letter of two arguments. In each, some rule builds a word such as Dv_(k−1) Gv_k or K Dk_(k−1) Gk_k on the rest, which outweighs its maker under Φ.

**Next question:** does a weight per kind close the 11? Let Φ_w(W) be the sum of w(κ) c^k over the letters other than K.

- Take w(G) = 1, w(D) = 2 and c = 3. Then Dv_(k−1) Gv_k weighs 2·3^(k−1) + 3^k = 5·3^(k−1), less than the 6·3^(k−1) of Dv_k.
- `wordweights.py --kind-weights` prints an exploration, not a check, with these weights.
  - In 9 of the 11, every edge reached for n ≤ 7 falls, and so does every edge from every word at levels ≤ 2 and length ≤ 4.
  - The two exceptions are λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)), two of the four of #171. In each, 15 reached edges do not fall.
- A proof would extend Theorem P to:
  - weights per kind;
  - argument words that are runs of K;
  - for the two processes with two arguments, words built on the rest words of the letter before.

*(20 December 2026: [letter-multisets](letter-multisets.md) answers with an order in place of weights. An order on letters, compared as multisets, closes the same 9 by a proof (Theorem M). In the first of the two exceptions, a reached child arises from its parent by putting letters in, so no weight per kind with weights that are not negative closes it.)*

## Commands

```sh
python3 -B experiments/small-census/wordweights.py
python3 -B experiments/small-census/wordweights.py --operator 'λx y z.y (x (x z)) y'
python3 -B experiments/small-census/wordweights.py --from LEVELS-0.tsv … LEVELS-7.tsv
python3 -B experiments/small-census/wordweights.py --kind-weights
```

- The first runs the five checks and prints `5 of 5 checks PASS`.
- The second prints the rules, the verdict, NEED, the brute force, and the edges and depths for n ≤ 8 of one operator.
- The third reads the lines that the run over files of [repeated-kinds](repeated-kinds.md#commands) writes, and adds the verdict to each line.
- The fourth prints the exploration of the next question.
