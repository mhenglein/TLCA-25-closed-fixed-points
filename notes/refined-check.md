# Refined check

23 December 2026 · [Issue #187](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/187) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/187#issuecomment-8008991536) · base b9928c3 · [script](../experiments/small-census/refinedcheck.py)

**Status: not reviewed.** Q001 stays open. Lemmas D and V are ordinary proofs about the normal reading of [normal-folds](normal-folds.md) (#183) and the front closure of [front-counts](front-counts.md) (#184), which are not reviewed either. Lemma V rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which is cited and not reproved. The script imports `wholestack.py`, and through it the scripts that it loads, all unchanged. Nothing new is settled. The 8 processes that the check now accepts were already closed at every level, by Theorem M (iii), Lemma S and Theorem W″, and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

#187 asks for a refinement of Lemma Z, with a proof, that accepts the 8 closed head-X processes that the check refuses, and still refuses the 17 unbounded ones. This note gives one. It changes two things, both read off the rules.

- **Lemma D (§1): pairs of adjacent letters.** The *pair closure* is the least set A of pairs (y, f) and set E of entry pairs with these properties:
  - each pair (y, f) is a normal letter y at level ≥ 1 and what follows it: a letter, a stop or the end of the word;
  - each entry pair is the count and the first symbol of an entry;
  - A starts from the roots, and E from (0, end);
  - each rule word of a letter of A is built on the rest, with what follows the letter, or on an entry of E.

  Every word in every tree has its pairs in A, and every entry that a letter takes has its pair in E. The front closure of front-counts keeps letters and counts, but not which letter can follow which.
- **Lemma V (§2): fronts of depth d.** A state of the size-change test is a letter with the first d letters of the front of its rest, as A allows them.
  - Calls from the blocks of those d letters get graphs.
  - In place of (NT), the condition (NT′) asks only that no call from the block of a later letter can keep the top level.

  Under (S), (NT′) and the size-change test (SC′), the recursion of the weight ends for every letter and front that occur together in a word whose pairs lie in A. So the rank of Theorem L falls along every edge of every tree (Theorem V and Corollary V).
- **The count (§3).** With d = 2, the check reads the same 414 of the 438 head-X processes as before. It accepts all 397 closed ones among them, 237 with NEED, and refuses all 17 unbounded ones. It keeps the 389 that Lemma Z accepts, and adds the 8 that Lemma Z refuses. Of the 8:
  - (NT′) alone accepts 2;
  - A accepts 5 more;
  - d = 2 accepts the last, λx y z.y (λu v.y) (x (x z)).
- **The pairs are needed (§4).** In those 5, the recursion of the weight meets a call that it is already making, on a word of the front closure: w(Dv₁ | Dv₂) calls itself, or w(Dv/1₁ | Dv₂) in one of them.
  - That word has a pair outside A. In these reduced processes, φ puts K's before every letter at level ≥ 1, and they fold into the letter before it, so no such pair occurs in a tree.
  - So no weight of Theorem L exists on the front closure of these 5, and no condition on that closure can accept them.

So the check from the rules accepts every closed head-X process that it reads. The other 41 of the 438 are the 17 unbounded ones and the 24 that it does not read, which Theorem M (i) closes. With Theorem M, every one of the 1,017 closed word processes derived through size 14 is now closed by a check from its rules, and both checks refuse the 17 unbounded ones (§5).

## 1. Lemma D

The normal reading, its letters and its entries are those of [normal-folds §1](normal-folds.md#1-lemma-n). The front closure (L, P) and the set 𝓡 are those of [front-counts §1](front-counts.md#1-front-entries-and-lemma-g).

- Every step is −1 or 0, so a rule word built at level 1 and at level ≥ 2 stands for every level.
- As in [several-words §3](several-words.md#3-the-check-on-the-reduced-processes) and [whole-stack §3](whole-stack.md#3-corollary-y), all of this applies to the reduced processes P′ and to P₁, each with its `put`.

**Pairs.** Let v be a letter at level ≥ 1 of a normal word V, with normal letter y. Its *pair* is (y, f), where f is what follows v in V:

- the normal letter of the next letter, if that letter has level ≥ 1;
- a stop, if it has level 0;
- the end, if v is the last letter.

The *symbol* of an entry (p, U) is the first letter of U, read in the same way, or the end if U is empty. Its *pair* is (p, its symbol).

**The pair closure.** It is the least pair of a set A of pairs and a set E of entry pairs with these properties.

1. The pairs of the normal words of the roots, at n = 1 and at n ≥ 2, are in A, and (0, end) is in E.
2. Take (y, f) in A, with y = x/m, and a rule word left to y, built by y at level 1 or at level ≥ 2.
   - If the word is built on the rest, build it on (m, ε), followed by f.
   - If it is built on the taken word, build it on (p, ε) for each (p, g) in E, followed by g.

   Let N be the normal word so built, and q its count. Then:
   - the pairs of N followed by f or g are in A: those within N, and that of the last letter of N if it has level ≥ 1;
   - if it is the first rule word left to y and f is a letter, the pair of the entry (q, N followed by f or g) is in E.
3. A count of 60 stands for every count from 60 on, as in front-counts. From the saturation of [normal-folds §2](normal-folds.md#2-the-closure), which lies below 60, the letters kept in a rule word no longer change.
   - If a first rule word built on a count of 60 keeps no letter, its count grows with the count below it.
   - In that case, (q′, its symbol) is in E for every q′ from q to 60.

Property 2 builds only on the entries of E, and the front closure builds on every count of P. So by induction the letters of A lie in L and the counts of E lie in P. Let 𝓡_A be the set of normal words whose pairs all lie in A. Then 𝓡_A ⊆ 𝓡. A suffix of a word of 𝓡_A lies in 𝓡_A, since its pairs are pairs of the word.

**Lemma D.**

1. For every root W, the normal word of nf(W) lies in 𝓡_A.
2. In the normal reading of a word of 𝓡_A, every entry that a letter takes has its pair in E.
3. Every child of a word of 𝓡_A in the normal reading lies in 𝓡_A.

*Proof.* Part 1 is property 1. For parts 2 and 3, let V ∈ 𝓡_A, with letters v₁, …, v_q before its first stop. Show by induction on i two things: the entry that v_i takes has its pair in E, and every entry on the stack has its word in 𝓡_A. A count of 60 or more is read as 60 throughout.

- Before v₁ the stack is empty, and v₁ takes (0, ε). Its pair (0, end) is in E.
- Let v_i have normal letter y = x/m. Let its pair be (y, f), which lies in A.
  - The rest R_i after v_i is a suffix of V, so it lies in 𝓡_A, and its symbol is f.
  - By induction, v_i takes an entry (p, U) whose pair (p, g) is in E, and U lies in 𝓡_A.
  - v_i builds each rule word left to it on (m, R_i) or on (p, U). The new entry is (q, N U′), where U′ is R_i or U.
  - As `put` shows, N and q depend only on three things: the rule word, whether v_i has level 1, and the count m or p. So N and q are those of property 2. For counts of 60 or more, property 3 covers q.
  - The pairs of N U′ are of three kinds: those within N, that of the last letter of N with the symbol of U′, which is f or g, and those of U′. The first two kinds lie in A by property 2, and U′ lies in 𝓡_A. So N U′ lies in 𝓡_A.
- Every normal letter pushes at least one entry, in front. So if v_(i+1) has level ≥ 1, it takes the entry of the first rule word left to v_i. Then f is the normal letter of v_(i+1), and by property 2 the pair of that entry lies in E.

The children of V are the rest after its first stop, which is a suffix of V, and the words of the entries left on the stack. So all of them lie in 𝓡_A. ∎

**Corollary D.** By [Corollary N](normal-folds.md#1-lemma-n), nf maps the tree of each root W onto the normal tree of nf(W). By Lemma D, that tree lies in 𝓡_A.

In λx y z u.y y (x (x u)), reduced by several-words, A has 4 pairs: Dv followed by a stop or the end, and Dv/1 followed by Dv or Dv/1. E holds (0, end), (0, stop) and (1, Dv/1). The front closure has the same letters, Dv and Dv/1, and lets either follow either.

## 2. Lemma V

**Occurring together.** A letter y at level ≥ 1 and a front s *occur together in 𝓡_A* if some word of 𝓡_A has a letter y whose rest has the front s.

**Theorem V.** Suppose (S). Suppose also that the recursion defining w(y | s) ends whenever y and s occur together in 𝓡_A. Then the rank falls along every edge of the normal tree of every word of 𝓡_A.

*Proof.* Follow the proof of [Theorem G](front-counts.md#2-the-check-on-the-front-closure), with Lemma D in place of Lemma G. It uses only the weights of the letters of a word V and of its children, each given the front of what follows it. When V lies in 𝓡_A, so do its children, so each of these letters occurs together with its front in 𝓡_A. So all these weights are defined. ∎

**Calls stay in 𝓡_A.** Let y and s occur together in a word V of 𝓡_A.

- The suffix of V after the last stop before y lies in 𝓡_A, so we may take y before the first stop of V.
- By [Lemma E](look-ahead-weights.md#3-lemma-e), each P in own(y, s) gives a child P R_y of V. That child lies in 𝓡_A by Lemma D.
- A call w(P_j | c_j) made by w(y | s) has as c_j the front of what follows P_j in P R_y. So P_j and c_j occur together in P R_y.

**States.** Fix d ≥ 1. A *state* is a pair (y, t) of a normal letter y and a sequence t = t₁ … t_k of at most d normal letters, such that:

- y, t₁, …, t_k is a path in A: (y, t₁), (t₁, t₂), … all lie in A;
- t₁, …, t_(k−1) extend;
- k = d, or t_k restarts, or A lets a stop or the end follow the last letter of y t.

If y and s occur together, then y and the first d letters of s form a state. Its parameters are a, the level of y, and b₁, …, b_k, the levels of t₁, …, t_k.

**Chains.** Let y restart. Its first rule word, built by y on the rest with its own K's, has the normal word L₁ and the count p₀. For q = 1, 2, …, as long as t₁, …, t_q extend, the first rule word of t_q, built on the chain with the count p_(q−1) that the chain carries, has the normal word F_q and the count p_q. A count of 60 stands for every count from 60 on, as in property 3 of §1. So when F_q keeps no letter, p_q runs over every count from the one computed to 60.

- L₁ is *guarded* if it holds a stop or a restart, and every letter of it up to and including the first of them has step ≤ −1. This is (NT)(d) of [normal-folds §3](normal-folds.md#3-lemma-e-theorem-l-and-lemma-z-on-the-normal-reading).
- A letter z′ of a word is *open* in it if three things hold:
  - z′ can weigh: it restarts, or has a later rule word built on the rest;
  - z′ is not a stop;
  - no stop or restart follows z′ in the word.

**(NT′).** There is no path y, s₁, …, s_q, z in A with q ≥ d such that:

- y restarts, and L₁ is not guarded;
- s₁, …, s_q extend, and F₁, …, F_q hold no stop and no restart;
- a rule word of z built on the taken word, built on the chain with the count p_q, has an open letter.

**(SC′).** Each call that can keep the top level gets a size-change graph. The graph has an arc to a′ and an arc to each b′_r, each marked ≥ or >. The target of the call is (z′, t′), where z′ is the letter called and t′ is the first d letters of its context. There are two kinds of call.

1. **Kind 1: a letter z′ in a rule word of y built on the rest, at step σ, that can weigh and is not a stop.**
   - The arc a → a′ is > if σ < 0, and ≥ if σ = 0.
   - The context is the letters after z′ in that word, then t.
   - A letter of the word at step σ′ gives a → b′, marked > if σ′ < 0. The letter t_q gives b_q → b′ ≥.
2. **Kind 2: an open letter z′ in a block of t_r, for some r ≤ k.** The block is a rule word of t_r built on the taken word, on the chain with the count p_(r−1). The call also needs three things: y restarts, L₁ is not guarded, and F_(r−1), …, F₁ hold no stop and no restart.
   - The arc b_r → a′ is >, by (S).
   - The context is the letters after z′ in the block, then those of F_(r−1), …, F₁, then those of L₁, then t.
   - A letter of the block gives b_r → b′ >, and a letter of F_q gives b_q → b′ >.
   - A letter of L₁ at step σ′ gives a → b′, marked > if σ′ < 0. The letter t_q gives b_q → b′ ≥.

In both kinds, a context runs past its own letters and t only if they hold fewer than d letters in all. Then t is shorter than d, so the front of the rest ends after t, and so does the front of the context. So each call has one target.

Close the graphs under composition along paths of states. **(SC′)** holds if every graph in the closure that goes from a state to itself, and equals its own square, has an arc a > a′ or b_r > b′_r for some r.

**Lemma V.** Under (S), (NT′) and (SC′), the recursion defining w(y | s) ends whenever y and s occur together in 𝓡_A.

*Proof.* Follow the proof of [Lemma Z](look-ahead-weights.md#5-lemma-z). Take a chain of calls (y₀, s₀) → (y₁, s₁) → … that starts from a pair that occurs together. Since calls stay in 𝓡_A, every pair in it occurs together. Let T_i be the top level of y_i s_i.

1. **T never rises**, as in Lemma Z.
2. **The calls that keep T.** Say the chain is infinite. From some call on, it keeps the top level, at T. Take a call w(P_j | c_j) from (y, s) in that part, and let t be the first d letters of s. Since the chain goes on, P_j can weigh and is not a stop.
   - If P_j lies in a rule word of y built on the rest, the call is of kind 1. Its context is the rest of that word, then s, since the first rule word of y comes last in the prefix of a chain.
   - Otherwise P_j lies in a block: a rule word built on the taken word by the r-th letter s_r of s, on the chain.
     - The letters of the block and of F_(r−1), …, F₁ have level ≤ T − 1, by (S).
     - So c_j can keep T only if it passes them and reaches s or a letter of L₁ at step 0.
     - So no stop or restart follows P_j in its block, and none lies in F_(r−1), …, F₁.
     - Also L₁ is not guarded: otherwise c_j ends at the first stop or restart of L₁, after letters of step ≤ −1 only.
     - The letters y, s₁, …, s_r are adjacent in a word of 𝓡_A, so they form a path in A. If r > d, this contradicts (NT′), with q = r − 1.
     - So r ≤ d, s_r = t_r, and the call is of kind 2.
3. **The levels follow the arcs.** This holds by (S), as in Lemma Z. The letters of t are letters of s, with the same levels. The target state is (P_j, the first d letters of c_j).
4. **A contradiction**, by the size-change principle, as in Lemma Z.

So every chain of calls is finite. Each call makes finitely many calls, so by König's lemma the recursion ends. ∎

**Corollary V.** Suppose (S), (NT′) and (SC′) hold on the pair closure of a one-word head-X process, for some d. Then for every n the tree at level n is finite, and Fⁿ w has a normal form. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes. The same holds for a process that several-words reduces, with the pair closure of P′, and for one of the 24 of whole-stack, with that of P₁.

*Proof.* For a one-word process, Lemma V and Theorem V give the rank on the normal tree of every word of 𝓡_A, and Corollary D puts the tree of every root there. The proofs of [Corollary J](several-words.md#3-the-check-on-the-reduced-processes) and [Corollary Y](whole-stack.md#3-corollary-y) use the front closure only through three facts: Lemma G, Theorem G, and that a suffix of a word of 𝓡 lies in 𝓡. Lemma D, Theorem V and the same fact for 𝓡_A take their place. ∎

**(NT) and (NT′).** (NT) implies (NT′) for every d, since each case of (NT) rules out the path of (NT′):

- under (a) no letter restarts;
- under (b) F₁ holds a restart or a stop;
- under (c) no rule word built on the taken word has a letter;
- under (d) L₁ is guarded.

So Lemma V weakens (NT). It also changes the states and graphs of (SC), and this note does not prove that (SC) implies (SC′). On the corpus, Lemma V loses none of the processes that Lemma Z accepts (`check`).

## 3. The count

| Processes | Read | Closed | Lemma Z on the front closure | Lemma V on the pair closure, d = 2 |
| --- | ---: | ---: | ---: | ---: |
| one-word | 169 | 159 | 158 | 159 |
| reduced by Lemmas J and Q | 221 | 218 | 211 | 218 |
| P₁ of whole-stack | 24 | 20 | 20 | 20 |
| build on two taken words | not read | 24 | – | – |

Both checks refuse all 17 unbounded processes that they read: 10 one-word, 3 reduced and 4 P₁. The 8 that Lemma V adds:

| Process | Read as | Closed by | NEED | Lemma Z | Accepted with |
| --- | --- | --- | --- | --- | --- |
| λx y z.y (λu v.y) (x (x z)) | one-word | Theorem W″ | yes | (NT) fails | d = 2 |
| λx y z u.y (λv.y) (x (x u)) | reduced | Theorem M (iii) | no | (NT) fails | (NT′) |
| λx y z u.y (x (x u)) (λv.y) | reduced | Lemma S | yes | (NT) fails | (NT′) |
| λx y z u.y y (x (x u)) | reduced | Theorem M (iii) | no | (NT) fails | A |
| λx y z u v.y y (x (x u)) | reduced | Theorem M (iii) | no | (NT) fails | A |
| λx y z u v.y (x (x v)) y | reduced | Theorem M (iii) | yes | (NT) fails | A |
| λx y z u v.y y (x (x v)) | reduced | Theorem M (iii) | yes | size-change test | A |
| λx y z u.y y (λv.x (x u)) | reduced | Lemma S | yes | size-change test | A |

The last column names the first change that accepts the process, in the order (NT′), A, d = 2.

- Theorem W″ is that of [passing-processes §5](passing-processes.md#5-theorem-w-and-the-70), Theorem M (iii) that of [letter-multisets §2](letter-multisets.md#2-theorem-m), and Lemma S that of [word-processes §3](word-processes.md#3-invariants-and-lemma-s).
- 5 of the 8 have NEED, and 237 of the 397.
- A has at most 24 pairs. A closure has at most 1,295 size-change graphs, and in 221 of the 397 there are none.
- In 6 processes a count of E reaches 60. The front closure takes every count in these 6 as well, and Lemma Z already accepted all of them.
- d = 1 with A accepts 396, all but λx y z.y (λu v.y) (x (x z)). d = 3 accepts the same 397 as d = 2.

**λx y z.y (λu v.y) (x (x z)).** Its letters are those of [front-counts §4](front-counts.md#4-the-count): the extenders Dk/1 and Dv/2, and the restarts Dv and Gv.

- Dv and Gv push K K and the rest as their first rule word. So L₁ is empty, p₀ = 2, and L₁ is not guarded.
- A lets Dv/2 follow Dv and Gv. Dv/2 builds Dv one level lower on the chain. With the chain's 2 K's that is Dv/2, an extender, and the count becomes 0.
- A lets Dv follow Dv/2. Dv builds Dv one level lower on the taken word, which on the chain with count 0 is an open letter Dv.
- So with d = 1, the path Dv, Dv/2, Dv breaks (NT′). With d = 2, that block gets graphs.
- A chain past the second letter needs a second extender after Dv/2, which must be Dv/2 again. On a chain with count 0 its first rule word is Dv, a restart. So (NT′) holds, and (SC′) has 20 graphs and no loop.

**λx y z u.y y (x (x u)).** Dv restarts, and its rule word on the rest has no letter. A lets only a stop or the end follow Dv, so the only state of Dv is (Dv, –). With no letter after a restart there is no call of kind 2, and with no letter in a rule word on the rest there is no call of kind 1. So (SC′) has no graph. It has none in the other 4 that need A either:

- in λx y z u v.y y (x (x u)), A is the same as here;
- in λx y z u v.y y (x (x v)) and λx y z u.y y (λv.x (x u)), A holds the single pair (Dv, end);
- in λx y z u v.y (x (x v)) y, A also holds only (Dv, end), but there Dv extends, and the restart Dv/1 of the front closure lies in no pair.

## 4. Why the pairs

`cycles` reads the 8 on every normal word over the front closure with levels ≤ 3 and length ≤ 3.

- **The 5 that need A.** The recursion of the weight meets a call that it is already making: w(Dv₁ | Dv₂) on Dv₁ Dv₂, and w(Dv/1₁ | Dv₂) on Dv/1₁ Dv₂ in λx y z u v.y (x (x v)) y. Since Φ(P | s) is the sum of the weights that it calls, a chain of calls from w(y | s) back to itself would give w(y | s) ≥ 1 + w(y | s). So no weight of Theorem L exists on the front closure of these 5, and no condition that certifies one there can accept them.
- **The other 3.** The recursion ends on every such word.

The pairs (Dv, Dv) and (Dv/1, Dv) of these words are not in A, and they cannot occur in a tree:

- In a reduced process, φ puts i(x) K's before each letter x at level ≥ 1, and none before a stop ([several-words §1](several-words.md#1-lemma-j)). In these 5, every letter of the front closure comes from Dv, and i(Dv) ≥ 1.
- A K after a letter folds into it, and a letter with at least as many K's as it has rule words is replaced by K's. So in the words of the trees, Dv is directly followed only by a stop or the end. In λx y z u v.y (x (x v)) y, where i(Dv) = 3, Dv/1 does not occur at all.
- The front closure keeps letters, not their neighbours, so it cannot see this. A can.

## 5. The whole corpus

[derived-corpus](derived-corpus.md) and [last-process](last-process.md) close 1,017 of the 1,034 word processes derived through size 14, and the other 17 have a word that reaches itself or grows past 1,000 letters.

- The conditions of Theorem M close 1,006 from the rules and refuse 28: the 17 unbounded ones and 11 closed by separate arguments ([front-counts §8](front-counts.md#8-implications-and-next-question)).
- 7 of the 11 are one-word head-X processes. Lemma Z accepted 6 of them, and Lemma V accepts all 7.
- The other 4 are L1, L2 and the 2 closed by Lemma S. Lemma Z accepted L1 through several-words and L2 through whole-stack, and Lemma V accepts all 4.

So the two checks from the rules, Theorem M and Lemma V, close all 1,017, and each refuses the 17 unbounded ones. Theorem M is not needed for the 397 that Lemma V accepts. Lemma V is not needed for the 24 that it does not read.

## 6. Validation

`python3 -B experiments/small-census/refinedcheck.py` prints `9 of 9 checks PASS` in about 75 seconds. With `--levels 2 --length 5 --reach 8 --words 30000 --sample 4000` it prints the same in about 310 seconds.

| Check | Default run | Larger run |
| --- | --- | --- |
| scope | 414 processes read, 24 not read; every step 0 or −1; the letters of A in L and the counts of E in P; a count of E reaches 60 in 6, where the front closure takes every count | same |
| check | Lemma V with d = 2 accepts all 397 closed processes read, 237 with NEED; refuses the 17 unbounded; keeps the 389 of Lemma Z and adds the 8 | same |
| depths | with A: d = 1 accepts 396 closed, d = 2 and d = 3 accept 397; with every pair: 391, 392, 392; no unbounded process at any depth | same |
| pairs | Lemma D on 221,869 normal words with levels ≤ 3, length ≤ 4 and pairs in A, 714,256 children; the roots | 397,251 words with levels ≤ 2 and length ≤ 5, 1,094,283 children; the roots |
| weight | on those words of the 397 accepted: the recursion ends and the rank falls along 683,981 edges | 1,065,064 edges |
| reached | 16,785 words for n ≤ 6, at most 20,000 a process, all with pairs in A; every tree of the 397 explored whole, the rank falls along every edge | 156,557 words for n ≤ 8, at most 30,000 a process; 394 of the 397 explored whole, the rank falls along every edge reached |
| sample | 16,000 random words with pairs in A, levels ≤ 12 and length ≤ 12, in the 8; the rank falls along 40,291 edges | 32,000 words, 80,612 edges |
| cycles | the 5 that need A loop on the front closure, at Dv₁ Dv₂ or Dv/1₁ Dv₂; the other 3 end on every word with levels ≤ 3 and length ≤ 3 | same |
| mutants | all fail | same |

The mutants:

- **A from the roots alone**, with no closure, accepts all 17 unbounded processes. Lemma D fails for it on Dv₂ in λx y z.y (x (x z)).
- **E without the entries of first rule words**, so that rule words built on the taken word use only (0, end), fails Lemma D on Dv₁ Dv₂ in λx y z.y (x (x z)).
- **Every arc strict** accepts all 17 unbounded processes.
- **Chains without their counts**, so that blocks are built on chains with no K's, accepts 7 unbounded processes, first λx y z.y (λu.x (x z)) y.
- **Every pair** in place of A refuses 5 of the 8, and **d = 1** refuses λx y z.y (λu v.y) (x (x z)).

The two Lemma D mutants fail on words with levels ≤ 2 and length ≤ 4.

`wholestack.py`, `severalwords.py`, `frontcounts.py`, `normalfold.py`, `lookahead.py` and `wordcorpus.py` are unchanged.

From a clean clone of 69660c3, both runs print `9 of 9 checks PASS`, in 142 and 374 seconds with up to four runs at a time, and each matches the run above line for line. `--process` prints the verdicts of §3. The scripts that `refinedcheck.py` loads, and the other scripts of small-census, still print all their checks PASS. `scripts/reproduce.py` reports `PASS`, with the formal step `NOT_RUN`, since Lean is not installed. The checkout has no changes before or after. The clean-clone run of this note's final commit is recorded on [#187](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/187).

## 7. Failed and inconclusive attempts

- **(NT′) alone.** The first prototype kept the front closure and d = 1, and read (NT) only where the proof of Lemma Z uses it.
  - It accepted λx y z u.y (λv.y) (x (x u)) and λx y z u.y (x (x u)) (λv.y), and no unbounded process.
  - It refused the other 6 of the 8: λx y z.y (λu v.y) (x (x z)) by (NT′), and the other 5 by the size-change test, with a loop at (Dv, Dv) or (Dv/1, Dv).
- **A with d = 1** accepted 7 of the 8. It still refused λx y z.y (λu v.y) (x (x z)), by (NT′) on the path Dv, Dv/2, Dv.
- **d = 2 with every pair** accepts λx y z.y (λu v.y) (x (x z)) and the 2 of (NT′), but not the other 5. By §4, no refinement of the graphs alone could accept those 5.
- **H1 of the claim, clearing letters,** was not tried, since it is not needed. A accepts λx y z u v.y y (x (x v)) and λx y z u v.y (x (x v)) y, the two that build on padding words.
- **The count of 60, repaired.**
  - The first version of the script kept a count of 60 in E as it was. That is not sound when a first rule word built on it keeps no letter, since its count then grows with the count below it.
  - In 6 processes a count reaches 60. A second version refused those 6, and so lost 6 that Lemma Z accepts.
  - The final version reads 60 as every count from 60 on, as the front closure does, and property 3 of §1 covers the counts that follow. It accepts the 6 again.
- **The cap of `reached`, repaired.** The first larger run printed FAIL for `reached`. The check then also asked that the exploration of every accepted process end below the cap.
  - For n ≤ 8, the trees of λx y z.y y (x (x (λu.z))), λx y z.y (λu.y) (x (x z)) and λx y z.y (λu.y) (λu.x (x z)) have more than 30,000 normal words. No edge failed in them.
  - As in front-counts and whole-stack, `reached` now passes when no edge fails, and names the processes whose trees it does not explore whole.
- **Fronts past t.** The first version also built the fronts of a context past t from A. A context runs past t only when it holds fewer than d letters, so those fronts never occur, and the script builds one target per call.
- **(NT′) is not tested by a mutant.** Without (NT′), the size-change test gives the same verdicts on the corpus. As with (NT) in [look-ahead-weights §8](look-ahead-weights.md#8-failed-and-inconclusive-attempts), the graphs then miss calls, so such an acceptance would prove nothing.

## 8. Limits

- **Review.** Not reviewed. The proofs of Lemmas D and V are short, but they are new.
- **The readings.** Corollary V applies Lemma E, Theorem L and the normal reading to P′ and P₁ through `put`, as several-words and whole-stack do.
- **The size-change principle** is cited, not reproved. The closure of graphs stops at 200,000, and the most any process here needs is 1,295.
- **Bounded checks.** The brute force is bounded: the short words, the trees for n ≤ 6 (n ≤ 8 in the larger run, where 3 explorations stop at 30,000 words), the random sample, and the words of `cycles`.
- **The levels.** Builders at level 1 and at level 2 stand for every level because every step is −1 or 0. With other steps the levels would need another abstraction.
- **d.** The check uses d = 2. On the corpus, d = 3 gives the same verdicts.
- **Refusals.** Lemma V gives a sufficient condition, so a refusal settles nothing. The 17 unbounded processes are unbounded by the runs of `wordcorpus.py`, not by this check.
- **No operator is newly settled.**

## 9. Implications and next question

- **What #187 asked.**
  - The refinement exists. With d = 2 and A, the check accepts the 8, and it still refuses all 17 unbounded processes, so H4 holds.
  - (NT) only where it is used accepts 2 of the 8 on its own.
  - H3, two-letter fronts, is needed for λx y z.y (λu v.y) (x (x z)) alone.
  - The pairs of adjacent letters, which the claim did not plan, are needed for the other 5, since no weight exists on the front closure there.
  - H1 is not needed.
- **One check from the rules.** With Theorem M, every closed word process derived through size 14 is closed by a check from its rules (§5). Both checks are mechanical, so both can run on derived processes beyond size 14 without new arguments.
- **What it does not change.** #171 settles every operator through size 14 in any case.

**Next question:** what do these checks give beyond size 14? Derive the word processes of the normal operators of size 15 with a nested call x (x S), as [word-processes §4](word-processes.md#4-corpus) does through size 14. Then run Theorem M and Lemma V on them: does every process that the runs do not find unbounded pass one of the two checks?

*(24 December 2026, #188: no. At size 15 they leave 8 of the 2,126 derived processes, in which a letter builds on two taken words, and builds letters both on a taken word and on the rest. Lemma S closes 4 of them, and Lemma I of [size-15-words](size-15-words.md) the other 4.)*

## Commands

```sh
python3 -B experiments/small-census/refinedcheck.py
python3 -B experiments/small-census/refinedcheck.py --levels 2 --length 5 --reach 8 --words 30000 --sample 4000
python3 -B experiments/small-census/refinedcheck.py --process 'λx y z.y (λu v.y) (x (x z))'
```

- The first runs the nine checks with the defaults and prints `9 of 9 checks PASS`.
- The second runs them with the larger parameters of §6.
- The third prints, for one operator, its letters as the check reads them, A, E, the verdict of Lemma Z, and those of Lemma V for d = 1, 2 and 3, with A and with every pair.
