# Word families

20 December 2026 · [Issue #178](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/178) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/178#issuecomment-7896212568) · base 1e305ef · [script](../experiments/small-census/wordfamilies.py)

**Status: not reviewed.** Q001 stays open. The lemmas are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. The script imports `wordmultisets.py`, and through it `wordweights.py`, `wordchains.py`, `wordlevels.py` and `wordproc.py`, all unchanged. Nothing new is settled through size 14, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

Four derived word processes through size 14 had no argument at every level. [derived-corpus §5](derived-corpus.md#5-the-last-two) leaves two, both with NEED. [letter-multisets §4](letter-multisets.md#4-the-last-two) leaves the other two, without NEED (#177). The conditions of Theorem M refuse all four. In three of them, a reached child arises from its parent by putting letters in, so no order on letters closes them. For A4, L1 and L2 below, this note lists every word reached, in a few families with the levels as parameters. It reads off the children of each family word, and gives a rank that falls along every edge.

| Name | Operator | NEED | Words at level n | Section |
| --- | --- | --- | --- | --- |
| A4 | λx y z.y y (λu.x (x (λv.z))) | yes | at most 3n(n+1)/2 | §2 |
| L1 | λx y z u.y y (x (x (λv.z))) | no | n + 8, for n ≥ 3 | §3 |
| L2 | λx y z u.y (λv.y) (x (x z)) | no | n + 11, for n ≥ 3 | §4 |

- **Theorem A4 (§2).** For every n, the tree of words of A4 at level n is finite. So Fⁿ w has a normal form for every n, and Lemma O gives A4 infinitely many closed fixed classes. The six families are the runs of K Dk, falling and rising, the staircases, the runs of Gk, the letters Dk_a and the empty word.
- **Theorems L1 and L2 (§3, §4).** For n ≥ 3, the trees are exactly the n + 8 and n + 11 words listed. So Fⁿ w has a normal form for every n. Neither has NEED, so Lemma O gives them no classes.
- **The order.** In L2, every edge between family words falls in the multiset order Gk < Gv < Dv < Dk. That answers the next question of [letter-multisets §8](letter-multisets.md#8-implications-and-next-question). In A4 and L1, some edges put letters in. Their ranks use where the letters sit: the level where a run of Dk meets a run of Gk.
- **The count.** Of the 704 derived processes with NEED through size 14, 693 are now closed at every level. Of all 1,034, 1,016 are. 17 have a word that reaches itself or grows past 1,000 letters. One is open: λx y z.y (λu.y) (x (x (λu.z))), with NEED (§5). All 70 passing processes of [passing-processes](passing-processes.md) are closed at every level. *(22 December 2026, #179: [last-process](last-process.md) closes it at every level with a weight on words. So 694 of the 704 with NEED, and 1,017 of the 1,034, are closed at every level, and none is open.)*

## 1. The reading

The reading is that of [word-processes §1](word-processes.md#1-derivation), as `wordproc.py` implements it. A word is read from the left with a stack of words, empty at the start.

- A letter of level k ≥ 1 takes the words that its rule asks for from the front of the stack. When the stack is empty, it takes the empty word ε. It pushes the words that its rule builds, in order, in front of the stack. Every head here is X, so the reading goes on with the next letter.
- A letter other than K at level 0 is a *stop*. Its children are the rest of the word, then the words on the stack.
- When the word ends, its children are the words on the stack.

In the rules below, a and b are the words taken, and R is the rest of the word after the letter. K takes one word and pushes nothing. Each section runs the same way:

1. A lemma gives the stack after a run of letters.
2. A table lists the children of each family word, and each row follows from the lemma.
3. A rank falls along every edge of the table.
4. The root at level n is a family word.

**Lemma F.** Let a set of words hold the root at level n and be closed under children. Let a rank into a well-founded order fall along every edge between its words. Then the tree at level n is finite, and Fⁿ w has a normal form.

*Proof.* Every word has finitely many children, and every path down from the root is finite, since the rank falls. By König's lemma the tree is finite. Lemma U of word-processes §1 gives the normal form. ∎

## 2. A4

Let F = λx y z.y y (λu.x (x (λv.z))). Its rules are those of [derived-corpus §3](derived-corpus.md#3-the-85):

- Gk_k takes a and pushes K Dk_(k−1) a.
- Dk_k takes a and pushes K Dk_(k−1) Gk_k R, then K Dk_(k−1) a.

The root at level n is Dk_(n−1). The families are:

| Family | Word | Parameters |
| --- | --- | --- |
| E | ε | |
| D(a) | Dk_a | a ≥ 0 |
| V(a, b) | K Dk_a K Dk_(a−1) … K Dk_b, a falling run | a ≥ b ≥ 0 |
| U(c, d) | K Dk_c K Dk_(c+1) … K Dk_d, a rising run | d ≥ c ≥ 0 |
| S(a, b) | V(a, b) Gk_(b+1) … Gk_(a+1), a staircase | a ≥ b ≥ 0 |
| G(m) | Gk_1 … Gk_m | m ≥ 1 |

U(c, c) and V(c, c) are the same word, K Dk_c.

**Lemma R.** Read from an empty stack.

- (a) Let 1 ≤ j ≤ a, and let Z be a word. In V(a, j) Z, the stack after Dk_j is K Dk_(j−1) Gk_j Z, then U(j−1, a−1).
- (b) Let 1 ≤ c ≤ d. After U(c, d), the stack is K Dk_(d−1) Gk_d, then V(d−1, c−1).
- (c) Read a run Gk_(b+1) … Gk_m with a word P at the front of the stack. The run leaves V(m−1, b) P in its place, and the rest of the stack as it was.

*Proof.* (a) By induction on a − j. The first K takes ε. Dk_a takes ε, and pushes K Dk_(a−1) Gk_a R, then K Dk_(a−1), which is U(a−1, a−1). If j = a, then R = Z. If j < a, the stack after Dk_(j+1) is K Dk_j Gk_(j+1) R′, then U(j, a−1). The next K takes the front word. Dk_j takes U(j, a−1), and pushes K Dk_(j−1) Gk_j Z, then K Dk_(j−1) U(j, a−1), which is U(j−1, a−1).

(b) The first K takes ε. Dk_c takes ε, and pushes K Dk_(c−1) Gk_c R, then V(c−1, c−1). From then on, each K takes the front word. Each Dk_i with c < i ≤ d takes V(i−2, c−1), and pushes K Dk_(i−1) Gk_i R, then V(i−1, c−1). After Dk_d the rest R is empty.

(c) Each Gk_i takes the front word, and pushes it with K Dk_(i−1) in front. ∎

**Lemma A4.** The children of the family words are:

| Word | Children |
| --- | --- |
| E | none |
| D(0) | E |
| D(a), a ≥ 1 | S(a−1, a−1), V(a−1, a−1) |
| S(a, b), b ≥ 1 | S(a, b−1), U(b−1, a−1) |
| S(a, 0) | G(a+1), then U(0, a−1) if a ≥ 1 |
| G(m) | V(m−1, 0) |
| V(a, b), b ≥ 1 | S(b−1, b−1), U(b−1, a−1) |
| V(a, 0) | E, then U(0, a−1) if a ≥ 1 |
| U(c, d), 1 ≤ c < d | S(d−1, d−1), V(d−1, c−1) |
| U(0, d), d ≥ 1 | U(1, d) |

*Proof.*

- **D(a).** Dk_0 is a stop with rest ε. For a ≥ 1, Dk_a takes ε, and pushes K Dk_(a−1) Gk_a, then K Dk_(a−1). The word ends there.
- **S(a, b), b ≥ 1.** Let Z = Gk_(b+1) … Gk_(a+1). By (a), the stack after Dk_b is K Dk_(b−1) Gk_b Z, then U(b−1, a−1). By (c), the run Z turns the front word into V(a, b) K Dk_(b−1) Gk_b Z, which is S(a, b−1).
- **S(a, 0).** For a ≥ 1, by (a), the stack after Dk_1 is K Dk_0 Gk_1 R, then U(0, a−1). The next K takes the front word. Dk_0 is a stop with rest Gk_1 … Gk_(a+1), which is G(a+1). For a = 0, the K takes ε and Dk_0 stops.
- **G(m).** Gk_1 takes ε and pushes K Dk_0. By (c), the rest of the run turns it into V(m−1, 0).
- **V(a, b).** As for S(a, b), with Z empty. For b ≥ 1, the stack at the end is K Dk_(b−1) Gk_b, which is S(b−1, b−1), then U(b−1, a−1). For b = 0, the stop Dk_0 has rest ε.
- **U(c, d).** For c ≥ 1, this is (b). For c = 0, the K takes ε, and Dk_0 is a stop with rest U(1, d). ∎

So every child of a family word is a family word.

**The rank.** For a family word W, let τ(W) be its top level, the largest level of a letter other than K, with τ(E) = −1. Order the words by τ, and words of the same τ by r:

| Word | τ | r |
| --- | ---: | ---: |
| E | −1 | 0 |
| G(m) | m | 0 |
| V(a, b), b < a | a | 0 |
| S(a, b) | a + 1 | b + 1 |
| V(a, a) | a | a + 2 |
| U(c, d), c < d | d | 2d + 2 − c |
| D(a) | a | 3a + 3 |

Every edge of Lemma A4 falls. Most children have a lower τ. The others keep τ and have a lower r:

- D(a) → S(a−1, a−1) and V(a, a) → S(a−1, a−1), with r falling from 3a + 3 or a + 2 to a;
- U(c, a) → S(a−1, a−1) for c ≥ 1, with r falling from 2a + 2 − c to a, since c < a;
- S(a, b) → S(a, b−1) and S(a, 0) → G(a+1), with r falling by one;
- U(0, d) → U(1, d), with r falling from 2d + 2 to 2d + 1. For d = 1, U(1, 1) is V(1, 1), and r falls from 4 to 3.

**Theorem A4.** For every n ≥ 1, the tree of words of F at level n is finite. Its words are family words with top level at most n − 1, so it has at most 3n(n+1)/2 words. Fⁿ w has a normal form for every n, and F has infinitely many closed fixed classes.

*Proof.* The root at level n is D(n−1). By Lemma A4, every word below it is a family word, and τ never grows along an edge. For t ≥ 0, the family words with τ ≤ t are:

- 1 of E;
- t + 1 of D;
- (t+1)(t+2)/2 of V;
- t(t+1)/2 of U with c < d;
- t(t+1)/2 of S;
- t of G.

That makes 3(t+1)(t+2)/2 in all. Lemma F applies with the rank. F has NEED ([derived-corpus §3](derived-corpus.md#3-the-85)), so Lemma O applies, as in [derived-corpus §4](derived-corpus.md#4-the-chain). ∎

The trees have 2, 5, 10, 17, 26, 38, 53, 71, 92 and 116 words for n = 1 to 10. For 4 ≤ n ≤ 60, the tree has exactly 3(n−1)(n−2)/2 + 8 words. That count is checked, not proved, and the theorem uses only the bound. The tree at level 4 is listed by `--show A4 4`. It holds D(3), S(2, b) for b = 2, 1, 0, G(3), V(2, 0), U(0, 1), and the tree of V(2, 2), which is that of D(2) with V(2, 2) in place of its root.

## 3. L1

Let F = λx y z u.y y (x (x (λv.z))). Its rules are those of [letter-multisets §4](letter-multisets.md#4-the-last-two):

- Gk_k takes a, b and pushes Dk_(k−1) a.
- Dk_k takes a, b and pushes Dk_(k−1) Gk_k R.

The root at level n is Dk_(n−1). Let t = n − 1 ≥ 1, and G(t) = Gk_1 … Gk_t. The families are:

| Family | Word | Parameters |
| --- | --- | --- |
| D(t) | Dk_t | |
| P(t, j) | Dk_(t−1) … Dk_j Gk_(j+1) … Gk_t | 0 ≤ j ≤ t − 1 |
| G(t) | Gk_1 … Gk_t | |
| R(t) | Dk_(t−1) … Dk_0 | t ≥ 2 |
| A′(t), B′(t) | Dk_0 Gk_1 Dk_0 G(t), Gk_1 Dk_0 G(t) | t ≥ 2 |
| A, B, C, E | Dk_0 Gk_1 Dk_0, Gk_1 Dk_0, Dk_0, ε | |

The edges P(t, j) → P(t, j−1) are the chain of letter-multisets §4. They put letters in, and the level j where the run of Dk meets the run of Gk falls by one.

**Lemma R1.** Read from an empty stack.

- (a) Let s ≥ j ≥ 1, and let Z be a word. In Dk_s … Dk_j Z, the stack after Dk_j is the single word Dk_(j−1) Gk_j Z.
- (b) Read a run Gk_(b+1) … Gk_m with P the only word on the stack. The run leaves the single word Dk_(m−1) … Dk_b P.

*Proof.* (a) Dk_s takes ε twice and pushes one word. Each later Dk_i takes that word and ε, and pushes Dk_(i−1) Gk_i R. (b) Each Gk_i takes the word and ε, and pushes it with Dk_(i−1) in front. ∎

**Lemma L1.** The children of the family words are:

| Word | Children |
| --- | --- |
| D(t) | P(t, t−1) |
| P(t, j), j ≥ 1 | P(t, j−1) |
| P(t, 0) | G(t), then A′(t); for t = 1, G(1) only |
| G(t) | R(t); for t = 1, C |
| R(t) | E, A |
| A′(t) | B′(t) |
| B′(t) | G(t), C |
| A | B |
| B | E, C |
| C | E |

*Proof.*

- **D(t).** Dk_t takes ε twice and pushes Dk_(t−1) Gk_t.
- **P(t, j), j ≥ 1.** By (a), the stack after Dk_j is Dk_(j−1) Gk_j Gk_(j+1) … Gk_t. By (b), the run Gk_(j+1) … Gk_t turns it into P(t, j−1).
- **P(t, 0).** For t ≥ 2, by (a), the stack after Dk_1 is Dk_0 Gk_1 followed by the rest Dk_0 G(t), which is A′(t). Dk_0 is then a stop with rest G(t). For t = 1, P(1, 0) is Dk_0 Gk_1, and Dk_0 stops at once.
- **G(t).** Gk_1 takes ε twice and pushes Dk_0. By (b), the rest of the run turns it into Dk_(t−1) … Dk_0.
- **R(t).** By (a), the stack after Dk_1 is Dk_0 Gk_1 Dk_0, which is A. Dk_0 is then a stop with rest ε.
- **A′(t), A and C.** The first letter is a stop, with rest B′(t), B or ε.
- **B′(t) and B.** Gk_1 takes ε twice and pushes Dk_0, which is C. Dk_0 is then a stop with rest G(t) or ε. ∎

**Theorem L1.** For n ≥ 3, the tree of words at level n is exactly the n + 8 words D(t), P(t, j) for 0 ≤ j < t, G(t), R(t), A′(t), B′(t), A, B, C and E, with t = n − 1. For n = 1 and n = 2 it has 2 and 5 words. Fⁿ w has a normal form for every n.

*Proof.* By Lemma L1, these are the words reached from D(t). The rank falls along every edge of the table:

| Word | E | C | B | A | R(t) | G(t) | B′(t) | A′(t) | P(t, j) | D(t) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rank | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 + j | 8 + t |

Lemma F applies. ∎

## 4. L2

Let F = λx y z u.y (λv.y) (x (x z)). Its rules are those of [letter-multisets §4](letter-multisets.md#4-the-last-two):

- Gk_k takes a, b and pushes Dv_(k−1) a.
- Gv_k takes a, b and pushes K R, then Dv_(k−1) a.
- Dk_k takes a, b and pushes Dk_(k−1) Gk_k R.
- Dv_k takes a, b and pushes K R, then Dk_(k−1) Gv_k R.

The root at level n is Dv_(n−1). Let t = n − 1 ≥ 1, and H(t) = Gk_1 … Gk_(t−1) Gv_t. The families are:

| Family | Word | Parameters |
| --- | --- | --- |
| D(t) | Dv_t | |
| Q(t, j) | Dv_(t−1) … Dv_(j+1) Dk_j Gk_(j+1) … Gk_(t−1) Gv_t | 0 ≤ j ≤ t − 1 |
| H(t) | Gk_1 … Gk_(t−1) Gv_t | |
| R(t) | Dv_(t−1) … Dv_0 | t ≥ 2 |
| KH(t), B′(t), A′(t) | K Dk_0 H(t), Gv_1 Dk_0 H(t), Dk_0 Gv_1 Dk_0 H(t) | t ≥ 2 |
| A, B, KC, C, K, E | Dk_0 Gv_1 Dv_0, Gv_1 Dv_0, K Dv_0, Dv_0, K, ε | |

**Lemma R2.** Read from an empty stack.

- (a) Let s > j ≥ 0, and let Z be a word. In Dv_s … Dv_(j+1) Z, the stack after Dv_(j+1) is K Z, then Dk_j Gv_(j+1) Z.
- (b) Read a run Gk_(b+1) … Gk_m with P the only word on the stack. The run leaves the single word Dv_(m−1) … Dv_b P.

*Proof.* (a) Dv_s takes ε twice and pushes two words built on its rest. Each later Dv_i takes those two, and pushes K R, then Dk_(i−1) Gv_i R. (b) Each Gk_i takes the word and ε, and pushes it with Dv_(i−1) in front. ∎

**Lemma L2.** The children of the family words are:

| Word | Children |
| --- | --- |
| D(t) | K, Q(t, t−1) |
| Q(t, j), j ≥ 1 | K, Q(t, j−1) |
| Q(t, 0) | H(t), KH(t), A′(t); for t = 1, H(1) only |
| H(t) | K, R(t); for t = 1, K, C |
| R(t) | E, KC, A |
| KH(t) | H(t) |
| B′(t) | H(t), KH(t), C |
| A′(t) | B′(t) |
| A | B |
| B | E, KC, C |
| KC and C | E |
| K and E | none |

*Proof.*

- **D(t).** Dv_t takes ε twice, and pushes K, then Dk_(t−1) Gv_t.
- **Q(t, j), j ≥ 1.** If j < t − 1, then by (a) the stack after Dv_(j+1) holds two words, and Dk_j takes both. If j = t − 1, Dk_j comes first and takes ε twice. Either way, Dk_j pushes the single word Dk_(j−1) Gk_j … Gk_(t−1) Gv_t. By (b), the run Gk_(j+1) … Gk_(t−1) turns it into P = Dv_(t−2) … Dv_j Dk_(j−1) Gk_j … Gk_(t−1) Gv_t. Gv_t takes P and ε, and pushes K, then Dv_(t−1) P, which is Q(t, j−1).
- **Q(t, 0).** For t ≥ 2, by (a), the stack after Dv_1 is K Dk_0 H(t), then Dk_0 Gv_1 Dk_0 H(t). Dk_0 is then a stop with rest H(t). For t = 1, Q(1, 0) is Dk_0 Gv_1, and Dk_0 stops at once.
- **H(t).** Gk_1 takes ε twice and pushes Dv_0. By (b), the run up to Gk_(t−1) gives Dv_(t−2) … Dv_0. Gv_t takes it and ε, and pushes K, then R(t). For t = 1, Gv_1 takes ε twice, and pushes K, then Dv_0.
- **R(t).** By (a), the stack after Dv_1 is K Dv_0, then Dk_0 Gv_1 Dv_0. Dv_0 is then a stop with rest ε.
- **KH(t) and KC.** The K takes ε. Dk_0 or Dv_0 is then a stop with rest H(t) or ε.
- **K.** The K takes ε, and the word ends with an empty stack.
- **B′(t).** Gv_1 takes ε twice. It pushes K followed by its rest, which is KH(t), then Dv_0. Dk_0 is then a stop with rest H(t).
- **B.** Gv_1 takes ε twice, and pushes K Dv_0, then Dv_0. Dv_0 is then a stop with rest ε.
- **A′(t), A and C.** The first letter is a stop, with rest B′(t), B or ε. ∎

**Theorem L2.** For n ≥ 3, the tree of words at level n is exactly the n + 11 words of the families with t = n − 1. For n = 1 and n = 2 it has 2 and 6 words. Every edge between family words falls in the multiset order of [letter-multisets §1](letter-multisets.md#1-the-order) with Gk < Gv < Dv < Dk. Fⁿ w has a normal form for every n.

*Proof.* By Lemma L2, these are the words reached from D(t). The rank falls along every edge of the table:

| Word | E | K | C | KC | B | A | R(t) | H(t) | KH(t) | B′(t) | A′(t) | Q(t, j) | D(t) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Rank | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 + j | 11 + t |

Lemma F applies.

For the multiset order, compare the letters other than K. On most edges, the child keeps only letters of its parent, with fewer copies. On the other edges, letters of the parent are replaced by letters below them:

- D(t) → Q(t, t−1). Dv_t becomes Dk_(t−1) and Gv_t.
- Q(t, j) → Q(t, j−1). Dk_j becomes Dv_j, Dk_(j−1) and Gk_j.
- Q(t, 0) → A′(t). Dv_(t−1) … Dv_1 becomes Gv_1 and Dk_0.
- H(t) → R(t). The run Gk_1 … Gk_(t−1) Gv_t becomes Dv_(t−1) … Dv_0, all below Gv_t.
- R(t) → A. Dv_(t−1) … Dv_1 becomes Dk_0 and Gv_1.
- B′(t) → C. Dv_0 replaces all its letters, and lies below Gv_1. ∎

The word Dv1 Gk2 of letter-multisets §4 has the child Dv1 K Gk2, which falls in no multiset order on letters. It is not a family word, so it is never reached.

## 5. The one left

λx y z.y (λu.y) (x (x (λu.z))) has NEED. Its rules are in derived-corpus §3:

- Gk_k takes a and pushes Dk_(k−1) a.
- Dk_k takes a and pushes Dk_(k−1) K Gk_k R, then Dk_(k−1) a.

Each Dk_k takes one word and pushes two, so the stack grows along a word. A later Dk takes a word built on a rest as its argument, and builds on it, so the words nest. For n = 1 to 9:

- its trees have 2, 5, 10, 16, 37, 108, 493, 3,239 and 27,934 words, with 132,784 edges in all;
- no word reaches itself;
- its longest words have 1, 3, 4, 5, 15, 27, 46, 68 and 97 letters.

From n = 6 on, the ratio of each tree to the one before is 2.9, 4.6, 6.6 and 8.6. It grows by about 2 at each step, so no short list of families is in sight. A scratch run at n = 10 finds 290,968 words, a ratio of 10.4, still with no word that reaches itself. It uses about 1 GB.

*(22 December 2026, #179: [last-process](last-process.md) shows that the tree is finite for every n. A map drops the letter K, and a weight that depends on the letters after each letter falls along every edge.)*

## 6. Validation

`python3 -B experiments/small-census/wordfamilies.py` prints `6 of 6 checks PASS`, in about a second.

- **rules.** For A4, L1 and L2, `wordproc.py` derives the rules given here. For n ≤ 30 the root is the family word named. NEED is yes, not shown and not shown. The tree of words rebuilds nf(Fⁿ w) for n ≤ 3.
- **reading.** Every family word with parameters ≤ 30 has exactly the children of Lemmas A4, L1 and L2, in order. That is 1,488, 616 and 647 words, with 2,911, 703 and 1,316 edges. No two family names spell the same word.
- **rank.** The rank falls along each of these edges.
- **reached.** For n ≤ 30, the words reached from the root are exactly the family words that the tables reach from it. Their number is n + 8 (L1) and n + 11 (L2) for n ≥ 3, and 3(n−1)(n−2)/2 + 8 (A4) for n ≥ 4.
- **order.**
  - In L2, all 1,316 edges fall in the order Gk < Gv < Dv < Dk.
  - In A4, 435 of the 2,911 edges put letters in, as K Dk1 Gk2 → K Dk1 K Dk0 Gk1 Gk2.
  - In L1, 435 of the 703 do, as Dk1 Gk2 → Dk1 Dk0 Gk1 Gk2.
- **open.** The trees of §5 for n ≤ 9, with NEED.

`--levels 60` also passes, in about 5 s. It covers the 5,673 family words of A4 with levels ≤ 60, and the trees for n ≤ 60.

The clean-clone run is recorded in the result comment on #178. It covers this script, the defaults of `wordcorpus.py`, `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`, all from a clean clone of the commit that adds this note.

## 7. Failed and inconclusive attempts

- **The families of A4 (scratch).** The scratch check of the six families passed on its first run. It covered the children, the rank, and the words reached for n ≤ 15. No lemma needed repair.
- **A typing of §5 in System F (by hand, inconclusive).** With w of type ∀α.α, F w and F² w have types in which y takes the type ∀X. X → μ → ρ. That type lets y take λu.y. The same scheme fails for F³ w. There, the argument G₂ (λu.z) has a type whose first argument is not a bare variable, so it cannot take the type ∀X. X → … that y needs. Other schemes are not tried.
- **Not tried.** A rank for §5 that is not a simplification order, and families with more than two parameters. *(22 December 2026: [last-process](last-process.md) gives such a rank for §5, a weight that depends on the letters after each letter.)*

## 8. Limits

- Not reviewed. The lemmas are about the processes of `wordproc.py`. Lemma U rests on their symbolic head normal forms, which are checked against NbE only for small n. Here the tree rebuilds nf(Fⁿ w) for n ≤ 3.
- The rules and roots come from `wordproc.py`. The roots are checked for n ≤ 30. Word-processes §1 derives the root for every n.
- NEED comes from `need.py`, which is not reviewed.
- The count 3(n−1)(n−2)/2 + 8 for A4 is checked for 4 ≤ n ≤ 60, not proved. Theorem A4 uses only the bound.
- L1 and L2 have no NEED, so their normal forms give no classes through Lemma O.
- Nothing new is settled through size 14, since #171 settles every operator.

## 9. Implications and next question

- **What #178 asked.** The next question of [derived-corpus §9](derived-corpus.md#9-implications-and-next-question) has a yes answer. The words reached from the root of A4 have a description with n as a parameter, and the tree is finite for every n. The same holds for the two that #177 leaves.
- **The count.** Through size 14, 693 of the 704 derived processes with NEED are closed at every level. So Lemma O gives each of them infinitely many closed fixed classes. #171 already settles them all, so this is a second route. Of the 1,034 derived processes, 1,016 are closed at every level. 17 have a word that reaches itself or grows past 1,000 letters for some n ≤ 5, and one is open. *(22 December 2026: with [last-process](last-process.md), 694 of the 704 and 1,017 of the 1,034, and none is open.)*
- **Families and orders.** An order on letters cannot see where the letters sit. The ranks here can: the level where a run of Dk meets a run of Gk. A list of families needs the words reached to have short forms, so it suits trees that grow slowly. A4's grow quadratically, and those of L1 and L2 linearly.
- **What it leaves.** One derived process through size 14 has no argument at every level: λx y z.y (λu.y) (x (x (λu.z))), with NEED. Its trees grow too fast for a short list of families. *(22 December 2026: [last-process](last-process.md) closes it with a weight instead.)*

**Next question:** is the tree of words of λx y z.y (λu.y) (x (x (λu.z))) finite for every n? It is for n ≤ 9, with 2, 5, 10, 16, 37, 108, 493, 3,239 and 27,934 words. *(22 December 2026: yes, for every n, by [last-process §5](last-process.md#5-the-theorem).)*

## Commands

```sh
python3 -B experiments/small-census/wordfamilies.py
python3 -B experiments/small-census/wordfamilies.py --levels 60
python3 -B experiments/small-census/wordfamilies.py --show A4 4
```

- The first runs the six checks and prints `6 of 6 checks PASS`.
- The second runs them with parameters and levels up to 60.
- The third prints the tree of A4 at level 4, with the family of each word. The other names are L1 and L2.
