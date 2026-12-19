# Normal forms of every iterate of the last two size-13 operators

19 December 2026 · [Issue #166](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/166) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/166#issuecomment-7872408092) · base 6766737 · [script](../experiments/small-census/nbe.py)

**Status: not reviewed.** Q001 stays open. The proof is by hand. The script checks its steps on actual terms and on words, and imports `census.py` and `template.py`, both unchanged. The settlement rests on Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates). It does not need NEED ([need-of-z](need-of-z.md)), which agrees with it.

## Result

**Theorem.** Let F be

    A = λx y z.y (λu.y) (x (x z))      or      B = λx y z.y y (x (x (λu.z))),

and let w be a variable. Then Fⁿ w has a normal form for every n ≥ 0.

- The normal form contains w (Lemma 6). NEED proved the same for every reduct ([need-of-z §7](need-of-z.md#7-what-need-leaves)). So **Lemma O gives both operators infinitely many closed β-fixed classes.** Hypothesis (b) of the injection, the question that #166 asked, is not needed.
- So **all 33 operators of #163 are settled**, none of the routes reviewed. All 126 operators of [unsettled-13.txt](../experiments/small-census/unsettled-13.txt) are now settled; [need-of-z §6](need-of-z.md#6-run-through-size-13) says how the other 124 are.
- **The proof (§1–§4).**
  - §1: Fⁿ w reduces to a context around one meta-term, built from a few letters.
  - §2: the normal form of the meta-term is a tree of *words* over these letters.
  - §3: along every edge of the tree a measure decreases: the word read from its variable end.
  - §4: invariants bound the length of every word by a function of n. So one n has finitely many words, and no path repeats one.
- **The normal forms are large** (exact, from the tree):

  | n | A: nodes of nf(Fⁿ w) | A: words | B: nodes of nf(Fⁿ w) | B: words |
  | --- | --- | --- | --- | --- |
  | 1 | 12 | 2 | 12 | 2 |
  | 2 | 35 | 6 | 30 | 5 |
  | 3 | 298 | 17 | 150 | 14 |
  | 4 | 468,133 | 50 | 9,918 | 44 |
  | 5 | 84,130,911,969,984,334,774 | 192 | 22,749,064,030,021,606 | 200 |
  | 6 | 101 digits | 976 | 102 digits | 1,305 |
  | 7 | 650 digits | 6,181 | 885 digits | 11,135 |

  Both are among the five nested calls of [census-13](census-13.md) whose F⁴ p has no normal form within the census bounds.

## 1. Unfolding

Write K N = λu.N with u fresh, G₀ = w, G_j = F G_(j−1) = F^j w, and D_j N = G_j (G_j N) for the actual terms. In the meta-terms below, a and b are fresh.

**B.** F M →β λy z.y y (M (M (K z))), so G_n →β λy z.y y (D_(n−1) (K z)). Define

    E₀ X = w (w (K X)),     E_k X = λb.X (E_(k−1) (V_k X)) (E_(k−1) b),     V_k X = λa.X (E_(k−1) a).

*Lemma 1B.* D_j (K X) →β* E_j X for every term X and every j ≥ 0.

*Proof.* For j = 0 both sides are w (w (K X)). Let j ≥ 1.
- G_j M →β λz.M M (D_(j−1) (K z)).
- So G_j (K X) →β* λz.X (D_(j−1) (K z)), since K X (K X) →β X. By induction this reduces to λz.X (E_(j−1) z), which is V_j X.
- Then D_j (K X) →β λz.G_j (K X) (G_j (K X)) (D_(j−1) (K z)) →β* λz.V_j X (V_j X) (E_(j−1) z) →β λz.X (E_(j−1) (V_j X)) (E_(j−1) z), which is E_j X. ∎

So Fⁿ w →β* λy z.y y (E_(n−1) z) for n ≥ 1. By confluence Fⁿ w has a normal form if E_(n−1) z has one, since y y [ ] has a variable head.

**A.** F M →β λy z.y (K y) (M (M z)), so G_n →β λy z.y (K y) (D_(n−1) z). Define the meta-terms

    D₀ N = w (w N),       D_k N = λb.N (K N) (E_(k−1) (U_k N)) (D_(k−1) b),    U_k N = λa.N (K N) (D_(k−1) a),
    E₀ X = w (w (K X)),   E_k X = λb.X (E_(k−1) (C_k X)) (D_(k−1) b),          C_k X = λa.X (D_(k−1) a).

*Lemma 1A.* For every j ≥ 0, the actual D_j N reduces to the meta D_j N, and the actual D_j (K X) to E_j X.

*Proof.* For j = 0 these are the definitions. Let j ≥ 1.
- For every M, G_j M →β λz.M (K M) (D_(j−1) z), with the actual D_(j−1). By induction the actual D_(j−1) z reduces to the meta one, so G_j N →β* U_j N.
- D_j N = G_j (G_j N) →β λz.G_j N (K (G_j N)) (D_(j−1) z). The first step again, with M = N, gives λz.N (K N) (D_(j−1) (K (G_j N))) (D_(j−1) z).
- By induction, D_(j−1) (K (G_j N)) →β* E_(j−1) (G_j N) →β* E_(j−1) (U_j N), and D_(j−1) z reduces to the meta one. This gives the meta D_j N.
- With N = K X, the head K X (K (K X)) reduces to X, and U_j (K X) →β* λa.X (D_(j−1) a) = C_j X. So D_j (K X) reduces to E_j X. ∎

So Fⁿ w →β* λy z.y (K y) (D_(n−1) z), and Fⁿ w has a normal form if D_(n−1) z has one.

## 2. Words

Each meta-term above is L₁ (L₂ (… (L_m x))) for letters L_i and a variable x. Write it as the **word** L₁…L_m and leave x implicit.
- **Letters.** B uses E_k (k ≥ 0) and V_k (k ≥ 1). A uses D_k and E_k (k ≥ 0), U_k and C_k (k ≥ 1), and K.
- **Level.** The level of a letter is its index; K has none.
- **Head normal forms.** A word that begins with E₀ or D₀ is already in head normal form: w (w (λu.X)) or w (w X), where X is the word after the first letter. A word that begins with K is λu.X. Any other nonempty word W is an abstraction λc.(W c).
- **Unwinding.** Head reduction of W c applies the letters from the left, one β-step each, to a list of argument words, which starts as the single variable c. The rules below use the following notation. "rest" is the word after the letter. "E_(k−1)·a" is the word a with the letter E_(k−1) put in front.

```text
B   E_k with a, r…   →  rest with  E_(k−1)V_k·rest, E_(k−1)·a, r…
    V_k with a, r…   →  rest with  E_(k−1)·a, r…
A   D_k with a, r…   →  rest with  K·rest, E_(k−1)U_k·rest, D_(k−1)·a, r…
    E_k with a, r…   →  rest with  E_(k−1)C_k·rest, D_(k−1)·a, r…
    U_k with a, r…   →  rest with  K·rest, D_(k−1)·a, r…
    C_k with a, r…   →  rest with  D_(k−1)·a, r…
    K   with a, r…   →  rest with  r…
```

- **Stops.** Unwinding stops when the letters run out, or at the first E₀ or D₀. Then the head is the variable of W, or w (w …), applied to the list.
- **Children.** The children of W are the words in the final list, and at E₀ or D₀ also the word after it.
- **Variables.** Variables are never substituted for, so normal forms do not depend on their names.

*Lemma 2.* If the tree of words below a word W is finite, the meta-term of W has a normal form: its head normal form with the normal forms of the children as arguments. Its size is the sum of the nodes that each word contributes. In particular the normal form of every word of the tree is a subterm of the normal form of W.

The root is E_(n−1) for B and D_(n−1) for A. Write L = n − 1 for its level.

## 3. The measure

For a word W, let top(W) be its highest level, with K ignored. Read W letter by letter from its variable end, and compare two words lexicographically in this reading; a word that runs out first is the smaller.
- Letters are compared by level first, then V_k < E_k for B, and C_k < U_k < E_k < D_k for A.
- K is below every letter.

Put C ≺ W if top(C) < top(W), or if the tops are equal and C is smaller in this reading. This is a strict total order on words.

*Lemma 3.* Every child C of every word W satisfies C ≺ W.

*Proof.*
- **Arguments put in front.** Take an argument put in front by the letter at position j. It ends with the word S after position j, and before S it has a letter below the letter of W at j:
  - V_k (put by E_k);
  - K or U_k (put by D_k);
  - C_k (put by E_k of A);
  - K (put by U_k).
  - Later letters only put letters in front of it, at the left end. So the child is smaller in the reading.
- **Top.** Every new letter has a level at most that of a letter of W, so top(C) ≤ top(W).
- **The variable.** The argument that starts as the variable receives only lowered letters, so its top is lower.
- **Stops and K.** The word after E₀ or D₀ is an end part of W, hence smaller. A word K X has the children of X, and X ≺ K X. ∎

## 4. Invariants and the length bound

Read the levels of a word from its variable end, as r₁, r₂, … (K ignored). A **peak** is an r_s larger than its neighbours, or than its one neighbour at an end.

**Ceiling.** In a sequence whose steps are ±1 and whose peaks strictly decrease, every value after a peak lies below it.
- Otherwise take the first position s after the peak with r_s at least the peak.
- Then r_(s−1) = r_s − 1.
- Going on from s while the sequence rises reaches a later peak of at least r_s, which is impossible.

In particular an end part of such a word keeps the property: its only possible new peak is its last value, and that lies below every earlier peak.

**Invariants of B** (levels at most L):
- I0. The letters are E_k with 0 ≤ k ≤ L and V_k with 1 ≤ k ≤ L.
- I1. Neighbouring letters differ by one level.
- I2. The letter before a V_k has level k − 1.
- I3. The peaks strictly decrease.

**Closed forms of B.** Under the rules of §2, an argument receives E_(k−1) from each letter that it meets while it is first, the last letter met standing first. It stops being first at the next E, which still adds its letter. Let W = P₁…P_m:
- t is the position of the first E₀, or m + 1 if W has none;
- j₁ < … < j_r are the positions of the E's before t;
- k_i is the level of P_(j_i), and S_j is the word after position j.

The children are:
- c₀ = E_(k(P_e)−1) … E_(k(P₁)−1), with e = j₁, or e = t − 1 if r = 0;
- c_i = E_(k(P_e)−1) … E_(k(P_(j_i+1))−1) E_(k_i−1) V_(k_i) S_(j_i) for 1 ≤ i ≤ r, with e = j_(i+1), or e = t − 1 for i = r;
- the word after E₀, if t ≤ m.

Under I2 the letters between E_(k_i) and the next E form a rising run V_(k+1) … V_(k+m), with k = k_i. So c_i begins with the valley E_(k'−1) E_(k+m−1) … E_(k−1) V_k, where k' = k_(i+1) = k + m ± 1 for i < r, followed by V_(k+1) … V_(k+m) E_(k') and the rest of W. For i = r the first letter E_(k'−1) is absent, and the run is followed by the stop E₀ or by nothing.

*Lemma 4B.* The root E_L has I0–I3. If a word has them, so does each of its children.

*Proof.*
- **I0–I2.** c₀ is E's with levels lowered by one, each at least 0 because letters before E₀ have level at least 1. In c_i:
  - E_(k'−1) stands next to E_(k+m−1), or to E_(k−1) if m = 0, and they differ by one level;
  - the E-run descends;
  - E_(k−1) V_k and the run V_k V_(k+1) … satisfy I1 and I2;
  - the rest is W's.

  An end part keeps I0–I2.
- **I3 for c_i.** Below, values are listed from the variable end. The part of c_i read from S_(j_i) is an initial part of the reading of W. V_k replaces E_k at the same level, so the peaks there do not change. The new values are k, k − 1, k, …, k + m − 1, and then k' − 1 if i < r.
  1. **i < r and k' = k + m + 1.** The only new peak is the last value, k + m. The retained E_(k') has value k + m + 1, and the values after it descend. By the ceiling, every retained peak is at least k + m + 1.
  2. **i < r, k' = k + m − 1 and m ≥ 1.** V_(k+m) is a peak of value k + m in W and in c_i. The one new peak, k + m − 1, lies below it.
  3. **i < r and k' = k − 1.** Then m = 0, and the values end k − 1, k, k − 1, k − 2. The new peak is k, at V_k. By the ceiling applied to E_k in W, every retained peak exceeds k.
  4. **i = r and W ends with the run.** The reading is k + m, …, k + 1, k, k − 1, k, …, k + m − 1. Its peaks are k + m, and k + m − 1 if m ≥ 1.
  5. **i = r and the stop is E₀.** The letter before E₀ has level 1 and must be E_(k_r) itself, so k = 1 and m = 0. Then c_r = E₀ V₁ S, and its one new peak, 1, lies below every retained peak by the ceiling applied to E₁ in W.
- **I3 for c₀ and the end part.** By I2, c₀ reads as a rising run with at most one step down at the end, so it has one peak. For the end part, see the ceiling. ∎

**Invariants of A** (levels at most L; "neighbours" skip no letter):
- J0. The letters are K, D_k and E_k with 0 ≤ k ≤ L, and U_k and C_k with 1 ≤ k ≤ L.
- J2. Take neighbouring letters X Y other than K. If X is E or C, then Y is C or U, one level up. If X is D or U, then Y is D or E, one level down. If X K Y are consecutive, then Y is D or E, one level above X.
- J3. The peaks, with K ignored, strictly decrease.
- J4. A K is the first letter, or stands between a D or U and a further letter.
- J5. The last letter is D or U, unless the word is K alone or empty.

So the letters spell the shape of the path from the left:
- C rises;
- U is a peak;
- D falls;
- E is a valley;
- K turns a fall into a rise.

Under J2:
- after E_k (k ≥ 1) comes a run C_(k+1) … C_(b−1) U_b with b ≥ k + 1, which ends before any E₀ or D₀ and before the end, by J5;
- after D_k or U_k comes either a K, or a D or E of level k − 1, or nothing.

**Closed forms of A.** By the rules of §2, every letter other than K puts D_(k−1) in front of the first argument. The K after a D_k or U_k removes the K·S that this letter has just put in front. So U_k K only adds a letter, D_k K leaves one argument, and a D, an E, or a U without K stops the first argument from being first. In a word that does not begin with K, D₀ or E₀, with S the word after the letter at hand, the children are:

- (a1) E_k with a run C_(k+1) … C_(b−1) U_b, U_b not followed by K: D_(b−1) … D_k E_(k−1) C_k S.
- (a2) the same with U_b K: D_b D_(b−1) … D_k E_(k−1) C_k S, since that argument also passes the K and the next letter.
- (b) D_k not followed by K: E_(k−1) U_k S.
- (c) D_k not followed by K: D_(k−2) K S if a D or E of level k − 1 ≥ 1 follows, and K S if E₀, D₀ or nothing follows.
- (d) D_k K: D_k E_(k−1) U_k S, where S begins with that K.
- (e) U_k not followed by K: as (c).
- (f) the variable: D_(k−1) for each letter other than K, from the first letter up to the first letter that stops it from being first, the last one first. That letter is the first D or E, or an earlier U not followed by K.
- (g) at E₀ or D₀: the word after it.

A word that begins with K has the children of the rest. A word that begins with E₀ or D₀ has the word after it.

*Lemma 4A.* The root D_L has J0, J2, J3, J4 and J5. If a word has them, so does each of its children.

*Proof.*
- **J0, J2, J4, J5.**
  - (a1) and (a2): D's fall to E_(k−1), and E_(k−1) C_k rises into the run.
  - (b): E_(k−1) U_k rises, and U_k is followed as D_k was, by a D or E one level down, or by nothing.
  - (c) and (e): D_(k−2) K followed by a letter of level k − 1 is allowed by J2 and J4. A lone K is allowed by J5.
  - (d): D_k E_(k−1) U_k K, then a letter of level k + 1.
  - (f): the letters before the first stop that stops the argument rise one level at a time: C's, then U, then possibly K and a D or E. So (f) is a falling run of D's.
  - (g) is an end part.
  - Every new level is at least 0.
- **J3, with K ignored and values listed from the variable end.**
  - (a1): the reading ends …, b, b − 1, …, k + 1, k, k − 1, k, …, b − 1. U_b is a retained peak of value b, since it is followed in W by a letter one level down or by nothing. The one new peak is b − 1.
  - (a2): the reading ends …, b + 1, b, …, k + 1, k, k − 1, k, …, b. The retained letter after the K has value b + 1, and the values after it descend. By the ceiling every retained peak is at least b + 1, and the one new peak is b.
  - (b): the reading ends …, k − 1, k, k − 1. The new peak k lies below every retained peak, by the ceiling applied to D_k in W. If S is empty, the reading is k, k − 1.
  - (c) and (e): the reading ends …, k − 1, k − 2. If the letter of level k − 1 becomes a peak, it lies below every retained peak, by the ceiling applied to D_k or U_k (value k) in W. With K ignored, K S reads as an end part.
  - (d): the reading ends …, k + 1, k, k − 1, k. By the ceiling the retained peaks are at least k + 1, and the one new peak is k.
  - (f): a rising run lowered by one has one peak.
  - (g): an end part. ∎

*Lemma 5 (length).* Take a word with levels in [0, L] that has I1 and I3, or J2 and J3 with K ignored. It has at most L² + L + 1 letters other than K. Under J4 it has at most that many K's, plus one.

*Proof.*
- Let the peaks be π₁ > … > π_u ≥ 0, with π₁ ≤ L.
- The path rises to π₁ in at most π₁ steps. Between consecutive peaks it falls and rises, in at most π_i + π_(i+1) steps. At the end it falls in at most π_u steps.
- That is at most 2(π₁ + … + π_u) ≤ L(L + 1) steps in all.
- By J4, each K other than a first one follows a D or U. ∎

**Proof of the theorem.**
- By Lemmas 4 and 5, the words below the root have bounded length, so there are finitely many of them.
- By Lemma 3, the words strictly decrease along every path, so a path repeats no word and has fewer edges than there are words.
- Each word has finitely many children. So the tree is finite, by König's lemma.
- By Lemma 2, E_(n−1) z and D_(n−1) z have normal forms, and by Lemma 1, so has Fⁿ w. ∎

The longest words seen have L² + 1 letters (B, n ≤ 8): the bound is nearly tight.

*Lemma 6.* For n ≥ 1 the normal form of Fⁿ w contains w.

*Proof.* The one-letter word E_k with k ≥ 1 has the child E_(k−1) on its fresh variable, by the form of c₀. Likewise D_k has the child D_(k−1), by (f). So the tree below the root E_L or D_L contains the word E₀ or D₀ alone. Its normal form w (w (λu.c)) or w (w c) contains w, and by Lemma 2 it is a subterm of the normal form of the root. ∎

## 5. Validation

`python3 -B experiments/small-census/nbe.py`: 19 of 19 checks PASS with the defaults, in 10 s. The larger bounds pass as well, in 76 s.

| Check | Result |
| --- | --- |
| `parse`: A and B are lines 20 and 27 of unsettled-13.txt | PASS |
| `nbe`: NbE equals `census.normalize` on Fⁿ w, n ≤ 3 | PASS |
| `unfold`: Lemma 1 on actual terms; 12 pairs (actual, meta) with one normal form, j ≤ 3 | PASS |
| `words`: the tree of words rebuilds the NbE normal form of Fⁿ w term for term, n ≤ 4 | PASS |
| `reach`: n ≤ 7 by default, n ≤ 8 also run. Every reachable word has the invariants, its children equal the closed forms, and the measure falls on every edge. No cycle. A: 46,272 words at n = 8, 309,048 edges; B: 115,294 words, 470,365 edges | PASS |
| `closure`: the invariants are closed under the children, and the closed forms and the measure hold, on all words with the invariants and levels ≤ 3 (default) or ≤ 4. At levels ≤ 4 that is 112,923 words for A and 56,461 for B | PASS |
| `sizes`: exact sizes for n ≤ 7, the table of the Result | done |
| `controls`: NbE stops at its budget on Ω and gives Fⁿ w = w for λx.x | PASS |
| `controls`: four mutated word processes, each caught by n = 5 (a cycle, over 5,000 words, or J2) | PASS |
| `scripts/check.py` | infrastructure PASS, gate PASS; research experiments and formal NOT_RUN |
| `git diff --check` | PASS |
| `scripts/reproduce.py` from a clean checkout | see the issue thread |

The script only checks finitely many words. For all n, the proof rests on Lemmas 3–5 by hand. The `closure` check covers every case of Lemma 4 that can occur with levels at most 4. On the same words it compares the closed forms of §4 with the unwinding of §2.

**Failed and repaired attempts.**
- **Simple types.** I tried simple types of the meta-terms, with free occurrences renamed apart. B types at levels 0–3 and fails the occurs check at levels 4–6; A types at levels 0–1 and fails at 2–4. With z bound, B types through level 2 and A not at level 1. System F types B through level 3 and not at level 4. So no typing argument covers every n here.
- **Orders on words.** Letter-count measures and a path order with precedence E_k > V_k > E_(k−1) > … pass n = 2 and fail at n = 3, on the edge E₁V₂ → E₁E₀V₁V₂. Splitting words at E₀ and comparing the multisets of segments by that path order passes n = 3 and fails on 1 of 2,464 edges at n = 4, E₂V₃ → E₂E₁V₂V₃. The reading from the variable end works. It came from the observation that every child keeps an end part of its parent.
- **Direct normalisation.** NbE normalises F⁴ w, in 689,202 evaluation steps for A and 21,132 for B. It stops at a budget of 2·10⁹ steps, after 378 s, on F⁵ w for B. The tree later gave that normal form's size, about 2.3·10¹⁶ nodes.
- **Controls.** The first controls ran to n = 4, and the mutation "K keeps its argument" passed every check: a K inside a word first appears at n = 5. The controls now run to n = 5, where this mutation gives over 5,000 words; the true tree has 192.
- **Closed form (a).** The first draft gave only (a1). When U_b is followed by K, the argument of E_k also passes the K and the next letter, which is (a2). The comparison of closed forms with the unwinding covers both.

## 6. Limits

- Not reviewed. The case analyses of Lemma 4 are the part most in need of a reader. The script checks them on every word with levels at most 4, which is evidence, not a proof for all levels.
- Lemma O uses the counting step of [audit §2](../reviews/operator-audit.md#2-which-arguments-can-be-applied) and the alternative of [C014](../research/claims/C014.md).
- The method needs the unfolding of §1. Operators whose iterates do not unfold into finitely many letters per level are not covered.

## 7. Implications and next question

- #166 is answered differently than it asked. The closed-operand question stays open, and the settlement does not need it.
- The 33 of #163: all settled, none reviewed.
- Size 13: [census-13 §5](census-13.md#5-implications-and-next-question) said that a normal operator with a finite count above one has size at least 14 if the 124 have one or infinitely many classes. Each of the 124 now has a route. If the routes survive review, every closed β-normal operator through size 13 has one or infinitely many fixed classes.
- **Dependents rechecked.**
  - need-of-z: dated forward notes at the Result, at §10 and after its next question.
  - census-13: forward notes at the group of 10 and at §5.
  - binding-time-witness, lines 16 and 323, still say that 2 remain open. That file was outside this claim.
  - STATE.md and the registry were outside this claim and are unchanged.

**Next question:** can a script derive the letters of §1 from an operator and check the measure and invariants of §3–§4 for it? Then the census of size 14 could settle nested calls such as x (x z) without a hand proof.

*(19 December 2026: [word-processes](word-processes.md), #167, answers this in part. A script derives the letters and rules for every operator in which x occurs only in nested calls, and for A and B it finds those of §1–§2. Conditions on the rules give Lemma 3 at every level. When no kind repeats along a word, closure at one level bound gives closure at every level. Through size 14 that gives a second route, by Lemma O, to 524 operators that already had one. In A and B the kinds repeat, so Lemma 4 is still the only argument for all levels. Not reviewed.)*

## Commands

```sh
python3 -B experiments/small-census/nbe.py
python3 -B experiments/small-census/nbe.py --only reach,closure --reach 8 --closure 4
python3 -B experiments/small-census/nbe.py --only sizes --sizes 7
```

- The first runs every check with the defaults, prints 19 lines PASS and `19 of 19 checks PASS`, in about 10 s. Most of that time is the controls.
- The second runs the larger bounds of §5 in about 76 s. Most of that time is the closure of A at levels ≤ 4.
