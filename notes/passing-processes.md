# Passing word processes

20 December 2026 · [Issue #177](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/177#issuecomment-7892172192) · base 8edc3a7 · [script](../experiments/small-census/wordchains.py)

**Status: not reviewed.** Q001 stays open. Lemma C, Lemma R, Lemma W, Lemma L′ and Theorem W″ are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167). They build on Lemma L and Theorem W′ of [repeated-kinds](repeated-kinds.md) (#173). None of them is reviewed. The script imports `wordlevels.py`, and through it `wordproc.py`, unchanged. Through size 14 nothing new is settled, since [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator.

## Result

[repeated-kinds §4](repeated-kinds.md#4-the-286-operators) leaves 70 *passing* processes through size 14, A and B among them. In each, a rule puts letters in front of an argument, so the context check of Lemma L refuses it. #177 asks for an argument for every level for them. This note gives one for 18 of the 70.

- **Heads that move: 14 closed at every level (§4).** In 14 of the 70 every head moves into an argument. The first letter other than K then takes fresh arguments, and nothing after it is read. So a word that it builds on an argument is a fixed word. Lemma L′ adds a check of these words to the context check. All 14 pass with the signs of their level steps, so by Theorem W″ Fⁿ w has a normal form for every n. None of them has NEED, and this note says nothing about their classes.
- **Chains: A, B and two others closed at every level (§1–§3).** In 24 of the 70 the heads are X and every letter takes one argument. Lemma C lists the children of a word for such processes. Each child is one of three things: the rest after a stop; a word built on the rest, as in Lemma L; or a *chain*. A chain is the words that consecutive letters build on their arguments, each in front of the next, ending on a word built on the rest or on nothing. Each such word may have a single letter, one level below its maker. Then the chain reads like the run of letters that built it, read backwards and one level lower. Lemma R says what such a run asks of the reading before it. The *chain check* follows each chain along its parent, with bounds that stay finite.
  - Four processes of the corpus have such rules: A, B, λx y z.y (λu.y) (λu.x (x z)) and λx y z.y (λu v.y) (x (x z)). All four pass with exact level steps. So by Theorem W″, Fⁿ w has a normal form for every n.
  - All four have NEED, so by Lemma O they have infinitely many closed fixed classes.
  - For A and B this is a mechanical route that does not use Lemma 4 of #166. It answers the next question of [repeated-kinds §8](repeated-kinds.md#8-implications-and-next-question) for them.
- **Refused: 52 (§5).**
  - 41 have a level step 0. *(20 December 2026: [weighted-letters](weighted-letters.md) closes all 41 at every level by a weight on the letters, Theorem P. 22 of them have NEED. 11 of the 70 remain: the 7 and the 4 below.)*
  - 7 have heads X, one argument per letter and argument words of K only. Their chains are runs of K. For 4 of them the runs of K grow with n. *(20 December 2026: all 7 meet case (ii) of Theorem M in [letter-multisets](letter-multisets.md), which closes them at every level by an order on letters.)*
  - 4 have a letter that takes two arguments. Two of these are among the four of #171 that [word-processes §4](word-processes.md#4-corpus) names. *(20 December 2026: the other 2 meet case (ii) of Theorem M. The 2 of #171, λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)), remain, and neither has NEED ([letter-multisets §4](letter-multisets.md#4-the-last-two)).)* *(20 December 2026, #178: [word-families](word-families.md) closes both at every level.)*

The check is sound and finite. It fails or refuses a process whenever it cannot certify a step, and every bound it keeps errs on the safe side. Against brute force on 347,701 chains of the four processes, it agrees. With exact bounds, the walk along each chain gives the verdict of the child itself. With the bounds of the check, it never passes a child that fails (§6).

## 1. Lemma C: the children when every letter takes one argument

Take a process whose heads are all X, and in which every letter, K included, takes one argument. In a word W, write the letters other than K, from the left, as c_1, …, c_m.

- Let c_i have kind κ_i and level k_i, and let n_i K's follow it.
- Let its rule push t_i words τ_(i,0), …, τ_(i,t_i−1).
- Let s be the first i with k_i = 0, a stop, or m + 1 if there is none.

**Few K's.** Assume n_i < t_i for every i ≤ m: after a kind that pushes t words, fewer than t K's follow it. The check asks this of every pair and of every run of K before the end, in the invariants I.

**The words ω.** For i < s and r < t_i, let ω(i, r) be the letters of τ_(i,r) at the levels k_i plus their steps, followed by:

- the rest Y_i = W[after c_i], if τ_(i,r) is built on the rest;
- ω(i − 1, n_(i−1)), if τ_(i,r) is built on its argument and i > 1;
- nothing, if τ_(i,r) is built on its argument and i = 1.

For 1 ≤ i < s let O_i be the words ω(i, r) for n_i < r < t_i, followed by O_(i−1), and let O_0 be empty.

**Lemma C.** The children of W are, in order:

- if s ≤ m: Y_s, then ω(s − 1, n_(s−1)) if s > 1, then O_(s−1);
- if s = m + 1 and m ≥ 1: ω(m, n_m), then O_m;
- if m = 0: none.

*Proof.* `Process.children` reads W from the left with a stack of words. Every K before c_1 finds the stack empty, takes a fresh empty word and drops it.

By induction on i < s, the stack after c_i and its n_i K's is ω(i, n_i), …, ω(i, t_i − 1), O_(i−1).

- *i = 1.* c_1 takes a fresh empty word and pushes ω(1, 0), …, ω(1, t_1 − 1). Its n_1 K's take the first n_1 of them, and since n_1 < t_1, nothing else.
- *i + 1 < s.* c_(i+1) takes the front word ω(i, n_i) as its argument. That is what ω(i + 1, r) is built on when τ_(i+1,r) is built on the argument. It pushes ω(i + 1, 0), …, ω(i + 1, t_(i+1) − 1) in front of O_i. Then its K's take the first n_(i+1).

A stop c_s returns Y_s followed by the stack. The end of the word returns the stack. ∎

So each child other than Y_s is some ω(i, r). If τ_(i,r) is built on the rest, ω(i, r) = P Y_i for a rule word P, a child of Lemma L. Otherwise, unfolding,

  ω(i, r) = L_r(c_i) L(c_(i−1)) ⋯ L(c_(b+1)) B,

where:

- L(c_j) is the letters of τ_(j,n_j), built on the argument;
- the base B is P Y_b when τ_(b,n_b) = P is built on the rest, or empty when b = 0.

This is a *chain* with front c_i. Lemma L drops some words, and here it drops exactly the words that are not children:

- the first n_i words, which K's take;
- ω(i, n_i), which c_(i+1) takes when it is not a stop, and which lives on only inside the chains of c_(i+1).

## 2. Lemma R: what a run asks

From here on, the words built on an argument have the form K^a x K^b, with one letter x at step −1. Write x_j for the letter of L(c_j), at level k_j − 1. Read from the variable end, a chain C with base P Y_b gives:

1. the reading of W from its end up to c_(b+1);
2. the letters of P, from the right;
3. x_(b+1), x_(b+2), …, x_e: the levels k_(b+1) − 1, …, k_e − 1.

Part 3 is the run c_(b+1) … c_e of W, one level lower. The reading of W meets that run in the order c_e, …, c_(b+1), so part 3 reads it the other way. With an empty base, the reading of C is part 3 alone.

The reading of a word, as in [repeated-kinds §2](repeated-kinds.md#2-local-processes-and-lemma-l), has a direction and a last peak p:

- A step up keeps p.
- A step down is a turn when it follows a step up, or when it is the first step. It needs the current level to lie below p, and then makes that level the last peak.
- A step down after a step down keeps p.
- At the end, the reading is complete when its last step went down, or when the last level lies below p.

**Lemma R.** Let v_0, …, v_L be levels with no two neighbours equal. Define Λ↑(i) and Λ↓(i), each an integer or ∞, by Λ↑(L) = Λ↓(L) = v_L + 1. For i < L, with δ = v_(i+1) − v_i:

- if δ > 0: Λ↑(i) = Λ↓(i) = Λ↑(i + 1);
- if δ < 0: Λ↑(i) = v_i + 1 when v_i ≥ Λ↓(i + 1), and ∞ otherwise; Λ↓(i) = max(Λ↓(i + 1), v_i + 1).

Take a reading that enters v_i with last peak p, going up or as its first level. It reads v_i, …, v_L without failing and ends complete if and only if p ≥ Λ↑(i). Take one that enters going down, with p > v_i. It does so if and only if p ≥ Λ↓(i).

*Proof.* By induction from i = L. At v_L, a reading that entered going down is complete, and then p > v_L. One that entered otherwise is complete when p > v_L. For i < L:

- A step up keeps p and enters v_(i+1) going up.
- A step down from a reading that entered v_i going down keeps p, and enters v_(i+1) going down.
- A step down from one that entered going up, or first, turns at v_i. It needs p > v_i, then enters v_(i+1) going down, with last peak v_i. ∎

## 3. The chain check

Let the process have:

- heads X and one argument per letter;
- few K's;
- words built on an argument of the form K^a x K^b, with x at step −1.

Let I have exact level steps, no step 0 and decreasing peaks.

**The walk.** For a chain with front c_e, let v be its part 3, so that v_i = k_(b+1+i) − 1. The step δ from v_i to v_(i+1) is k_(j+1) − k_j, for j = b + 1 + i. That is minus the step of the reading of W from c_(j+1) to c_j. So Λ↑ and Λ↓ of Lemma R can be computed from c_e back towards c_(b+1), in the order in which W is read, together with the state of the reading of W at each letter. Λ at c_e is k_e, which does not depend on where the chain will end.

The walk starts at the context of c_e of Lemma L, once for each word that c_e builds on an argument and does not drop. It steps to each letter that I allows before the current one.

**The bounds.** The levels are unbounded, so the walk keeps relative bounds and lower bounds:

- the gap g of W, its last peak P_W less the current level k_j. It is exact up to a cap G; above G the walk keeps only "at least G";
- each Λ, through two upper bounds, Λ ≤ k_j + λ and Λ ≤ P_W + y, either of which may be absent;
- a lower bound on k_j, for the lowest levels of the letters it checks. It starts at the level of the context of c_e, and moves by the step: k_j = k_(j+1) − δ. It is cut at A, where every lowest level holds.

How the bounds move:

- *W climbs.* Along a run that climbs in W, part 3 falls, and Λ↑ is the current level: λ = 0 at each letter.
- *W falls.* Along a run that falls in W, part 3 climbs, and Λ stays fixed while P_W does too, so y stays fixed.
- *W turns.* A turn of W makes the current letter the last peak, and y then becomes λ.

Each update keeps both numbers upper bounds. A lower bound on g can turn λ into a bound on y, never the other way. A test that the bounds cannot decide fails. Bounds beyond ±(G + 4) are dropped or raised, which only asks more. So there are finitely many states, and the walk ends.

**The base.** At c_b the walk knows the state of W at c_(b+1). The reading of the chain reaches the last letter of P from c_(b+1), as W reaches c_b, in the same direction and with the same last peak. This is step 2 of Lemma L, and I excludes the step 0 that would break it. The check then reads the other letters of P and the step into x_(b+1). It certifies each turn against the last peak, and tests p ≥ Λ↑ or p ≥ Λ↓ at x_(b+1). With an empty base, the reading of C starts at x_1 with no peak, and the test is Λ↑ < ∞.

**The other conditions** are those of Lemma L, at every junction of C:

- the pairs and runs of K between x_(j+1) and x_j, between x_(b+1) and the first letter of P or c_(b+1), inside P, and between P and c_(b+1);
- the first letter x_e, with the K's before it;
- the last letter x_1, with the K's after it, when the base is empty;
- the lowest levels, at the lower bound of each maker.

*Order:* every letter of a chain lies below its maker.

- With an empty base, the top level of C is below that of W.
- Otherwise, C and W agree from the end up to c_(b+1), and the last letter of P meets c_b, as in step 5 of Lemma L.

**Lemma W.** If the chain check passes, every chain of every word of I has I and lies below its parent.

*Proof.* Let C be a chain of W ∈ I with front c_e. Its first step is listed with a context of Lemma L that W has (Lemma L, step 4). By induction along c_e, …, c_(b+1), the walk reaches a state with these properties:

- its kind, letter and K's are those of c_j;
- its direction is that of W;
- its gap bounds that of W from below, and its level bound bounds k_j from below;
- its λ and y bound Λ↑(i) and Λ↓(i) of the run of C from above. Each update is Lemma R on upper bounds, and a step that W cannot take, a rise to its last peak or a step 0, is not listed.

At c_(b+1) the walk lists the base of C, or the empty base when c_(b+1) is the first letter of W. Every condition that the check tests there holds on C. By Lemma R, the last peak at x_(b+1) meets Λ, so the reading of C has decreasing peaks and ends complete. ∎

## 4. Lemma L′: heads that move

When every head moves into an argument, `Process.children` reads only up to the first letter c_1 other than K:

- the K's before it take fresh words;
- c_1 takes fresh words as its arguments, and its head is one of them.

So the children of W are Y_1 if c_1 is a stop. Otherwise they are the words that the rule of c_1 builds: P Y_1 for a word P built on the rest, and, for a word built on an argument, its letters Q on an empty word.

**Lemma L′.** Let a passing process have heads that all move, steps 0 and −1, and an order of its kinds, and let I be as in Lemma L. Suppose that:

- the context check of Lemma L passes; and
- for every kind κ that can come first, every k from max(1, the lowest level of κ) to A, and every word Q that the rule of κ_k builds on an argument, Q has I and no letter of Q lies at level k or above.

Then every child of every word of I has I and lies below its parent.

*Proof.* The words P Y_1 and Y_1 are covered by Lemma L, whose contexts for moving heads are those of the first letter. The conditions of I on Q, other than the lowest levels, do not depend on k. The lowest levels hold at every k ≥ A once they hold at A. Q has its top level below k, and W has c_1 at level k, so Q lies below W. ∎

In all 14 processes of the corpus with moving heads, the words built on an argument are runs of K.

## 5. Theorem W″ and the 70

**Theorem W″.** Let F derive a passing process with:

- heads all X or all moving;
- rules with steps 0 and −1 only;
- an order of its kinds.

Let its invariants, read off the words reached for n ≤ R, pass the check of `wordchains.py`: Lemma L′ when the heads move, or the conditions of Lemma C and the chain check when they are X. Then Fⁿ w has a normal form for every n. If NEED also holds, F has infinitely many closed fixed classes.

*Proof.* As Theorem W′ of [repeated-kinds §3](repeated-kinds.md#3-theorem-w), with Lemma L′ in place of Lemma L when the heads move. When the heads are X, Lemma C, Lemma L and Lemma W take its place. Lemma C lists every child:

- the rest after a stop, and the words built on the rest, are covered by Lemma L, whose drops are exact here;
- the chains are covered by Lemma W. ∎

| The 70 passing processes | With NEED | Without | Exact steps | Signs of the steps |
| --- | ---: | ---: | --- | --- |
| Heads move (Lemma L′) | 0 | 14 | FAIL: a level step grows | PASS, 74 steps |
| Heads X, one argument per letter, argument words of one letter (chains) | 4 | 0 | PASS, 294 to 1,064 steps | refused: the chains need exact steps |
| Heads X, one argument per letter, argument words of K only | 6 | 1 | refused | refused |
| Heads X, a letter with two arguments | 2 | 2 | refused | refused |
| A level step 0 | 22 | 19 | refused | refused |

*(20 December 2026: the 41 with a level step 0 meet Theorem P of [weighted-letters](weighted-letters.md), 29 by its case (a) and 12 by its case (b). So Fⁿ w has a normal form for every n, and by Lemma O the 22 with NEED have infinitely many closed fixed classes. Theorem P needs no invariants.)*

- **Reads.** The invariants read off n ≤ 5 and off n ≤ 6 give the same verdicts.
- **Failures.** The exact steps of the 14 with moving heads fail at a pair whose step grows with n, as in [repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds).
- **Agreement with #173.** Each of the 18 that pass closes at levels ≤ 4 in [repeated-kinds §4](repeated-kinds.md#4-the-286-operators), in the mode in which it passes, and every word reached for n ≤ 7 has its invariants in that mode. No process passes in a mode in which #173 found a failure.

**The 24 with heads X and one argument per letter:**

- 13 have a level step 0.
- 4 have chains of one letter per argument word, and pass.
- 7 have argument words of K only. In these, a chain is a run of K's in front of its base, as long as the K's that its run of letters built. The chain check does not follow runs of K.
  - For 4 of the 7 the runs of K grow with n, and a word reached for n ≤ 7 lacks the invariants in both modes. One of the 4 is λx y z.y (x (x (λu.y))) (λu.z), one of the four of #171 ([repeated-kinds §1](repeated-kinds.md#1-closure-at-larger-bounds)).
  - The other 3 close with the signs of their steps at levels ≤ 5, and every word reached for n ≤ 7 has their invariants.

**The 4 with two arguments** also close at levels ≤ 5 in some mode, and every word reached for n ≤ 7 has their invariants. They include λx y z u.y y (x (x (λv.z))) and λx y z u.y (λv.y) (x (x z)), two of the four of #171. With two arguments a letter takes words from two places on the stack, and Lemma C does not hold. These 7 are the nearest candidates for an extension.

## 6. Validation

| Check | Result | Time |
| --- | --- | --- |
| `python3 -B experiments/small-census/wordchains.py`, from a clean clone of 7aebb0a | PASS: 4 of 4 checks | 236 s |
| `python3 scripts/reproduce.py --output DIR` at 7aebb0a, which runs `scripts/check.py` and `scripts/experiments.py` in a clean clone | PASS: gate PASS, infrastructure PASS, research experiments E001–E004 PASS, formal NOT RUN | 116 s |
| `wordproc.py` and `wordlevels.py`, unchanged, default runs | PASS: 14 of 14 and 6 of 6 checks | 14 s and 41 s |
| `git diff --check` before each commit | PASS | – |
| `--from` on the output of the run over the 286 of #173, read off n ≤ 5 and off n ≤ 6 | 70 rows: the table of §5, the same verdicts at both reads. Exact steps: PASS 4, FAIL 14, refused 52. Signs: PASS 14, refused 56 | 1 s and 3 s |
| The same 70 against the bounded and deep checks of #173 | No PASS where #173 has a FAIL in the same mode. Each PASS closes at levels ≤ 4 there, and every word reached for n ≤ 7 has its invariants | – |
| Brute force with a script that is not committed: invariants read off n ≤ 6; every word with them at levels ≤ 4 (≤ 5 for λx y z.y (λu v.y) (x (x z))), and every word reached for n ≤ 7 | 285,068 chains, all with the invariants and below their parents. Lemma C holds on every word. The walks agree with every child | 84 s |

The claim planned the exact check at levels ≤ 5. With exact steps, A, B and λx y z.y (λu.y) (λu.x (x z)) reach the cap of 500,000 words at level 5 ([repeated-kinds §4](repeated-kinds.md#4-the-286-operators)), so it runs at levels ≤ 4. The brute force that is not committed reaches level 5 for λx y z.y (λu v.y) (x (x z)).

The four checks of the default run:

- **lemma-c.** Take every word with the invariants at levels ≤ 4, and every word reached for n ≤ 7. For the four chain processes, their children are those of Lemma C, in order: 103,830, 67,596, 108,791 and 1,308 words. For the 14 whose heads move, they are those of Lemma L′: 3,420 words.
- **exact.** At every chain child of those words at levels ≤ 4, with the invariants read off n ≤ 6, n ≤ 4 and n ≤ 3: 347,701 chains, of which 15,114 fail, all with invariants read off n ≤ 4 or n ≤ 3.
  - The walk along the chain with exact levels and gaps, and no bounds, passes exactly when the child has the invariants and lies below its parent.
  - With the bounds of the check, the walk passes none of the 15,114.
  - When the check passes, every state of the walk is one that it reaches.
- **chains.**
  - The four pass with exact steps: 1,064, 822, 1,045 and 294 steps, on 217, 201, 216 and 56 states of the walk.
  - The 7 with argument words of K only are refused.
  - Mutations of A and B change one step of a rule word, add or drop a K, or give an argument word the letter of another kind. Of these, 45 fail the closure at levels ≤ 3 under the invariants of the original, and the check fails all 45. The 2 that pass the check close at levels ≤ 4, and every word that they reach for n ≤ 7 has the invariants. The check fails or refuses none of those that do not fail the closure at levels ≤ 3.
  - On every chain of the mutations at levels ≤ 3, the walks agree with the child.
- **moves.**
  - The 14 with moving heads pass with the signs of the steps, with 74 steps each.
  - Mutations of their rules: 406 fail the closure at levels ≤ 4, and the check fails all 406. All 32 that pass it close at levels ≤ 5, and every word that they reach for n ≤ 7 has the invariants. The check fails or refuses none of those that do not fail the closure at levels ≤ 4. 14 mutations have no order of their kinds.

## 7. Failed and repaired attempts

- **The pairs before the reading of W.** The first version of the walk tested the pairs at a step before it read that step in W. So it failed on steps that no word of I takes. It now reads the step in W first and skips those.
- **A replay with helpers that were never written.** The first draft of the brute force called helpers that did not exist, and never ran. It was rewritten to replay each chain through the states and steps of the check itself, and to test that the check reaches each state.
- **The lowest level of a maker.** The first full run of the default checks failed the check `chains`. In a mutation of B, the rule of Gk builds Gk at step −1 on its argument. On it, the walk failed 130 chains whose children have the invariants. It tested the letter of each word built on an argument at the lowest level of its maker's kind, which can lie below the maker's level. The walk now carries a lower bound on the level of the current letter (§3).
  - The failure was on the safe side: the walk failed children that pass, never the reverse.
  - After the repair the walks agree with every chain child.
  - The four processes pass with 217, 201, 216 and 56 states, instead of 185, 178, 186 and 38. The run over the 70 gives the same verdicts as before.
- **Not tried.** The chain check with the signs of the steps. Lemma R needs the levels of the run, and the signs lose them. The four chain processes keep exact steps, so it was not needed.

## 8. Limits

- Not reviewed. The lemmas rest on the word processes of #167 and on Lemma U, which are checked against NbE only for small n, and on Lemma L of #173.
- The chain check needs exact level steps. The 4 chain processes keep theirs. A process whose steps grow needs their signs, and the walk would then lose Lemma R.
- The check is sound, not complete. Its caps, and its bounds on Λ, may refuse or fail a process whose invariants are closed. The brute force of §6 finds no chain that the bounds fail wrongly, but it covers levels ≤ 4 only, and mutations of A and B at levels ≤ 3.
- The run over the 70 reads the output of `wordlevels.py --from`, which is not committed. The commands of [repeated-kinds](repeated-kinds.md#commands) and [word-processes](word-processes.md#commands) produce it.
- NEED comes from `need.py`, which is not reviewed.
- 52 of the 70 remain without an argument for every level. *(20 December 2026: 11, since [weighted-letters](weighted-letters.md) closes the 41 with a level step 0. Later that day: 2, since [letter-multisets](letter-multisets.md) closes 9 of the 11.)* *(20 December 2026, #178: none, since [word-families](word-families.md) closes the last 2.)*

## 9. Implications and next question

- **What #177 asked.** For passing processes, the words on the stack do have a finite description when every letter takes one argument. They are chains of words built on arguments, whose reading is a run of the parent read backwards (Lemma C). When each such word has one letter, a finite walk replaces the closure at a bound. When the heads move, the question disappears, since only the first letter is read.
- **What it settles.** Nothing new: #171 settles every operator through size 14. Four operators get a second route to infinitely many classes, through NEED and Lemma O, without Lemma 4 of #166: A, B, λx y z.y (λu.y) (λu.x (x z)) and λx y z.y (λu v.y) (x (x z)). The 14 with moving heads get normal forms at every n.
- **What it leaves.**
  - 41 processes with a level step 0, which need a bound on the length of a word at a fixed level. *(20 December 2026: they need none. [weighted-letters](weighted-letters.md) ends their trees by a weight on the letters, Theorem P.)*
  - 7 whose argument words are runs of K. A chain is then a run of K as long as the run of letters that built it.
  - 4 with two arguments per letter, where a letter takes words from two places.

  *(20 December 2026: [letter-multisets](letter-multisets.md) closes the 7 and 2 of the 4 by Theorem M, an order on letters that needs no invariants.)*

*(20 December 2026: [weighted-letters §7](weighted-letters.md#7-implications-and-next-question) asks instead whether a weight per kind closes the 11 left. In an exploration it makes every edge fall in 9 of them. [letter-multisets](letter-multisets.md) then closes the same 9 by an order on letters, with no walk. Of the 7 candidates below, 5 are among them. The other 2 are the two processes of #171 with two arguments.)*

**Next question:** take the 7 candidates of §5: the 3 with argument words of K only that close with the signs of their steps, and the 4 with two arguments. Does a walk like the chain check pass them? It would follow a run of K whose length is bounded by the invariants, or the two places from which a letter takes its arguments.

## Commands

```sh
python3 -B experiments/small-census/wordchains.py
python3 -B experiments/small-census/wordchains.py --operator 'λx y z.y (λu.y) (x (x z))'
python3 -B experiments/small-census/wordchains.py --from LEVELS-0.tsv … LEVELS-7.tsv --reach 5
```

- The first runs the four checks and prints `4 of 4 checks PASS`.
- The second prints the class and the check in both modes for one operator.
- The third reads the lines that the run over files of [repeated-kinds](repeated-kinds.md#commands) writes, and writes one line for each of the 70 passing processes.
