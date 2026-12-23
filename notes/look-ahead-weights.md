# Look-ahead weights

22 December 2026 · [Issue #182](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/182) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/182#issuecomment-7958685215) · base e882f14 · [script](../experiments/small-census/lookahead.py)

**Status: not reviewed.** Q001 stays open. The lemmas are ordinary proofs about the word processes of [word-processes](word-processes.md) (#167), which are not reviewed either. Lemma Z rests on the size-change principle of Lee, Jones and Ben-Amram (POPL 2001), which this note cites and does not reprove. The script imports `wordcorpus.py`, and through it `wordmultisets.py` and the scripts that it loads, all unchanged. Nothing new is settled. Every process that the check accepts was already closed at every level, and [#171](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/171) settles every operator through size 14.

## Result

[last-process §9](last-process.md#9-implications-and-next-question) (#179) asks whether a weight that looks ahead can be read off the rules of any derived process in which every letter takes one word and every head is X, with a check from the rules alone that its recursion ends. The answer here is a partial yes. Fold the K's after each letter into it. The weight and the check then cover the processes whose folded letters are finitely many and all push a word. Those are 83 of the 169 such processes in the corpus, and the check accepts 74 of them.

- **Lemma P (§2).** Fold each run of K's into the letter before it. A K at the start of a pushed word stays *pending* in front of the word, and joins the last letter of any rule word that is later built on it. The fold sends the children of a word, in order, to the children of its fold, as long as no folded letter pushes nothing. On the process of last-process, the fold followed by writing g for both Dk/1 and Gk is the map φ of [Lemma K](last-process.md#2-lemma-k) there.
- **Lemma E (§3).** When every folded letter pushes a word, only the front word of the stack is ever taken. Then each child of a word falls into one of three kinds:
  - the rest after its first stop;
  - a word built on the empty word, with a lower top level;
  - a *prefix* followed by the rest after one letter y.

  The prefixes charged to y depend only on y and on the front of its rest.
- **Theorem L (§4).** Let a letter weigh 1 more than the largest weight of a prefix charged to it, with each letter of the prefix weighed in its place. If the recursion that this defines ends, the rank (top level, Φ) falls along every edge, where Φ is the sum of the weights of the letters of a word. So every tree is finite.
- **Lemma Z (§5).** The recursion ends when three conditions on the rules hold:
  - (S): steps never rise, and they fall in rule words built on the word that a letter takes;
  - (NT): no letter sees through a block without a restart;
  - (SC): the calls that can keep the top level pass the size-change test, on the levels of a letter and of the letter after it.
- **The count (§6).** Of the 169 one-word head-X processes, the fold leaves 83 whose folded letters close and all push a word.
  - Lemma Z accepts 74 of them: the 68 that Theorem M accepts, and 6 of the 7 that four earlier notes close by separate arguments.
  - It refuses the 8 unbounded processes in scope, and one closed process, λx y z.y (λu v.y) (x (x z)).
  - The other 86 are out of scope: in 79 a folded letter pushes nothing, and in 7 the folded letters do not close.

So one check that reads only the rules covers six processes that four earlier notes close by separate arguments. It does not reach the 79 processes in which a folded letter pushes nothing.

## 1. The processes

The reading is that of [word-families §1](word-families.md#1-the-reading), as `wordproc.py` implements it. In a *one-word head-X process*, every letter takes one word: the front word of the stack, or the empty word ε when the stack is empty. Its head is X, so it then pushes its rule words in front of the stack, in order. A rule word is a run of letters with steps, built either on the rest R of the word after the letter, or on the word a that the letter took. The letter K takes a word and pushes nothing. Any other letter at level 0 is a *stop*: the children are the rest after it, then the stack. A word without a stop has the stack at its end as its children.

Of the 1,034 derived processes of [derived-corpus](derived-corpus.md), 169 are one-word head-X processes. Theorem M of [letter-multisets](letter-multisets.md) accepts 152 of them: 81 in case (i), 63 in case (ii) and 8 in case (iii). Of the other 17:

- 10 are unbounded, with a word that reaches itself or grows past 1,000 letters for some n ≤ 5;
- 7 are closed by separate arguments.

| Operator | Closed by |
| --- | --- |
| A = λx y z.y (λu.y) (x (x z)), B = λx y z.y y (x (x (λu.z))), λx y z.y (λu.y) (λu.x (x z)) and λx y z.y (λu v.y) (x (x z)) | Theorem W″ of [passing-processes §5](passing-processes.md#5-theorem-w-and-the-70) |
| λx y z.y y (x (x (λu v.z))) | the chain of [derived-corpus §4](derived-corpus.md#4-the-chain) |
| λx y z.y y (λu.x (x (λv.z))) | families of words, [word-families](word-families.md) |
| λx y z.y (λu.y) (x (x (λu.z))) | the weight of [last-process](last-process.md) |

All seven have NEED.

The *step condition* (S) is used throughout:

- every letter of a rule word has step ≤ 0;
- in a rule word built on the taken word, every letter has step ≤ −1.

## 2. Lemma P

**Folding.** For a letter x at level k ≥ 1, the *folded letter* x/m at level k stands for x followed by m K's, and x/0 is written x. The fold of a word W is written fold(W):

- the K's at the start of W are dropped;
- each letter x at level k ≥ 1 and the run of m K's after it become x/m at level k;
- a stop stays a stop, and the K's after it are dropped.

The K's at the start of a word do nothing. Each takes ε, since the stack is empty, and pushes nothing.

A rule word of x has the form K^l x₁ K^m₁ … x_r K^m_r: l K's, then r letters, each with the run of K's after it. The m K's after x take the first m words that x pushes, so x/m keeps the rule words of x after the first m. If x has m rule words or fewer, the K's take all that x pushes and more, and x/m *pushes nothing*.

**The folded reading.** The stack holds *entries* (p, U): a folded word U with p pending K's in front of it. A folded letter x/m at level k ≥ 1, with folded rest R, does two things:

- it takes the front entry, or (0, ε) if the stack is empty;
- it pushes, in order, one entry for each rule word left to x/m.

The rule word K^l x₁ K^m₁ … x_r K^m_r is built on the entry (p, U). That entry is (m, R) for a rule word built on the rest, and the taken entry for one built on the taken word. Its entry is:

- (l, x₁/m₁ … x_r/(m_r + p) U) if r ≥ 1, each x_i at level k plus its step. A letter that lands at level 0 is a stop, and its K's are dropped.
- (l + p, U) if r = 0.

A stop gives the children R, then the words U of the entries. At the end of the word, the children are the words of the entries.

**Lemma P.** If no folded letter of fold(W) pushes nothing, then the children of fold(W) in the folded reading are the folds of the children of W, in order.

*Proof.* Read W and fold(W) side by side, one letter of fold(W) at a time, that is, one letter of W with the K's after it. The claim is that after each step, the i-th word of the stack of W is K^p W′ with fold(K^p W′) = U, where (p, U) is the i-th entry. It holds at the start, when both stacks are empty.

- **A letter x at level k ≥ 1, followed by m K's.** x takes the front word K^p a′ of the stack, or ε. It then pushes its rule words, each built on the rest K^m R′ or on the taken word, and the m K's take the first m of them. The rest stay, since x/m does not push nothing.
  - **Fold of a pushed word.** A rule word K^l x₁ K^m₁ … x_r K^m_r built on K^p W′ starts with l K's. Its fold is x₁/m₁ … x_r/(m_r + p) fold(W′), since the p K's of the base follow x_r. Each x_i at level 0 is a stop, and fold drops the K's after it. For r = 0 the word is K^(l+p) W′. On the rest, p = m.
  - So the claim holds after the step.
- **A stop.** Its children are the rest K^m R′, whose fold is fold(R′), then the stack.
- **The end of the word.** The children are the stack.

The fold of a word K^p W′ on the stack is the word U of its entry. ∎

**The folded letters of a process.** The roots at level n differ only in their levels. So the script reads the folded letters off the root at a large level, where no letter of the root is a stop, and at every level n the root has a subset of them. From these, the letters that rule words build are added: x_i/m_i, and x_r/(m_r + p) for each count p of pending K's that the base can have. The pending counts start at 0, and grow to l, or to l + p for a rule word with no letters. If this closure is finite and no folded letter in it pushes nothing, Lemma P applies to every word of every tree. Then fold maps the tree of each root onto the folded tree of its fold, children to children in order, so the two trees are finite together.

For example, the rule word Dk_(k−1) K Gk_k R of [last-process](last-process.md#1-the-process) folds to Dk/1_(k−1) Gk_k fold(R). Dk/1 keeps only the second rule word of Dk, so Dk/1 at level j takes a and pushes Dk_(j−1) a, as Gk at level j does. Writing g for both, the factor becomes g_(k−1) g_k, which is b_k there. In λx y z.y (λu v.y) (x (x z)), Dv pushes K K R as its first word, which is the entry (2, fold(R)). A letter Dk/1 that takes it builds Dv_(k−1) on it, and the two K's then follow that Dv, which becomes Dv/2.

## 3. Lemma E

From here on, every folded letter pushes at least one word. A letter of level ≥ 1 *restarts* if its first rule word is built on the rest, and *extends* if that word is built on the taken word. The *front* of a word is its leading run of extenders, then the next letter if it restarts. A stop ends the front and is left out of it. In last-process, the g letters extend and the d letters restart.

Every letter takes only the front entry and pushes at least one, so no entry below the front is ever taken. Number the letters of V before its first stop v₁, …, v_q. The front entry after v_i is the entry f_i of its first rule word: on the rest R_i if v_i restarts, and on f_(i−1) if it extends, with f₀ = (0, ε). The entries of its other rule words stay on the stack to the end. So each child of V is one of these:

1. the rest after the first stop;
2. a word built on ε. These are the f_i, and the other rule words of v_i built on the taken word, while no letter up to v_i restarts. All their letters come from rule words built on taken words, so by (S) their top level is lower than that of V;
3. a word P R_y, built on the rest R_y after a letter y. Its *prefix* P is charged to y.

For a letter y and a front s, define own(y, s) as follows. It holds the prefixes of the rule words of y after the first that are built on the rest. If y restarts, it also holds the prefixes of a chain. Start the chain with the entry of the first rule word of y. Then go through the letters z of s in order:

- add the prefixes of the rule words of z after the first that are built on the taken word, each built on the chain;
- if z extends, build its first rule word on the chain, which becomes the new chain;
- if z restarts, stop.

If s holds no restart, the prefix of the chain is added as well.

**Lemma E.** For each letter y = v_i of V, the prefixes charged to y are exactly own(y, front(R_y)), counted with repetition.

*Proof.* The rule words of y after the first that are built on the rest give the first part. Each of them stays on the stack. If y extends, its first word is built on the taken entry, which is not R_y. If y restarts, follow the entry f_i of its first word. The letters after y take it in turn while they extend. Each one builds its first rule word on it, which becomes the new front entry, and builds its other rule words that are built on the taken word on it too. The first letter that restarts takes it and builds on it only its other rule words that are built on the taken word, so the chain ends there. A stop, or the end of the word, leaves the chain in front, and it is a child. The letters that act on the chain are therefore the letters of front(R_y). ∎

## 4. Theorem L

**The weight.** A stop weighs 1. For a letter y of level ≥ 1 and a front s,

    w(y | s) = 1 + the largest Φ(P | s) over P in own(y, s), or 0 if own(y, s) is empty.

Here Φ(P | s) is the sum of w(P_j | c_j) over the letters P_j of P. The context c_j is the front of what follows P_j in P R, for a rest R whose front is s:

- the front of P_(j+1) … if those letters hold a stop or a restart;
- P_(j+1) … s otherwise.

So c_j depends on P and s alone. The weight Φ(V) of a word is the sum, over its letters, of the weight of each letter given the front of the rest after it. The *rank* of V is (t(V), Φ(V)), compared from the first, where t(V) is the top level of V, or 0 if V is empty.

**Theorem L.** Suppose (S), and suppose that the recursion defining w(y | s) ends for every letter y and every front s. Then the rank falls along every edge of every folded tree. So for every n the tree at level n is finite, and Fⁿ w has a normal form.

*Proof.* The recursion ends, so each weight is a natural number. The weight of a letter depends only on the letters after it. Take a child C of V, as Lemma E lists it.

1. **The rest after the first stop.** Its letters weigh what they weigh in V, and V also has the stop, which weighs 1. So Φ(C) ≤ Φ(V) − 1, and t(C) ≤ t(V).
2. **A word built on ε.** Its top level is lower, by (S).
3. **A word C = P R_y with P in own(y, s), where s = front(R_y).**
   - Each letter of R_y weighs what it weighs in V.
   - Each letter P_j of P is followed in C by P_(j+1) … R_y, whose front is c_j. So Φ(C) = Φ(P | s) + Φ(R_y) ≤ w(y | s) − 1 + Φ(R_y), and that is at most Φ(V) − 1, since y and the letters of R_y are letters of V.
   - By (S), each letter of P has a level at most that of y or of a letter of s, so t(C) ≤ t(V).

So the rank falls. By Lemma P, the rank of the fold falls along every edge of the tree of words. Pairs of natural numbers compared from the first are well-founded. Lemma F of [word-families §1](word-families.md#1-the-reading) then makes each tree finite, and Lemma U of [word-processes §1](word-processes.md#1-derivation) gives the normal form. ∎

If the recursion meets a call that it is already making, the weight cannot exist. A chain of calls from w(y | s) back to itself would give w(y | s) ≥ 1 + w(y | s). The script finds such a chain in each of the 8 unbounded processes in scope (`cycles`).

On the process of last-process, this weight is the weight of [Lemma W](last-process.md#4-lemma-w) there. For a letter d_k, own(d_k, s) holds the single prefix mirror(s) b_k of Lemma C, a g letter has no prefix and weighs 0, and d0 is a stop. For instance, the letters of d3 g2 d1 d0 g1 weigh 13, 0, 2, 1 and 0 in both, and the rank is (3, 16). Both weights come from one demand: a letter that builds a word on the rest weighs 1 more than all that it puts in front of the rest.

## 5. Lemma Z

**(NT).** One of these holds:

- (a) no letter restarts;
- (b) the first rule word of every extender holds a restart, whatever the K's pending on the entry that it is built on;
- (c) no rule word built on a taken word has a letter;
- (d) the first rule word of every restart holds a restart, and every letter of it, up to and including that restart, has step ≤ −1. Its last letter counts with the K's after the restart, as in Lemma P.

**(SC).** A *state* is a pair (y, z): the folded letter of a letter, and the folded letter of the first letter of the front of its rest, or (y, –) if that front is empty. Its parameters are a, the level of y, and b, the level of z. Each call that can keep the top level gets a size-change graph, with arcs from a and b to a′ and b′, each marked ≥ or >. There are two kinds of call, and the folded letters z′ in them are only those that can weigh: they restart, or have a later rule word built on the rest.

1. **A letter z′ in a rule word of y built on the rest, at step σ.** This covers the first rule word of y if y restarts, and the later ones.
   - The arc a → a′ is > if σ < 0, and ≥ if σ = 0.
   - If the next letter of the rule word has step σ′, the call goes to (z′, that letter), with a → b′ (> if σ′ < 0). If σ′ < 0 it may also go to (z′, –), since that letter may be a stop.
   - If z′ is the last letter of the rule word, the call goes to (z′, z) with b → b′ ≥, or to (z′, –) when there is no z.
2. **y restarts, and the first letter z of s has a rule word built on the taken word, with a letter z′ and no restart after z′ in that word.** The word is built on the first rule word of y.
   - The arc b → a′ is >, by (S).
   - If z′ has a next letter in the word, that letter comes next, with b → b′ >. The call may also go to (z′, –).
   - If z′ is the last letter, the first letter of the first rule word of y comes next, at step σ′, with a → b′ (> if σ′ < 0). If σ′ < 0, the call may also go to (z′, –).
   - If that first rule word has no letter, z itself comes next, with b → b′ ≥.

Close the graphs under composition along paths of states. **(SC)** holds if every graph in the closure that goes from a state to itself, and equals its own square, has an arc a > a′ or b > b′.

**Lemma Z.** Under (S), (NT) and (SC), the recursion defining w(y | s) ends for every letter y and every front s.

*Proof.* Take a chain of calls (y₀, s₀) → (y₁, s₁) → …, and let T_i be the top level of y_i s_i.

1. **T never rises.** The letters of a prefix in own(y, s) are built by y at levels at most that of y, or by letters of s on taken words at levels below theirs, by (S). The context of a call holds letters of the prefix and of s. So T_(i+1) ≤ T_i.
2. **The calls that keep T are the two kinds of (SC).** Say the chain is infinite. From some call on, it keeps the top level, at T. Take a call w(P_j | c_j) from (y, s) in that part.
   - If P_j lies in a rule word of y built on the rest, the call is of kind 1. Its context starts with the next letter of that word, or, after the last letter, with s. This holds because the first rule word of y comes last in the prefix of a chain.
   - Otherwise P_j lies in a *block*: a rule word built on a taken word by the l-th letter of s, on the chain. Every letter of a block has level ≤ T − 1. The call can keep T only if c_j leaves the blocks.
     - If l = 1, c_j leaves the blocks only when no restart follows P_j in its block, and then the call is of kind 2.
     - If l ≥ 2, the letters l − 1, …, 1 of s extend, and c_j must first pass the block of letter l − 1, which is its first rule word built on the chain. Under (NT)(b) that block holds a restart, and c_j ends there. Under (d), c_j can reach the first rule word of y, but it ends at the first restart of that word, after letters of step −1 only. Under (a) there is no chain, and under (c) no block has letters. In every case the top level falls, so this call does not occur in that part of the chain.
3. **The levels follow the arcs.** By (S), the levels in each such call satisfy the arcs of its graph. Its target state is (the folded letter of P_j, that of the first letter of c_j).
4. **A contradiction.** The calls from that point on are an infinite path of graphs. By the size-change principle of Lee, Jones and Ben-Amram, (SC) gives the path a thread on which a parameter never rises and falls infinitely often. Levels are natural numbers, so no such path exists.

So every chain of calls is finite. Each call makes finitely many calls, so by König's lemma the recursion ends. ∎

**Corollary.** Suppose that the folded letters of a one-word head-X process close, that none of them pushes nothing, and that (S), (NT) and (SC) hold. Then for every n the tree at level n is finite, and Fⁿ w has a normal form. If F also has NEED, Lemma O of [small-census §4](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives F infinitely many closed fixed classes.

The graphs of one operator print with `--process`. In B, Dk_a takes a and pushes Dk_(a−1) Gk_a R, then Dk_(a−1) a, and Gk_b takes a and pushes Dk_(b−1) a. So own(Dk_a, Gk_b) holds the single prefix Dk_(b−1) Dk_(a−1) Gk_a. The weight w(Dk_a | Gk_b) then calls:

- w(Dk_(b−1) | Dk_(a−1)), from the state (Dk, Gk) to (Dk, Dk), with b > a′ and a > b′;
- w(Dk_(a−1) | Gk_a Gk_b), from (Dk, Gk) to itself, with a > a′ and a ≥ b′.

The order of [last-process §4](last-process.md#4-lemma-w) compares the top level, then the level of the letter plus the level of the next letter. It does not fall on the second call when a > b. For instance, w(Dk_3 | Gk_1) calls w(Dk_2 | Gk_3 Gk_1), and the order goes from (3, 4) to (3, 5). The size-change test needs no such order.

## 6. The count

| Processes | All | In scope | Accepted by Lemma Z | Refused |
| --- | ---: | ---: | ---: | ---: |
| Theorem M, case (i) | 81 | 17 | 17 | 0 |
| Theorem M, case (ii) | 63 | 45 | 45 | 0 |
| Theorem M, case (iii) | 8 | 6 | 6 | 0 |
| Closed by separate arguments | 7 | 7 | 6 | 1 |
| Unbounded | 10 | 8 | 0 | 8 |
| **Total** | **169** | **83** | **74** | **9** |

- **Accepted.** Of the 74 that Lemma Z accepts, 64 have NEED. The six accepted among the separate cases are A, B, λx y z.y (λu.y) (λu.x (x z)), λx y z.y y (x (x (λu v.z))), λx y z.y y (λu.x (x (λv.z))) and λx y z.y (λu.y) (x (x (λu.z))).
- **The unbounded ones.** The size-change test refuses 6 of the 8 unbounded processes in scope, and (NT) refuses the other 2. In each of the 8, the recursion of the weight meets a call that it is already making, so no weight of this kind exists for them.
- **The closed one refused.** (NT) refuses λx y z.y (λu v.y) (x (x z)).
  - **Why (NT) fails.** Its restarts Dv and Gv push, as their first word, K K and the rest, with no letter. The extender Dk/1 builds the extender Dv/2 on that entry.
  - **The call no graph models.** So a letter in the block of the second letter of s sees through the block of the first letter, and through the empty first word of y, into s. A graph for that call would need the level of the second letter of s, which the states do not record.
  - **The weight itself.** On the 206,101 edges between its folded words with levels ≤ 3 and length ≤ 4, the recursion still ends and the rank falls (`check`). So the weight may work there, but Lemma Z cannot show it.
- **Out of scope.** The fold leaves 86 processes out of scope.
  - **A letter that pushes nothing.** In 79, a folded letter pushes nothing: 64 of case (i), 11 of case (ii), 2 of case (iii) and 2 unbounded. In 57 of them it is a letter with no rule word at all, such as Dk in λx y z.y (λu.x (x z)), which acts like a K with a level.
  - **Letters that do not close.** In the other 7, all of case (ii), each with two letters, the counts of pending K's do not close. They pass 60, and the script stops there.

## 7. Validation

Each check reports PASS or FAIL. None is SKIPPED or NOT RUN.

| Check | Result | Time |
| --- | --- | --- |
| `lookahead.py` (default): `scope`, `fold`, `check`, `children`, `weight`, `reached`, `cycles`, `sample`, `mutants` | 9 of 9 PASS | 162 s, on a loaded machine |
| `fold`: Lemma P on every word with levels ≤ 2 and length ≤ 4 in all 169 processes | 738,108 words agree. 185,332 words whose fold has a letter that pushes nothing are left out | in the above |
| `children` and `weight`: every folded word with levels ≤ 3 and length ≤ 4 in the 74 accepted processes | 1,027,340 words. Each letter pays exactly for own(y, s), the other children are rests after stops or have a lower top level, the recursion ends, and the rank falls along all 3,603,734 edges | in the above |
| `reached`: the trees of the 74 for n ≤ 6 | 11,179 words. All 444 trees are explored whole. The fold commutes and the rank falls | in the above |
| `sample`: 3,000 random folded words with levels ≤ 12 and length ≤ 12, seed 182 | Lemma E holds and the rank falls along all 30,679 edges | in the above |
| `mutants` | 4 of 4 fail as they should, as listed below | in the above |

The mutants:

- **Pending K's.** The fold without pending K's fails Lemma P on λx y z.y (λu.x (x z)), at Dv1 Dv2.
- **The 1 of the weight.** Without it, the rank stays put on an edge of λx y z.y (x (x y)).
- **Strict arcs.** With every arc strict, the size-change test accepts the 6 unbounded processes that it refuses.
- **(S).** Take the rules in which Dv pushes Gv on the rest and Gv pushes Dv at step 0 on the taken word. Without (S), the check accepts them. But own(Dv_2, Gv_2^j) holds the prefix Dv_2^j Gv_2, so w(Dv_2 | Gv_2^j) calls w(Dv_2 | Gv_2^(j+1)) for every j ≥ 1, and the recursion does not end. (S) refuses them. The script checks these calls for j ≤ 40.

The checks fold, children and weight run over all short words, most of them never reached, so they test the lemmas themselves.

The clean-clone run is recorded in the result comment on #182. It covers this script, the defaults of `lastprocess.py`, `wordfamilies.py`, `wordcorpus.py`, `wordmultisets.py`, `wordweights.py`, `wordchains.py`, `wordproc.py` and `wordlevels.py`, and `scripts/reproduce.py`, all from a clean clone of the commit that adds this note.

## 8. Failed and inconclusive attempts

- **The first (NT).** The first version of (NT) was (b) alone. It refused 38 processes in scope, and 32 of them have no restart at all, so no chain is ever built. Adding (a), (c) and (d) leaves one refusal among the closed processes.
- **(NT) is not tested by a mutant.** Without (NT), the size-change test gives the same verdicts on the corpus, except that it also accepts λx y z.y (λu v.y) (x (x z)). Without (NT), though, the graphs can miss calls, so that acceptance proves nothing.
- **The order of last-process.** It does not carry over: on B it does not fall on every call, as §5 shows.
- **Two repairs to the script.**
  - The first weight summed with generator expressions. On the (S) mutant it hit the C recursion limit of Python 3.13 before its cap of calls. The weight now uses plain loops, and the mutant check follows the chain of calls directly.
  - The first cycle check also counted a call past the cap as a cycle. It now counts only a call that the recursion is already making. It still finds one in each of the 8.
- **Not tried.** Two extensions were not tried:
  - States that record the second letter of s, which λx y z.y (λu v.y) (x (x z)) would need.
    *(23 December 2026, #187: tried in [refined-check](refined-check.md). With states that record the first two letters of s, and pairs of adjacent letters in place of the front closure, Lemma V accepts λx y z.y (λu v.y) (x (x z)) and the other 7 closed head-X processes that Lemma Z refuses.)*
  - Any treatment of letters that push nothing.

## 9. Limits

- **Review.** Not reviewed. The proofs of Lemmas P, E and Z are short, but they are new.
- **Scope.** The scope is the one-word head-X processes, and among those only the 83 whose folded letters close without one that pushes nothing. The other 865 derived processes have a letter that does not take exactly one word, or a head other than X.
- **Refusals.** Lemma Z gives a sufficient condition. A refusal settles nothing. The 8 unbounded processes are unbounded by the runs of `wordcorpus.py`, not by this check.
- **The closure.** The closure of folded letters gives every pending count to every word built on a taken word. This can only add letters, so it is safe, but it may refuse more than it needs to.
- **The size-change principle** is cited, not reproved. The closure of graphs is computed as in the paper. It stops at 200,000 graphs, and the most any process here needs is 424.
- **Bounded checks.** The brute-force checks are bounded: the short words, the trees for n ≤ 6, and the random sample.

## 10. Implications and next question

- **What #182 asked.** It is answered for the 83 processes in scope:
  - **The check.** Lemma Z, read off the rules, accepts every closed process in scope but one, and refuses every unbounded one.
  - **A second route.** It covers six processes that Theorem W″ (three of them), the chain, the families of words and the weight of #179 close.
  - **What it does not change.** Nothing changes in the count, and #171 settles every operator through size 14 in any case.
- **Uniform checks.** Theorem M orders letters. Lemma Z ranks words by their letters in context, and finds a ranking of the recursion from the rules. Both are mechanical, so both can run on derived processes beyond size 14 without new arguments.
- **What blocks the rest.** In 79 processes a folded letter pushes nothing. Such a letter acts like a K with a level: it takes the front entry and then more. Entries below the front are then taken, so a word that a letter pushed under another can later have letters built on it. Lemma E would need to charge those prefixes as well. *(23 December 2026, #183: it need not. Such a letter acts like a run of K's, and [normal-folds](normal-folds.md) replaces it by them, so that every letter pushes a word.)*

**Next question:** can Lemma E and the weight of Theorem L be extended to folded letters that push nothing, with a check from the rules like Lemma Z, so that one check covers all 169 one-word head-X processes? *(23 December 2026, #183: yes for 166 of the 169. [normal-folds](normal-folds.md) replaces each folded letter that pushes nothing by the K's that it acts as. On that normal form, Lemma Z accepts 156 of the 169 and refuses all 10 unbounded ones. In two of the three closed processes that it refuses, a word has an infinite tree, so no weight of this kind exists for them. λx y z.y (λu v.y) (x (x z)) stays open.)*

## Commands

```sh
python3 -B experiments/small-census/lookahead.py
python3 -B experiments/small-census/lookahead.py --process 'λx y z.y y (x (x (λu.z)))'
```

- The first runs the nine checks and prints `9 of 9 checks PASS`.
- The second prints the folded rules of one operator, the verdict of Lemma Z, and its size-change graphs.
