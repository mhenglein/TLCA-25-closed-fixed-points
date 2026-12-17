# Review of observations on zeros

17 December 2026 · [Result](../notes/zero-tests.md) · [Initial question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820228422) · branch `codex/tlca25-captured-arguments-20261217`, base b93cc680 after [18860da2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/18860da24ca35e05ef21b53df5a96162a1aa3530).

Can a more sensitive observation supply the implication to β equality missing from [the injection test](../notes/last-arguments.md)? The answer for the particular well-founded tests in this note is negative. In fact the result shows which part needs the two readings from an actual collision. The comparison on complete histories alone uses no collision at all. The lower bound on the number of alternatives needed to distinguish **finite** iterates from histories uses the collision, and is sharp for the two-reading hypothesis. This does not show it is sharp for finite fixed count.

## Attacks

1. **Losing the bit being queried.** Arbitrary padding by other zero terms can change the exact syntax of the term, and applying a zero to another zero can change its maximal proper zero holes. The rule receives all syntax outside those holes and their exact positions. It cannot receive an arbitrary predicate of the *fillings*. Such an extension would allow using the β-class directly, making the proposed implication false as soon as two fixed points exist. We allow a hole to have an arbitrary demand state, before seeing its own tree. The state space and branching need not be finite.
2. **A rule that changes after contraction.** At (λx.x x) Z the outer representation is different from the one at Z Z. In particular duplicating the operand need not preserve any one rule test at the original skeleton. The proof uses a new match at each particular reduct, after advancing the exterior on all the compared terms. Closedness of a larger piece uses the same bound names and ignores independent changes to closed insertions. The test for exposing a binder projects in either direction by the zero condition. There is no claim of a preserved hole count along reductions.
3. **The root itself is selected.** A single marked whole term can show an entirely different tree once its filling changes. In the history argument reaching a whole variable is impossible by following the intervening F boundary. For (2), if a single letter can be reached, at most one edit has affected that letter. An unchanged edit proves the conclusion on the class. The proof must do this before trying to compare any proper holes.
4. **Removing a choice can break the transfer.** Each edited proof may succeed on a different alternative of the same table. Big fan-out of the *demands* of one alternative costs no extra choices. Every one of those demands receives the entire successful subfamily for that alternative. Unbounded well-founded height is allowed, since a finite maximum of ordinals strictly decreases when every retained component decreases. The example with Ω reaches the precise bound for the sum. Multiplying at every demanded hole would give a weaker estimate. Charging just one for multiple alternatives would be false.
5. **Actual sources.** Open equations proved by confluence by themselves need not place the fillings at literal common positions in the two given reduct cones. We use one iterated complete development of the common open term and the triangle on both sides. Arguments stay zeros so one development commutes with the simultaneous substitution, including free-variable inputs. Later on the copies can have different spellings. Keeping the same spelling through *every* later reduction would be unjustified. The five-step control in [Captured arguments](../notes/captured-arguments.md) still blocks reverse inference to a selected earlier dynamic event. All costs here refer to forward parallel steps on untyped terms.
6. **Composition costs.** Attaching many small subtrees above independent leaves cannot be charged one at a time. The simultaneous cost is the maximum. We replace the bottom leaves at each step and use one copy of the previous open comparison, with a substitution. A proof adding a copy of the previous cost separately for every untouched side branch at every level would fail to establish the linear time.
7. **Choice of initial spelling.** The 2ⁿ upper bound in the example is given in the specified cone of the exposed nested open R terms. It does not bound undecoded prefixes with all the β redexes of the initial F applications still present. The whole filled syntax is supplied. This is a different experiment from following any fixed list of routes without seeing the siblings. The lower bound in §1 applies in any chosen cone. In §4 the all-A tree proves attainment for the exposed cone, even when the filler is known.

## Reproduction

From the root run

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/zeros_check.py | diff -u results/captured-arguments/zeros.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.JoinCost.Expose
python3.12 -B ../experiments/captured-arguments/zeros_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python check](../experiments/captured-arguments/zeros_check.py) uses nameless syntax from [Background](../experiments/captured-arguments/background_check.py) and insertion from [Sites](../experiments/captured-arguments/sites_check.py). It is deterministic. [Recorded output](../results/captured-arguments/zeros.json) on Python 3.12.5. It tests closure under every individual contraction in each of the 54 open states. The graph limit of 80 and the weak head limit of 16 raise errors and neither was reached. The two distinguished variables occur once in every state. Counting actual positions under binders gives 38 different ordered pairs over the whole graph. At 672, 20, 6, 4 and 2 of the other proper parts closed relative to the two names, a binder is reached in 0, 1, 2, 3 and 4 head steps respectively. Hence there is no need for a general decision procedure for zeros in this enumeration.

The 127 individual leaf choices for n from 0 through 6 inclusive check the actual constructions with all other leaves literal A, including an open reduct of the iterated application, their common filled term and the prefix test. At n=6 there were 64 choices and the longest path had 30 edges including binders. This tests finite instances. The all-n proof uses induction and the exhausted one-level graph.

The [Lean check](../experiments/captured-arguments/zeros_lean.py) uses Lean 4.33.1 and the actual terms, parallel reduction and substitution from the repository. It proves the join bounds, simultaneous development comparison and cost estimate for grafting one tree per word. The word theorem assumes the one-layer comparisons and constancy of the filler under substitution. The last two tests specialize the existing marked reduction lemma to bounded paths, with the preservation property as a premise in the last test. In the twelve printed dependencies, `advance`, `Meet.toRun`, `Meet.cone`, `Meet.back`, `Meet.chain`, `commute`, `same`, `later` and `outside` use propext and Quot.sound. The other three also use Classical.choice. The transfer for whole tests, identification of the residual positions as disjoint groups, the collision and its application are ordinary arguments. No formal expansion or publication.

SHA-256 hashes follow.

```text
c996b3bf2f5aecbdfff782f233e969c0d00f3e203307528f24e3e175dd9e122f  zeros_check.py
9812f170065f8ccc95f9bec3b754deee15c8e9ce49ac48b8fb17e6c20cbb86d8  zeros_lean.py
86d623ee44afcad96b49eea36af0882e90ba04f15488b3b907263d277124bc26  zeros.json
```
