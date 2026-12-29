# Independent attacks on the old waiting list

28 December 2026 · [S28 plan](../../notes/descent28/plan.md) · [E28 wait](../../notes/codes28/wait.md) · [second attack](extra.md)

## Kernel test and two failed inferences

Given a join of two literal code expressions, try to prove a bound b on the number of T steps used in the kernel equation of E28. Start at equivalence closure of β, D × D and U. At the next stage add (T x,T y) for each pair from the preceding stage, then take equivalence closure again. A bound by the size of the original common reduct would suffice. The D and U classes and all finite iterates of U in this description cannot identify the special and default readers. This is a proposed induction, with a missing case below.

* T is **not** injective on the whole domain. Ω and λz.Ω z are inequivalent, yet applying them to λv.f v gives equal terms, and so their T images agree. The [control](../../experiments/descent28/controls.py) verifies the joins and the two terms' only one-step reducts. We checked [the earlier proof](../../notes/codes28/Shape.md). Its cancellation is restricted to im T, so it survives.
* [Model](../../notes/descent28/Model.md) instantiates the path assumptions of [Depth](../../notes/codes28/Depth.md) on two elements. Take T the identity, C and H constant true, and no zeros. All assumptions hold and both inputs have the same code. This refutes separation from the abstract assumptions alone. In particular it respects the output and action equations, which an arbitrary equivalence relation need not respect. It is no judgment on realizability in pure β.

The initial kernel review also suggested that

    a(A) = a(T A) — b(C A) = b(C B) — a(T B) = a(B)

allows a self-supporting first wrong comparison. **Withdrawn as an objection to literal descent.** This is a path under the assumption C A = C B. It need not appear with admissible bounds in a chain extracted from a smallest join. If the two middle programs dispatch to literal nested code tags, the smaller endpoint and the rigid projections do give a smaller actual code join. See the [corresponding descent](../../notes/descent28/selective.md#reflection-up-to-an-explicit-region). The objection survives only for an unranked equation of relations.

## Retaining an index under arbitrary reduction

The same review initially used the word pending for two different cases. A wait that will **never** return has no abstraction reduct. A wait that **has not returned on this reduction** may still succeed. [Pending](../../notes/descent28/Pending.md) concerns only the first case. Two zero operators applied to normal numerals cannot agree unless those numerals agree. The normal right child survives in any common reduct.

For the other case change the syntax of [the retained-argument construction](../../notes/codes28/wait.md#control-with-a-retained-final-argument). Fix a normal Church numeral n_z for each literal spelling z, injectively. Put

    V_z = λr.λf.f (D_z (λv.f v))
    M_z = S_z V_z
    W_z = M_z n_z.

Generate the whole index, including this change, by the recursion theorem as in [the compiler](../../notes/codes28/wait.md#the-wait-compiler-after-review). S_z is the A019 totalizer at a fresh wait address. Search for z = C x. At success it returns I. In parallel check for an abstraction reduct of S_z itself and return Ω if that wins. The latter is impossible by confluence, as before. D_z is a separate ordinary partial computation decoding the first successful x by the identical search order. It may use only the search for z = C x, since the competing event never wins. It has no argument r. The syntax generator writes both programs without running either search. A single construction fixes every program's index, and the proof search refers to that installation.

On success S_z t = t for a fresh variable. [Dispatch.select](../../formal/FrontierResearch/LiteralReturn/Dispatch.lean) with V_z substituted gives the weak head path to the *literal* V_z. The substitution for the unused r cancels. Hence [Dispatch](../../notes/descent28/Dispatch.md) gives, for each actual reduct P of W_z, either

* P is an application retaining n_z as its final argument, or
* P is a reduct of λf.f (D_z (λv.f v)).

The second expression is literal, without replacing D_z by the winning syntax. In a common reduct of two successful waits with distinct indices the first case cannot occur on both sides by rigidity or on just one side by the binder. Thus both displayed bodies lead to the common reduct. On failure S_z, M_z and W_z are zeros by the failed search and closure of zeros under application. The same-index case needs no comparison of distinct requests.

This settles a **local** wait comparison. It gives no uniform price for a successful search. In particular a path may go through b(z) and b(z′) at equal inputs. A small join of those packets gives a small join of z and z′. Each winning witness supplies a separate conversion from its input to C[x] or C[x′]. Composing these conversions does not give a smaller join of C[x] and C[x′]. Even a literal wait comparison need not be the place where a path changes from one input spelling to another. Treating a b packet as a returned a packet would miss this case.

**Verdict.** No proof of a forced merger, separation, or an extra fixed code for E28. The revised dispatch is an ordinary compiler argument with a checked conditional reduction lemma. The [new program](../../notes/descent28/selective.md) removes unlisted inputs from the comparison unless fixedness itself has been certified. It changes the goal of the descent.
