# A fork whose only join is larger than both results together

28 December 2026 · [Why the sum matters](dual.md#3-the-joint-bound) · [Earlier family](../../research/approaches/A027.md#4-what-happens-at-an-upward-turn) · [Replay](dual-replay.md)

The [first bounded search](../../experiments/commands28/historic.py) looked for v reducing to two terms with no cheap common continuation. It completed with [no candidate reported](../../results/commands28/dual/historic.txt). The old loop did not require its second candidate to be reached from v. It also looked up reducts in a table built only on the initial pool, and compared the cost with only one arm. It cannot certify the property needed here. Keep this output as history only.

The [repaired test](../../experiments/commands28/forkcost.py) restricts both arms to descendants and extends the table on demand. It checks all 2,622 closed de Bruijn terms with at most nine nodes, exploring sequences of at most eight one-step contractions per reachability query, including under binders. Among 2,540 candidate ordered pairs surviving the initial filters it found no hit even for the one-arm inequality used by the earlier search. Bounded result UNKNOWN. There is no claim of minimality for the following control.

## A direct witness

Write Ω = (λx.x x)(λx.x x), I = λx.x and H = λx.Ω x x. Use three layers and four copies in [A027](../../research/approaches/A027.md). Put

    T = H (H (H I))      U₀ = I        Uᵢ₊₁ = Ω Uᵢ Uᵢ
    P(z) = Ω z z z z     G = λx.P(x)   U = U₃.

The source G T (66 nodes) reaches P(T) (201 nodes) by one root contraction and G U (112 nodes) by expanding T inside out. Both reach P(U) (385 nodes). The only possible contractions within U or within G are the exact loops of Ω. Every reduct of G U is G U or P(U). On the other side the Ω-headed spine of P(T) is permanent. Its operator cannot become the abstraction G. Thus P(U) is the only join.

The script checks syntax sizes, the indicated steps on both sides, the path to the common result and the full two-element reduction closure of G U. The operator argument excluding G U from P(T) is ordinary. [Output](../../results/commands28/dual/forkcost.txt). This example disproves a generic bound by the sum of endpoint sizes. It supplies neither a counterexample to separation of the two J outputs nor a finite count.
