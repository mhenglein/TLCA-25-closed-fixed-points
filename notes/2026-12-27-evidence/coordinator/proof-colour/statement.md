# Two histories of a literal recursive call

S26-2040. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Standard untyped finite syntax and beta under binders. Let G be any closed term. Take a normal closed Q with Q I →* G, I = λx.x. Set

    D = λd q a v w b.q I
    P(s) = λx.x D Q s (x x)
    U(s) = P(s) P(s).

The variable x is fresh for the filling. The closed fillings s may have arbitrary proper redexes.

A **form** has the grammar

    A ::= x | λd x.A | (A c) A | (λx.A) A

where d is unused, each c is an arbitrary closed term and each occurrence may use a different c. In the last production the displayed lambda and application need not individually be forms. A power is written at a fresh free variable z, with G^0 z = z.

1. Assume some positive open power G^m z is beta convertible to a form. Then either a positive open power has a reduct without z and G has exactly one closed fixed class, or the single closed lambda term λs.U(s) injects the entire closed beta quotient into the fixed classes of G. In particular there are countably infinitely many of them in the second case. The first alternative holds exactly when a positive open power loses z. The exclusive conclusion is asserted under the stated hypothesis only.
2. As a different sufficient hypothesis for that same dichotomy, assume that for unboundedly many n the open term G^n z is convertible to an expression none of whose reducts contains any literal P(a) P(b) for arbitrary possibly open a,b with the half binder fresh for the tag, with the displayed Q. In testing a subterm treat its surrounding binders as free. One may instead require cofinal avoidance on the same unbounded set of exponents. This means that each reduct of G^n z has a further reduct without such a literal call. A new literal call across a substitution boundary, potentially after copying, must be accounted for.

No other properties of G are assumed. In particular no restriction to normal fixed points or to arguments with normal forms is intended. For a weaker test on closed normal indices alone, require cofinal simultaneous avoidance of U(a) and U(b) for each pair of distinct chosen closed normal tags on an unbounded set of exponents that may depend on the pair. Then these chosen tags inject into the fixed classes when no power loses z. Compare notes/resolution/root-cover.md §§3 and 4 and research/claims/C005.md.
