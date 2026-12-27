# q=0 control correction

27 December 2026. Private scratch only; no repository claim.

The earlier proposed family `Y_c` is not a valid q=0 return for a
different spelling `c =_beta K`.

Write `B_K` for the installed `B`, whose decoder contains the literal
installed `K`, and let `D_c` be the attempted decoder with `c` substituted
for those two key occurrences. In the proposed source

    Y'_c = M M M D_c I (M M) B_K D_K I P_K,

the `s` supply in `D_c` supplies the original `B_K`, not a `B_c`. Thus the
old child is literally `B_K B_K = P_K`; after its prescribed head steps it
becomes `Y_K`. The outer result is therefore of the shape

    F_c(Y_K) = Omega c V(c,Y_K) P_K,

not `F_c(Y'_c)`. The independent terminal `P_K` is untouched and remains
the installed terminal. Replacing the supplied `B_K` by a `B_c` would make
the old child use `P_c = B_c B_c`, so it would no longer match the literal
independent terminal `P_K` required by `F_c`; it does not repair the
q=0 certificate.

For `c = K`, the old `Y_K` return is the known eight-round q=0 return from
`notes/resolution/payments.md`, but `j(K,K)=0`, so the candidate gate rejects
it. No low-height accepted q=0 minimizing witness was produced.

The genuinely free q=0 control from B2/Test 5 is different: its free path
preserves height. Under the merger field law,

    a(F_c(x)) >= min(L, 1 + a(x)),

and free preservation gives `a(x)=a(F_c(x))`; hence a finite subcutoff
height would imply `a(x) >= 1+a(x)`, impossible. That control cannot have
`a(x)=1` and cannot serve as a minimizing counterexample.

The remaining valid statement is only the stationary-grid observation:
for q=0, `u_(j+1)=u_j` and therefore `H_j=a(u_j)` is constant. This by
itself neither constructs an accepted q=0 trial nor rules one out at
`p >= 9`. The earlier inference from `Y_c` to an accepted low-height
control is withdrawn.
