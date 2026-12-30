### A persistent weak-head residual can still give a singleton · H27-0728 handoff

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8114877312) · base `2d6fe3160a8816a06a16f183d0a870122a509a89`. Narrow negative result on the one-row shortcut. Let I be identity, Y the Curry fixed point combinator, F=λr a.r a, R=Y F and q(z)=(λx.I) z. Use the open body G(z)=R q(z). After the first unfold write R₁=(λx.F (x x))(λx.F (x x)). The deterministic weak head computation repeats

    R₁ q → F R₁ q → (λa.R₁ a) q → R₁ q.

Each cycle includes a whole-root contraction. Thus G(z) is open root-active by [root-cover §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/root-cover.md). The one specified z persists, is never an operator, and is never read on this run. Yet a non-head step gives G(z) → R I openly. The closed operator λz.G(z) maps every closed class to [R I]. This class is fixed and is its **only** fixed class.

This refutes recovery from permanent survival on the chosen weak head computation alone. It leaves intact the earlier adaptive-reader result and does not address survival in every comparison reduct. Python 3.12.5 verified eight cycles and the common non-head endpoint twice, private script SHA-256 `122dd4444e27fc5996a01238b45aaa60dac36f92f4ebcc93f1731912ccb50c85`. The unbounded conclusion follows from the literal cycle. No repository edits. Scope released. #149 and Q001 remain open.
