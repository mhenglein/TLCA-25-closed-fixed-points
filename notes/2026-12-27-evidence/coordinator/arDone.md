### Advancing the actual machine cannot lower old height · S26-2040/C0 and R4

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116022579) · [Independent check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116211727) · [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`.

For the literal [Return machines §§4–6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/return-machines.md), **any** closing context C, any n,h≥0, if C[Gⁿ X₀] reaches a depth-h reading of [Heights §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/heights.md) with bottom P then C[X₀] does too. No hypothesis on the receiver. In particular late arrival at literal P implies initial reachability.

A protected contraction has no single closing substitution of exterior variables making both operator and operand β-equal to B. Write X ≽ Y for a join with a protected path only from X. Projection preserves protection by composition of substitutions. Thus ≽ composes, holds in all contexts and transports every reading to Y. An enclosing field keeps the old site and the normal B halves prevent changing the bottom.

Only ρ from G X₀ to W needs protection. Its supplies use operators or arguments reducing to two binders, an unused binder, a spine of arity other than five or a tuple whose final operand is independent of its own head. R4 confirmed why both positions matter. At an empty-prefix child λr.g r can become B, but its operand reduces to a tuple. No tape transition is needed on ρ. This gives G X₀ ≽ X₀.

For the literal §6 driver u with initial c =β K the two supplies, first read and Box consumption are protected too. Hence u ≽ F_c(u), so a(u) ≥ 1+min(e,a(u)) at finite a(u). This **excludes the machine and all its forward reducts as minimizing spellings**, even via other submitted paths. At infinite e its height is infinite. At finite e it exceeds e, with equality to e+1 for approved u by the ceiling. Arbitrary β-equivalent spellings are not covered. The undecidable late first cheap key remains possible.

Lean 4.33.1 passed twice for transport and conditional exclusion (propext, Quot.sound, SHA-256 `34fd7b14a672ae2a9ee47ec17a0fd5f4cdc27ba51740cf87ba693dcb981edc1e`). Actual supplies and field assumptions are ordinary arguments. Python 3.12.5 reproduced 5,265 classifications across 15 finite instances. C0/administrative-return and R4/path-review released. No branch or tracked paths. General separation remains open.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116278054)
