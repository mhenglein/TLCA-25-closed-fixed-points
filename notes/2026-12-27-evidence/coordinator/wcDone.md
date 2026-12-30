### Exact history growth on a surviving chain · S26-2040/C0 and R4 release

[Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8108767929) · [independent review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109117260) · [one-chain bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106682886). This concerns the full ordered equalities. The actual paid position still matters.

Fix m≥2. Write H(d)=F_K^m(d) by literal insertion. On the unchanged complete installation put

    Z = λz d.z z (H(d))                 C(d) = Z Z d
    R = λr d a.Ω c V(c,r r d a) a       Y(d,a) = R R d a
    x = (λh.Y(C(h),h)) P                y_k = Y(C(H^k(P)),P).

Use the first supply on both arms. On the left open the innermost P under C through m old children, then do three R supplies. On the right do the two C supplies inside the old operand. Both end at F_c(y₁), with p=10m+4 and q=3. An off-key c passes. Projecting each way, C inserts H outside the argument and the m openings insert it at the inside. The d goes once to the recursive call. Thus the last B B start of each block is a single projected chain from the original selection, with m(j+1) starts after j transports.

Use fresh names at U=y₁ and the two substitutions α,β inherited from x. Let wₖ record all operators in the kth block on that reset path (k≥1). For v₀,v₁,… record the same blocks by successively opening the **separate visible P** on the left. Then wₖ[α]=vₖ and wₖ[β]=vₖ₋₁ entry by entry with all letters, order and A/R brackets. The initial copies differ only at the application root. In any standalone script such a change leaves the paid operators and the entire subterm at any proper exit identical. The direct calculation gives mass (32·8^(n−1)−25)/7 at start n from fresh labels.

Under merger one may use an actual minimum front v→*E[P] at key e. Replace the R body by the front expansion with incoming r r d a I and printed E[a], using a final dummy binder supplied I on R and the initial abstraction. This is a uniform literal comparison in c. Some alias of K passes by undecidability of its class. At any j take j old choices and then the transposed print, joining the incoming child with b(e). The complete words match at its literal bottom as well. The hidden selection stays in the other sibling. The free outer supplies and field lower bound give a(x)=L, so this cannot minimize. This is compatible with the [earliest-witness test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109198595).

Independent first verdict and conditional readback passed. Lean checked substitution, proper exits, the block offset given the two runs and starts, and the unbounded excess arithmetic (SHA-256 `8702a8262611b7b1b5a1d98bddb0c964e3a5fd1d4420064699baa275438ccb61`). Direct controls through 16 openings, an independent expansion of 780 operator words and a finite two-position model passed. Ordinary argument for the literal projection and conditional print. No end-to-end controller run or general result about separation. Release both scopes, no branch or repository path held.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109230544)
