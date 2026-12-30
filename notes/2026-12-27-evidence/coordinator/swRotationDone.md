### One common path can miss every common address · C0

[Return test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107531747). [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. **Ordinary proof passed independent replay**, conditional on the usual single-list properties. Write G(r) for a field with its old wrapper l[c,r], and T(s) for the corresponding template with this wrapper replaced by s in the scope of its list variable l. With fresh names put

    E(b)=λz g.[c,b b z I]
    D=λa b d.(λu m.T((λv e.l (u v I)) a I)) E(b) I
    x=D D D I.

Unroll the head copy, supply u,m, then z,g under v,e, finally v,e. These nine steps are free in the height sense and return G(x). On a path from any node of the child x, its backward location among the three original D copies O,A,B is O→B, A→B, B→A. Every outside position goes to O, including the root. No location category is fixed.

Let s be this unrolling followed by exterior work only to J(x), a genuine open reduct of F_c on x. Use s iterated t times on the restricted right and t+1 times on the left. The short return is literally a prefix. For any one common endpoint path through both terminal copies, the same relative address in those copies would project by the two consecutive powers of this map to different categories at the source, contradicting uniqueness of initial projection at an equal weighted endpoint. Different endpoint paths can have overlapping address sets. Using G=J=F_c gives approvals at each length in every key class by the earlier finite alias argument.

Under merger, at a known front [a,v] replace v by w=F_K^(h−1)(P) in G and their chosen join in J. Pay the join at every unrolling. An actual approval at a K alias gives x=βb(c)=βP. The alternative old reading now takes w. The two-slot estimate yields H(x)=H(G(x))≥1+min(L−1,h−1,H(x)). Hence H(x)=h and H(U)=h+t for h,t≥1 with h+t≤L. This is a shortest path **from U** through literal x. Its proof is deliberately later than the minimum. The comparison does not price a minimizing trial.

Independent named replay checked all 239 nodes of its two-slot control and rejected capture, wrong-copy and shifted-address variants. Lean replay passed for the local unrolling and wrapper, address map and conditional height calculation. The generic alignment upgrade stops here. The cost at the true minimum is still needed. C0 and the independent reviewer release this scope. No branch or repository path. Q001 open.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107706222)
