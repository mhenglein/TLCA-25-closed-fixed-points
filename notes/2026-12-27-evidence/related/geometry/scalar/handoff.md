# A1 scalar head handoff to C0

27 December 2026. **Partial result. TLCA 25 remains open.** Read-only base `2d6fe3160a8816a06a16f183d0a870122a509a89`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. All line references are to [report.md](report.md) unless a Lean file is named.

## What survives

**The proposed overlap inference fails** (14–89, 96–128, 152–183). For one normal decoder of a closed root-active scalar operator, all closed tagged calls coincide at p. At another fixed Y, changing the printed p in T(Y,p) to Y changes the result. Yet the exhibited fixedness proof replaces it with a new print and the collision can move entirely inside that print. This example has infinitely many fixed classes. It leaves open a better chosen comparison or an argument using finite total count.

**Strongest direct count implication** (1038–1125, 1127–1231, including the repair at 1196–1204). Write E(z)=F z. Assume two distinct closed fixed classes and finite width, the supremum of individually necessary occurrences of z in one reduct after naming them separately. Level zero means reduction to z. At level n+1 the expression is root-active, its empty-stack push ranks tend to infinity, and infinitely many saved operands are level n and independently live at their pushes. Any finite level implies countably infinitely many closed fixed classes modulo pure β. The nested argument is an ordinary proof for review.

**Last extension** (2174–2232, 2272–2290, 2305–2379). For finite positive width w and least finite positive live access depth h as in 2186–2196, even with changing deterministic addresses, only finitely many fixed X admit open equations B(x,X) =β Fᵐx =β B(X,x) for any m>0 combined. At w=1 the bound is 2ʰ−1. For general w use 2315–2319 with L=wh, H=hL, W=wᴸ. A single such class and other fixed classes without these equations remain possible.

## Verification boundary and release

Before interruption the written evidence ended at §43.6. Separate.lean assumes the output and decoder/printer shapes (89). Pins.lean assumes agreement of printed pairs (183). Reuse.lean checks two-visit transport for actual marked reductions (1117–1125). Brackets.lean assumes the derived-word identity. Orbits.lean takes the orbit partition, transport and infinite orbits as hypotheses. Prefix.lean assumes compatibility and depth bounds (2295–2302, 2373–2379). These targeted stdin checks passed. The β action, additive depth and full counting implications remain ordinary arguments.

**First break test.** At height two, try to invalidate §41.3 (2218–2224) with repeated inverse comparisons through differently purified children. They must induce reverse paths on the same focus while retaining unbounded branching after pruning. Equality of endpoint values alone cannot justify cancellation.

After compaction I verified the base, formal tree, final three source hashes and unchanged 2,380-line report SHA256 `ab7d1adc409daa5463a84434aab6795c6fa3f2d736e5e3284f5c9cc02a8f63e6`. No new proof, rank relaxation, build or Lean rerun. I release all my private paths and evidence to C0 and retain none.
