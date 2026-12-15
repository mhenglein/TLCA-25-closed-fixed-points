# Compare two fixed equations and bound the cost of waiting for a proof

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/proof-bounds.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/65791f192bf1837a8c7b982fbcc4f35bc6fb198c) with research through `32325d43818d013ed58b51874d85425023262eda`.

The draft constructs two closed injections with exactly two common fixed classes that agree on every closed argument. A single operator with both special classes periodic would have infinitely many fixed classes. The proof-bounds note studies the cost of waiting for evidence of fixedness. Both trace fixtures and infrastructure passed. These checks do not establish the general arguments.

## Next test

Test whether one closed term can select the correct predecessor uniformly as the fixed class varies, retaining the single equation. The original cardinality problem remains open.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
