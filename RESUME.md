# Test one power of a unary operator at two inputs

16 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/one-power.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/4b19f111da5251c6e0249e1cd0a8147d883588f0) with research through `68cf685954729372e8625167481e05dc6cf76812`.

For closed G, the draft derives one or infinitely many fixed classes if some positive power at Ω has a λI representative. Agreement of a single power at Ω and Ω K with the same variable-containing A104 expression would force infinitely many classes. Both arguments are informal. See the [review and scope of the checks](reviews/one-power.md). Infrastructure passed. The Python trace matched the fixture for 15 unary and 68 coordinate restarts, 108 erasures and ten renewals. No proof covers every G. Q001 remains open.

## Next test

Test whether two supplied reductions suffice to decide which exit occurs. Track the source of each emitted layer through duplication and changes of presentation. A separation needs actual reductions for both exits.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
