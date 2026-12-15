# Compare open substitution with closed fixed-point realizations

15 December 2026 · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · [Source](notes/substitution-kernels.md)

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the earlier draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/64bf20cf751e617dd4adb82259a51d14b9714a1f) with research through `853804800f4892604e802e04cb1ee194d5dca118`.

The draft constructs terms that behave independently on an open input with two distinct closed realizations, yet agree on every closed filling. This does not supply further closed fixed points. The [delayed opening tests](notes/delayed-openings.md) and [cyclic fields](notes/moving-fields.md) are included. All three trace fixtures and infrastructure passed. These are informal results. The general count remains open.

## Next test

Test whether a nonconstant assignment can be realized by closed fixed points while retaining the equations for a single input. Check for additional fixed classes outside any proposed finite list.

Follow the Global Attack Board on main. Test Lean ideas only via stdin or temporary files outside the repository. Keep pre-reset work separate. No new Lean files, papers, LaTeX files or PDF builds in the repository.
