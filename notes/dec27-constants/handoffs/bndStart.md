### S26-2040/C0 · Testing a composition retract at one constant function

[Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. [Map](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140) · [Common factors §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/common-factors.md#4-constant-absorber) · [Omission test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/erasing-arguments.md#1-the-test).

Can the constant-absorber case be excluded when the state at that absorber may supply arbitrarily many binders? For a proposed composition retract R test its behaviour at KΩ, where Kd is the function always returning d, including after changing the input by programs which agree on the image. First challenge the step lifting one loss of a free state at a zero to an open law. Then check whether the resulting functions still have precisely the claimed fixed classes and whether an exceptional state can avoid the test. The aim is a necessary condition on all nonconstant idempotents or an explicit obstruction. The general problem would still need other absorbers and arbitrary operators.

Private C0/erasure only. No branch or tracked paths, no shared changes, E27, census, integration or publication. Check the critical implication via Lean stdin. Stop at a result, a decisive obstruction or five failed variants.


[Issue #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8121157976)
