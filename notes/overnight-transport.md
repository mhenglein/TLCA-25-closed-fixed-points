# Transport through the protected image

15 December 2026 · [#149 scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7720110170) · [problem](../research/problem.md) · base `0bce7ac0a34582fe79228dca6294636984e4a061`

## Route before the tests

* Use the [reported power theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719849359) as an explicit premise. Check exact transport and also a decoder that waits for an unspecified positive number of steps. Test the identity, a split injection and a single protected answer.
* Replace a closed inverse by positive certificates with auxiliary witnesses. Permit a different operator at each query. Ask for just one successful query among the finite applications of each zero. Try to turn one bad argument per answer into infinitely many different actual solutions. Check that the operator is held fixed inside an individual certificate.
* If finite exhaustion blocks this, determine exactly what information an adaptive choice would have to carry. Test whether powers can carry it, using unsolvable inputs with identical head observations. Count the range of the proposed recovery separately from both full fixed sets. No Lean or paper work.
