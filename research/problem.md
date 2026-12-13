# TLCA 25 · Closed fixed points modulo β

Benedetto Intrigila asks [how many fixed points a combinator can have](https://tlca.di.unito.it/opltlca/problem25.pdf). The sheet specifies closed F and λβ. We follow [MPSS, pp. 1 and 7](../sources/README.md) in making closure of the points explicit.

Terms are finite trees x, (M N), λx.M modulo renaming bound variables. Application associates left. Closed means no free variable. One β-step contracts (λx.M) N to the capture-avoiding substitution M[x := N] anywhere, including under λ. Write →* for zero or more steps and =β for their equivalence closure. No η, infinitary rule, observational equality or extra equations.

For each closed F let S(F) = { [X]β | X closed and F X =β X }. A class needs a closed representative. Congruence makes the condition independent of representative. Determine { |S(F)| | F closed }. In particular, for all closed F and all closed inequivalent solutions X,Y, must there be a sequence of closed solutions Uₙ with Uᵢ ≠β Uⱼ whenever i ≠ j? A negative answer requires an upper bound on **all** solutions and leaves the other finite sizes to classify.

Every S(F) is nonempty by self-application and at most countable by finite syntax. A β-normal form contains no redex. If a closed solution has a normal form N, reduction preserves closure and F N =β N. Thus the published normal-point case applies. See the [proof plan](PLAN.md) for the remaining case and first tests.
