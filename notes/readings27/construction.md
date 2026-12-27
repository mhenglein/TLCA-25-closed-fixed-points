# One reader at fixed states and crossed readings at every depth

27 December 2026 · [R27 plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8130983645) · [Q001](../../research/questions/Q001.md) · [Lean source](Returns.md)

## 1. Target and result

All equations below use finite pure λβ, with capture-free substitution. A pair is the Church pair ⟨x,y⟩ = λs.s x y with projections L and R. Fix distinct indices of [Paired spectrum §1](../resolution/paired-spectrum.md#1-statement) and write P,Q for those two closed operators with W = ℕ ∖ {0}. Put

    D = { (Y P, Y Q) | Y closed }                 S(x,y) = (P x, Q y).

D contains every diagonal and the pair (P,Q). Exactly two pairs in D are separately periodic at their respective operators. Both are fixed by S. Call them the special pair and the default pair. This is the earlier ordinary theorem, used as an explicit input below.

Can **every actual fixed state** be forced to have a shared program for its two readings when outputs on arbitrary states are allowed to fail even after any fixed amount of iteration? Yes. A single operator G independent of the two test programs gives these counts.

| Return condition on G | Number of distinct visible pairs | Fixed states or observable combinations |
| --- | --- | --- |
| Fixed (countably many states) | 2 | One fixed class over the special pair, countably infinitely many over the default pair |
| Returned after a given odd number of steps | 2 | Only the two jointly readable pairs |
| Returned after a given positive even number of steps | 4 | All combinations of the two choices, including two unreadable crosses |

Return after k steps means the period divides k. At **every** finite image depth an unreadable cross occurs, even on a two-sided history. Thus no uniform finite initial segment of the iteration enforces readability. The underlying G has infinitely many distinct fixed classes. This settles a question about observations, leaving the full counting question open.

## 2. A closed program, including arbitrary inputs

Define the following finite terms, with E written as notation for the displayed abstraction.

    E(f) = λv.f v               T = λu f.f (u (λv.f v))
    G = λz.⟨T (R z), L z⟩      O(z) = ⟨(L z) P, (R z) Q⟩.

The two components of a state are programs. The observed outputs are their applications at **different** tests. The first attempt to combine the equations directly by applying P and Q in parallel retains every crossed solution by [the product calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/example/report.md). Here the programs exchange places. Only one slot applies T. This forces literal agreement of the two stored programs at a fixed state.

If G z = z, then z is a pair up to β. Projecting shows R z = L z and L z = T (R z). Conversely every U with T U = U gives a fixed state ⟨U,U⟩. Projection gives separation, so this is a bijection on **all** fixed classes, including divergent and initially noncanonical inputs. See `fixedIff`.

For either test F = P,Q, the term F is an abstraction, so E(F) = F by contracting the application under the binder. Thus T U F = F (U F). At a fixed state, U witnesses both observations and each is fixed at its own coordinate. This is `forced`. No test of the syntax of an input is needed.

For a fresh f, E(E(f)) reduces to E(f). If T U = U then

    U f = f (U E(f)) = U E(f).

Indeed apply the defining equality also at E(f). These are β reductions, with no η conversion. More importantly the literal abstraction T U is determined by the open reading U E(f). Consequently two T-fixed readers with equal open readings are equal as closed terms. This is `oneReader`. Equality on all closed inputs alone would not justify the same step.

If the pair must occur as a stored field of the result, take H z = ⟨O(R z), G(R z)⟩. Its fixed classes are precisely ⟨O(w),w⟩ for G-fixed w, by the two projections. H iterated n+1 times on ⟨d,w⟩ has first field O(Gⁿ w). This changes neither the count nor the failure of every finite cutoff.

## 3. Instantiating the table and isolating the infinite family

Write Dₙ = pₙ pₙ and Yₙ = λf.Dₙ as in [Canonical spectrum §2](../resolution/canonical-spectrum.md#2-a-family-with-a-visible-last-argument). In particular Y₀ is Curry's combinator. Use **A = Y₀ and B = Y₁**. Turing's Θ specifies the default *outputs*. No fixedness of Θ under T is required.

For every n, each occurrence of f in Dₙ is an applied head. Consequently Yₙ E(f) reduces to Dₙ by contracting just the new wrapper applications. Also Dₙ reduces to f Dₙ by the displayed calculation in the cited note. Hence T Yₙ = λf.f Dₙ = Yₙ. The [literal control](../../experiments/readings27/literal.py) exhibits both arms of this join at n = 0 through 8. The [first run](../../experiments/readings27/literal_first.py) kept unfolding an inner recursion before applying T. Its 128-step cutoff was inconclusive. Contracting T and applying the reader before simplifying the wrappers gives the recorded finite joins.

The remaining hypotheses of `Table P Q A B` in [Returns](Returns.md) come from Paired spectrum. At any closed U with U P and U Q separately periodic, if U E(f) = D₀ then both answers equal those of A. Otherwise both equal the default answers. The D₁ reading differs from D₀, so B attains the default. Both coordinates separate A from B. In particular the positive branch includes equality of the **open** readings of U and A. Lean does not construct the list programs or verify Paired spectrum here.

Now `oneReader` makes every fixed state over A equal to ⟨A,A⟩. Both outcomes occur, and neither any third observation nor any other spelling giving a new class over A is possible. There are two ways to see why the default is infinite.

* The T-fixed Yₙ are pairwise distinct. An equality would imply equal open readings, contrary to separation of the Dₙ. Every n ≥ 1 belongs to W.
* Independently, [Guard.infinite](../../formal/FrontierResearch/Guard.lean) applies to the actual body of T. `readerMany` and `stateMany` give an infinite separated family without assuming a table. At most one index can be the exceptional state. Discard a finite prefix ending there if it occurs. `infiniteDefault` proves that every remaining state in this sequence has the same default observation. This argument makes no computability claim about finding the exceptional index.

More generally retain any specified finite set of m indices. The same G and corresponding P,Q have m+1 fixed observations, with exactly one fixed class above each retained index and infinitely many above the default, by the same open-reading argument. The Lean table specializes to m = 1.

## 4. Period and loss of information

On pairs the complete iteration formulas are

    G^(2n)(x,y)   = (T^n x, T^n y),
    G^(2n+1)(x,y) = (T^(n+1) y, T^n x).

Any positive return forces the original state to be a pair. At odd return, y = Tⁿ x and x = T^(2n+1) x. Thus x P and x Q are both periodic. They are the corresponding two outputs of one choice and are already fixed. In particular y Q = Qⁿ (x Q) = x Q. This proves `oddReturn`. At a positive even return both x and y separately pass the two periodicity tests, so there are at most four combinations. The states ⟨A,A⟩, ⟨A,B⟩, ⟨B,A⟩ and ⟨B,B⟩ witness all four. Their crossed observations cannot come from any single reader, since such a reader would pass both tests but give different choices. They are exchanged by G. Hence the same crossed state has a predecessor of every depth, also proved by `escapes`.

Here is a separate obstruction to throwing away the programs and keeping only the two observations. Suppose a map on observed pairs must implement k steps of G on **all** states.

* When k = 2n > 0, the map is necessarily (x,y) ↦ (Pⁿ x,Qⁿ y). This follows by the even formula and O being onto all pairs via constant readers. For noncanonical inputs, the first step of G depends only on the two projections, so the same identity holds. This induced map fixes the entire product of the original fixed sets, including infinitely many extras.
* When k = 2n+1, there is no such map, even as a set function on β classes. The two states ⟨I,I⟩ and ⟨I,K(Q)⟩ with K(Q) = λx.Q have the same observation. Their new first readings are P^(n+1) P and P^(n+1) Q. These differ by injectivity of P and P ≠ Q. The operators are distinct by the different rigid head markers after application. This is the `blind` test.

There is a stronger failure on **periodic inputs alone** for the purpose of counting fixed points. Even powers fix the crossed observations. For odd powers the four observed combinations on this locus simply transpose the two choice indices. That is a set-theoretic rule giving exactly the two desired fixed combinations on that four-element set. Extending an update to a closed λ term on unrestricted pairs while preserving these two would meet the [guarded-representation obstruction](hidden.md). The all-input calculation alone would not justify that conclusion.

## 5. What must change

The [previous retraction test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/example/diagonal-application.md) assumed a range law away from fixed states. This example violates that law even on arbitrarily long histories. Nevertheless it has too many fixed states, all but one over a single visible result. A new construction would need to eliminate those states without keeping two recoverable guarded answers. The [hidden-data test](hidden.md) also rules out merely burying them below inert applications. The ordinary and formal steps in these deductions have separate assumptions.
