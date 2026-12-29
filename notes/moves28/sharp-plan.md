# Determine which powers have a joint presentation

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8180012540) · [First proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8180171643) · [Extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8180412455) · [Result](sharp.md) · [Limits](sharp-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `8ad4d605b5e508329277557624e4f1cd5d7ab23f`, draft #196. New paths only under the four moves28 directories. Preserve the formal library, problem, ledgers and publication freeze.

The [moving parameter](moving-depth.md) rules out the first j+1 powers. This gives no answer at j+2. Even a very large necessary power might always suffice. Settle this before trying more padding.

1. Can the two slot body from the [fixed parameter](axes.md) be used twice, with a different old field on each side? Test the case of two applications of D₀ to a free variable. Reject any construction which gives only a pair of separately realized equations.
2. Start with one closed hit and the explicit open equation for the raw call. Try different padding depths on the two sides. Locate the first point at which the varying argument can cross to the other parameter. Test the order of the indices independently by following one path in a lower bound proof.
3. Supply actual closed combinators meeting the assumptions. Work out the free application of each power. A closed selector is only required to work on closed terms. First try to break a proof that needs more.
4. Calculate the raw head openly. If it contains a missing application, test using that exact application on the outside. Verify separately what this preserves on closed inputs. Identify where finite total is actually needed.
5. Seek independent objections to the terminology, the hypotheses and the two directions of the equivalence. Stop at proof, counterexample or five to eight unresolved versions. Keep diagnostic inputs as well as successful ones.

The [adjacent result on erasure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8179925137) has a different reference and cycle hypothesis. Neither it nor a global implication from finiteness to open equations is needed here.
