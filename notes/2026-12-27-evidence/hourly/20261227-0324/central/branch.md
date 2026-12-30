# Count the positions usable on one branch, even after further reduction

27 December 2026 · H27-0324 · [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8110786484) · main 2d6fe3160a8816a06a16f183d0a870122a509a89. Private conditional ordinary proof and scoped arithmetic. No installed gate changes or conclusion about the total count.

## Why this test

The [earlier bounds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8110313412) forced large written inputs and list exteriors. The [deposit control](deposit.md) shows that even a fixed small number of right contractions in the old child can achieve both growths at genuine K-equivalent prints with the prescribed ordered charges. All the right charges may be in the wrong place. Which duplications can pay for *nested* roots on one actual reading? This is separate from recognizing the dates of payments at moving horizontal cuts.

Use the assumptions and notation of [stationary](../../20261227-0220/central/stationary.md) and [exterior](../../20261227-0220/central/exterior.md). Assume the literal v2 merger and a minimizing approval, an earliest visible comparison S of depth l≤h+d+1 with r≤l already marked positions, and its actual residual grid. The left arm is p rounds and the right arm q, with n bits, i the assigned index and d=a(U)−h. We have r>n+1 and i>n+d by the same window and bit bounds. The j-fold prescribed horizontal path is D_j. The t_j starts counted here are those of D_j/S at and below the original literal bottom P of S. Use u_j as before, and M_j for the middle list at the j-th zero-based grid state, with the **entire** neutral incoming wrapper a [k_j,u_(j+1)] replaced by a single fresh inert variable under the list binder. Use this same replacement for all j. On the submitted endpoint |M₀|≤n. Work under a permanent neutral pair or in the old key is irrelevant to a different wrapper. By heights §4 the wrapper is retained once, never supplied. Thus the list projections induce reductions M_j→*M_(j+1). Erasing the old wrapper cannot lose a mark that reaches the other printed child.

## A measure on the actual syntax

A closed zero is a closed subterm with no reduct headed by a lambda at its root. Subterms here must be closed in their own right. An occurrence under a binder which refers to that binder is not closed. For any term Y let b(Y) be the largest size of a set of syntax positions such that

1. all closed zero subtrees containing at least one of the chosen positions are mutually nested, and
2. each of these subtrees Z satisfies Z=βP or Z P=βP.

Containment includes the root itself. Never choose positions inside an excluded zero. There is no requirement that the selected positions themselves be comparable. The empty set is permitted. Position counts use trees without sharing. This is a semantic quantity, not an algorithm proposed for the admission rule. Ignoring condition 2 or testing only a certified subset of the zeros gives weaker upper bounds. For any disjoint family of certified closed zeros, an upper bound is the number of nodes outside the family plus the maximum allowed size inside a single member. One can repeat that calculation recursively.

### Claim

For every reduct Y of u_j, 1≤j<r, and every reduct Z of M_(r−1),

    b(Y) ≥ t_j−1 ≥ j,           b(Z) ≥ t_r−1 ≥ i+r−d−1.

The quantifier is over reductions, not arbitrary beta-equivalent expansions. In particular for every s≥r−1 we have b(M_s)≥i+r−d−1. For a general visible switch of length l replace the last lower bound by h+i+r−l; its t_r−1 conclusion does not need earliest choice.

### Proof

Complete just the old starts in the actual comparison, retaining their application roots. Both S and the horizontal endpoint reach a display of length l+t_j. This uses the same restoration of the guarded old child and the two final discards as in the earlier bound. Each start is a specific whole field application on this one chain. Those applications persist under all further reductions, since their operators are zeros and their surrounding marked positions carry them once. At j<r they lie in the j-th agreed child. At j=r they all lie in the different print, inside the last list and outside the old wrapper. The first l sites, including the r-th, were present on S even before the first payment.

Take any further reduct of the target region of the written endpoint. For the list case perform the steps in the open list and restore the old wrapper in the full term. Form the residual rectangle between this reduction and the path from the same written endpoint to the completed display. At its corner the nested marked field roots remain present. In particular earlier payments never need to be transported *from* a different written layer to the final layer. They were all inside the original S bottom.

Use the fresh-letter argument at the end of stationary.md. Recall the word on the right B body root W. For starts a≥2 the suffix at the marked root is R[l_a] W with strictly increasing br(l_a)>br(W), where l_a is the operator binder word. It stays there on continuation. Insert one fresh letter at a time just before the written firing. Its chosen projected R has that letter directly inside. On the written side all copies of the letter have already been enclosed by R or A after this firing. The letter can never appear directly inside a *new* R, even in the additional rectangle. Hence the marked R and its whole host trace are inherited from a single node at the chosen further reduct, before the final route to the corner. That node gives the corresponding charge by reading the last top-level R with contents heavier than W. Erasing the fresh letter does not change this decoding. Thus there are t_j−1 distinct host positions, or t_r−1 at the exit. Choose one such position for each of the charges. All replays concern the same underlying unlabelled paths. In the list case the inert placeholder has empty trace and contributes no position.

Here is the extra restriction. Decorate disjoint closed zero subterms at the chosen further reduct as separate regions. Beta inside one changes it only to another closed zero in its own class. A redex strictly above a region can copy it, erase it, prefix its root or retain it once. It cannot consume the region as its operator, since the region never becomes a lambda. A binder substitution entering such a region is vacuous. Distinct disjoint regions therefore remain disjoint, even after copying. No word originating inside one can escape into another or into the exterior. These facts apply also to a closed zero at the root of the region being tested. For the open list with a fresh variable they apply in the restored term because a closed zero cannot mention that variable.

Every chosen host must have at least one descendant region containing its target field root whenever the host lies in a closed zero. Two disjoint closed zeros containing chosen hosts would then both meet the same path of nested marked roots, impossible for disjoint subtrees. This proves condition 1, without assuming that arbitrary residuals have injective origins. For condition 2 examine the full displayed path from its outer root to a marked field root inclusive. Within a field Ω k V T the path goes through Ω k V and then into V, never through Ω k. The list is a lambda. Under its binder a, every intermediate subterm down to the wrapper application contains the a of that very wrapper free in the subterm. The pair is a lambda. Below its binder the body refers to that binder until the path enters the chosen closed child. Consequently a closed zero on the path is either a whole displayed field or the prefix Ω k V. The first is beta-equal to P by the unfoldings and the reading definition, including the tail. The second becomes such a field on application to P, since the separate T is a reduct of P. A descendant region has the same beta class as its original closed zero. This proves condition 2 at the chosen further reduct. No normalization of an unfinished list is used.

## A cost on actual vertical steps

For a serialized beta contraction (λx.M) N, let k be the number of bound x occurrences in M at that moment. Let o(N) count nodes of the argument lying outside **all closed zero subterms of N**, counting N itself among the potential subterms. Assign cost

    (k−1)_+ o(N).

All affine or erasing steps cost zero. So does duplicating an entire closed zero, irrespective of how large it is, how many copies result or how much internal computation they still admit. This is an upper bound on the possible increase of b, not an identity.

Take a maximizing set of positions after a beta step. Pull back each surviving syntax constructor to its actual pre-step constructor. Use the operand constructor at a replaced variable, with de Bruijn lifts forgotten. Contracted application, operator lambda and replaced variables are not used as preimages. The distinct preimages obey both branch conditions. A closed zero containing any of them has a residual containing the corresponding post-step site and the same beta class. In particular a closed zero whose own root contracted persists at the whole contractum. Disjoint ones remain disjoint. Only an argument position can have more than one selected descendant. If it lies inside a closed zero in that argument, its different copies are in disjoint closed zeros. At most one can be selected. The other o(N) positions can contribute at most k−1 extra copies apiece when k>0. This proves the claimed one-step bound. The same proof works with only condition 1.

Apply it along the two paths

    x = u₀ → u₁ → … → u_(r−1),
    M₀ → M₁ → … → M_(r−1).

Use the actual B paths and their exterior projections, serialized inside first. With total respective costs X and V it follows that

    X ≥ r−1−n > 0,          V ≥ i+r−1−d−n ≥ r.

Thus in both regions an actual duplicating contraction must copy at least one position outside every closed zero in its argument. Average list cost must exceed one per grid transition. The two paths are related but the inequality does not sum them as if they were disjoint subpaths of a single history.

### A consequence on the submitted B₀ alone

If every selected contraction of B₀ has a closed zero argument at firing (or a binder with no bound uses), this trial cannot minimize. Indeed each B_j and each exterior transition is a restriction of the projection of B₀ over a horizontal prefix. For a written selection, first serialize it. Every residual copy retains a closed zero argument up to internal reduction, since an external substitution into that closed argument is vacuous. If the bound variable was absent, it cannot be introduced by reductions or capture-avoiding substitution. Restriction inside a closed old operand does not change the argument or its binding. Already X must therefore be zero. No assumption of permanence of a once-linear use under later body reduction is made. The same exclusion applies if earlier work makes such an argument a closed zero before the chosen contraction.

The converse is not claimed. A lambda-headed generator or an open substituted term can still have arbitrarily large cost. To finish separation one would have to control these costs along actual matched sites, or obtain a conflicting upper bound for at least one of the two regions for every candidate minimum. Other branches of the problem remain open.

## Checks and boundaries

Pocket.lean uses the previous projected-label transport and verifies the arithmetic of multiplicities, telescoping costs and strict lower bounds under the stated local hypotheses. It does not derive the actual residual geometry or decidability of the semantic measure. The carrier control is tested by deposit.py on a finite exterior with its guest already supplied. The argument for obtaining approvals and the extraction of the matching front are ordinary, conditional on LB v2. No installed self-enumeration was run.
