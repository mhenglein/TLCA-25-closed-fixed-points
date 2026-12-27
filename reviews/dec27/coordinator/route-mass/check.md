# Readback, independent checks and a sharp limit of fixed routes

C0, 27 December 2026, #149/8112250040. Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Local only.

## 1. Review and scope

R4 independently passed the ordinary statement of readings.md and gave another proof of §2. Align the application depth of the final surviving calls by adding extra G layers at the shallower sites first. A successful route then needs its first left move after the common cutoff in one of two consecutive positions, different for each entry. Merely making successful paths longer does not suffice, since one word could extend another. The proof in readings.md aligns a common exterior instead.

Clarification to readings.md §5, first comparison. Use just K(t)=Δ Δ Z t there with Δ=λr u v.r r u v and Z closed. In the initial more general wording, rightmost must mean follow right children until the first nonapplication, as in controls.md §3. Requiring only that a binder-skipping route reach z is insufficient to imply the zero hypothesis. The reviewer's example λa.z shows that. The concrete instance, statement and proofs are unchanged. The separate comparison G x=λa.x a is outside the zero hypothesis and only tests using the two-axis identity in isolation.

## 2. What Lean checked

Align.lean imports FrontierResearch.Recurrence, using the actual T, Red, Par and Beta. A Fill assigns terms to occurrences of a placeholder separately, lifting through each surrounding binder. Quiet excludes a lambda and preserves membership under any parallel step. Theorems Fill.back, Fill.forth and align prove projection and replay through beta on the two sides, and alignment of a finite family after independent reduction prefixes. No synchronization of reductions in the copies is assumed.

Hit is the exact binder-skipping, fixed-word predicate. The proof of pulseOfExpansion permits an arbitrary final left expression and any prefix of the right lambda body before the x x argument. Given actual unrollings with a z-free G, the suffix has a unique possible pair of positions for the first left move. The theorem suppress proves the joint statement from potentially different cut reducts of one open expression. Theorem spread proves recombination at all copied positions, quantified before the route. Runs b l d is the iterated product Fin b × ... × Fin b × Fin l. A list of at most l+d indices must contain every successful index, so the estimate counts multiplicity of the indexed terms.

RouteTest.count assumes two precisely stated inputs. Blocks says a finite family of passive terms reaches fillings of open reducts of a common term, with each surviving site admitting arbitrary even unrollings in the sense of Pulse. Readings gives, for each n≥p, a common exterior, b convertible fillings by reduction-closed nonlambda sets, and a single owner and bounded age per position. In the application use E n=G^n z, Y the reducts of mixed R with labels open only in z, and one placeholder per outermost mark. Use reducts of the stated power or call at the corresponding placeholder. The age calculation, finding the exterior in the collision, and supplying the unrollings of the specific R remain ordinary proofs in readings.md §§1–3. Lean checks the finite bound from these interfaces including arbitrary convertible starting expressions. The sharper disjoint case and route probabilities remain ordinary. No complete formal proof of the collision theorem or of TLCA 25 is claimed.

## 3. A zero operator for which every fixed route law fails

This is a new adverse control, separate from the independently reviewed comparisons. Put

    Δ = λr u v.r r u v,     B(t) = Δ Δ t Z,     F = λz.B(z),

where Z is a closed zero. It can hold the earlier stream behind Ω, as Z=Ω Stream. This reverses the data and input slots of the illustrative driver in controls.md §4. Use the same inductive syntax

    M ::= Δ Δ | λu.L(u)
    L(t) ::= M t | λv.L(t) v,

with v fresh. Every reduct of B(t) is L(t') Z' for t →* t', Z →* Z'. This follows by the same root checks as before. In particular every L contains the datum once, every M is closed, and L(t') is able to reach a lambda. Thus B(t) is root-active. For n≥1, the literal F^n z has a reduct B^n(z), and the unique z in any further reduct is inside the nesting of the indicated data positions.

Start in any cone of any such power, even at a beta-convertible expression. Join to that nesting and work in its outer L. Under all current wrappers, at the innermost M t' one can reach a lambda wrapper λv.L'(t') v by forward steps. For M=Δ Δ take two steps. For M=λu.L(u) supply t' and either there is a new wrapper or continue with a strictly smaller M. Repeat within the new wrapper. Do not remove the wrappers already produced. There are arbitrarily many choices of wrapper count a with the data entered by the word L^(a+1) R, including the first L at the outer application to Z'. The lambda binders are skipped. These prefixes for different a are disjoint. Since no other z is available, the infimum success probability is zero for every route law in every cone at each n≥1.

Nevertheless the full closed quotient injects into Fix(F). Take A_s=λd x.B(x s x), V_s=A_s s A_s. It unfolds in two steps to B(V_s). A half can reduce only to a double lambda with body L(x s' x) Z', s →* s', Z →* Z'. All reducts of V_s belong to the inductive grammar

    A' a A''                   with a a reduct of s and two reduced halves
    (λx.L(x a x) Z') A''       under the same conditions
    L(V') Z'                   with V' another member.

A reduction in any displayed part preserves this grammar, and the second firing inserts A'' a A'' at the datum. The last production can contract only within the indicated driver law or its operands. The first two productions have a lambda on the right, the third has an application there since Z is a closed zero. To recover the datum from L(t'), strip exactly the lambda wrappers, moving to the operator in each body, then take the argument of the resulting application. Thus in the last production descend to the strictly smaller V'. In either first production read the body of the final half in the same way, obtaining x a' x and hence a reduct of s. A common reduct forces convertible s. The cone test really can be silent on an operator with a uniform injection.

An observer seeing lambdas can instead find z exactly after unfolding to B^n(z). At the layer choose left. Whenever a lambda is encountered, enter its body and move left once. At the resulting nonlambda application M t' choose right. Repeat at the next layer. No inspection of a sibling is needed. This motivates testing observers with information about the visited constructors.

## 4. Replay

From this private directory on the base above use

    nice -n 16 python3.12 -B ../../lean-slot.py < Align.lean

The helper checks the formal tree and runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal. Lean 4.33.1. No build. Earlier elaboration failures and signature queries retained. The final declaration audit is in Align-7.log and its fresh replay. Standard axioms only. No randomness. Readings and further-input hashes recorded separately. No edits to the repository or to the independent review.
