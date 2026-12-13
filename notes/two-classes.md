# Two fixed classes and a recursive return

13 December 2026 · TLCA-25-two-classes · [issue 70](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/70) · base 1bec0f9c7762a91eb66ac4839de8c3faca81bef7

**Result.** A closed classifier and a closed retraction can satisfy both laws of [C016](../research/claims/C016.md), identify the whole diagonal, identify the selected transposition, and keep those two values distinct. The design below even keeps the **exact** C016 kernel on a closed encoding of *all* data pairs. It fails the upper bound. The enlarged range has a separate fixed class for each closed β-class, outside that encoding. Changing just the second coordinate of this return cannot retract onto the data alone.

The obstruction uses a particular recursive implementation. It does not rule out another retraction or settle [Q001](../research/questions/Q001.md). All terms are finite. Variables in templates are bound by abstraction with capture avoided. Except inside templates and reduction proofs, inputs are arbitrary closed terms. Equality between terms below means β-conversion. No extensional rule is used.

## 1. What can be weakened

Write ⟨a,b⟩ for λs.s a b with fresh s. Write p = (a,b) for an ordered pair of closed classes and p⁎ = (b,a). Let eᵢ be the closed normal form λx.x(x(…x)) with i+1 occurrences of x. In particular e₀ = I, e₁ = λx.x x. Write E for the [C016 relation](../formal/FrontierResearch/SwapLabels.lean) at n = 1. The diagonal is one block and (e₀,e₁), (e₁,e₀) make another. All remaining blocks are singletons.

Use L = λx z.z x and T(a,b) = W W a b with W = λu a b z.z (u u b a). We use [slot recovery](../formal/FrontierResearch/Slots.lean) and L T(a,b) = T(b,a). For a label c(p) given by a closed combinator on ⟨a,b⟩, put Z(p) = T(c(p),c(p⁎)). Suppose R maps every closed input into the set of these Z-values and fixes every Z-value. Then for F X = L(R X),

    F X = X   iff   X = Z(p) for some p with c(p) = c(p⁎).               (1)

Indeed L preserves the set, so a solution is in it and R fixes it. On that set use slot recovery for the two directions. In particular F² = R and F³ = F pointwise on all closed inputs.

Thus one needs two distinct symmetric values and coverage of **symmetric values only**. The nonsymmetric fibers can be arbitrary. Even reversal invariance of the label kernel is unnecessary for (1) if both slot equations are proved. For a single return equation as in C016, reversal invariance suffices to recover the second. Here we obtain both and additionally prove reversal invariance.

## 2. Returning a pair of states

Use any closed H. For a Church pair t let t† = ⟨π₂ t,π₁ t⟩ using the usual projections. This formula is syntax also on arbitrary inputs. We use t†† = t only for pairs. Write

    V₀(g,t) = T(g t, g t†)
    N(h,g,t) = ⟨h V₀(g,t), h T(g t†,g t)⟩
    Dₕ = λr t.r r (N(h,r r,t))
    dₕ = Dₕ Dₕ,       qₕ(t) = N(h,dₕ,t),       Yₕ(a,b) = V₀(dₕ,⟨a,b⟩).

In the formula for Dₕ, substitute the supplied term h into the template. There is no recursive definition of syntax. Suppress the subscript H when fixed. By two head contractions d t →* d(q t). For t = ⟨a,b⟩ we have

    L Y(a,b) = Y(b,a),      q t = ⟨H Y(a,b), H Y(b,a)⟩,
    q(t†) = (q t)†,        q(q t) = q t.                                  (2)

The last equation follows by returning once in both slots, using the preceding equation for the second. In particular Y(a,b) = Y(H Y(a,b),H Y(b,a)).

Take any closed G satisfying

    G Y(a,b) = H Y(b,a)   for all closed a,b.                              (3)

Define R X = Y(H X,G X). It maps into the displayed Y-range and fixes **every** Y-value by (2) and (3). Thus it is a retraction onto that range. For G X = H(L X), (3) is immediate. That first attempt commutes with L on all T-values. [A016](../research/approaches/A016.md) already rules out a finite count above one there. Section 5 will make (3) hold just where needed and break this commutation.

## 3. The exact kernel

For the remainder suppose H satisfies the following condition, called [Reads](../formal/FrontierResearch/TwoClasses/Return.lean). At **each specified** common reduct of H T(a,b) and H T(c,d), the first slots a,c have a common reduct of strictly fewer syntax nodes. A variable, application and abstraction each contribute one node. The condition is stronger than injectivity in one coordinate.

**Theorem.** For any two Church pairs t,u,

    d t = d u    iff    t = u  or  t = q u  or  q t = u.                 (4)

The same criterion holds for equality of the Y-values represented by t,u. In particular reversing both pairs preserves this relation.

**Proof.** The right side suffices by the two head steps. For necessity, take a common reduct M. By [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean) each reduction can be taken as a head prefix followed by reductions in the arguments and head abstraction body. After any number k of complete two-step returns and possibly the first step of another, the expression is an application with last argument qᵏ t. The suffix keeps that position. Thus no d t has an abstraction reduct. The same description holds on the other side with l returns.

If one of k,l is zero, the common last argument gives one of the three alternatives by (2). If both are positive, the last argument is a common reduct of q v and q w, where v and w are the respective penultimate states. The first component of this Church pair gives a smaller common reduct of H V₀(d,v) and H V₀(d,w). The head variable under its binder cannot consume either argument. Removing the lift of a closed component leaves its size unchanged. Now Reads yields a still smaller common reduct of d v and d w. This is a common reduct of **the original** d t and d u by their head returns. Induct on the size of M. No size estimate for joining a path of conversions is used.

For the Y-values, recover the first slot in one direction. For the converse, (2) carries every alternative to the reversed states. Apply (4) to both slots. This proves the assertions. See [the kernel proof](../formal/FrontierResearch/TwoClasses/Return.lean) and [the range proof](../formal/FrontierResearch/TwoClasses/Range.lean).

**Consequences.** Each class of pairs for (4) has at most two members modulo componentwise β. Indeed q is constant on that class by (2) and (4). Any two members other than that common q-value must coincide by (4). Also

    L Y(a,b) = Y(a,b)   iff   a = b.                                      (5)

If t is related to t† and t = q(t†), then t† = q t by reversal. Idempotence gives q t = t and hence t† = t. The opposite orientation is identical. The equality case uses Church projections. Conversely equal components give a fixed value.

Together (1) applied to the Y-range, (3) and (5) give the full classification

    F X = X   iff   X = Y(a,a) for some closed a.                         (6)

For every H satisfying Reads and G satisfying (3), infinitely many different diagonal pairs survive by the fiber bound. This is an obstruction for the whole design. When H always gives a Church pair, there is a direct embedding

    M ↦ Y(λu v.M, λu v.M)                                                (7)

with fresh u,v. A term starting with two abstractions cannot be a Church pair, by confluence and the variable head of a pair. Thus neither input pair in (7) can be a q-value. Only equality survives in (4), and applying both abstractions to I retrieves M. This embedding will also miss the controlled data in Section 6.

## 4. Two classifiers with different jobs

The first classifier will keep the distinctions in (4). The second will restrict the automatic return to the right inputs.

Use the [Statman and Barendregt partition theorem](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2), Theorem 1.5(i), with the [source conventions of C016](../sources/README.md#an-involution-on-a-range). Take J₀ to be the explicit classifier of Definition 2.3, with **only** the diagonal and the selected transposition enumerated. Its kernel on pairs is exactly E. For example enumerate the diagonal on one doubling chain and alternate the two selected terms on another, repeating a diagonal enumeration on unused chains. More precisely each chain enumerates a whole block, and a diagonal enumeration runs over ⟨M,M⟩ for all closed M up to conversion. [C021](../research/claims/C021.md) also gives the kernel since neighboring entries along a chain are linked. No off-block singleton needs listing.

Use the tags

    A₀(X)   = ⟨⟨X,I⟩, e₂⟩
    A(h,X)  = ⟨⟨h,X⟩, e₂⟩           B(h,X) = ⟨⟨h,X⟩, e₃⟩.

A Church pair never converts to an eᵢ. The head bound variable under its binder has two arguments, whereas eᵢ has at most one. This persists in every reduct. Thus the tags avoid both blocks and A₀(X) is unlisted for every X.

For J₁ take the same two blocks and the following extra two-element blocks, for **every** closed h,a,b,

    { B(h,Yₕ(a,b)), A(h,Yₕ(b,a)) }.                                     (8)

The argument h is a supplied parameter. Writing Yₕ requires no knowledge of J₁. These blocks are uniformly enumerable together with their β-closures. The two tags are disjoint. If two blocks share a tag, projection identifies h and the displayed Y-value. Applying L identifies the other Y-value by (2), so the blocks agree. Neither extra tag is in an original block. This verifies all the disjointness requirements before choosing J₁. The partition theorem now gives J₁ with exactly this enlarged kernel. Its implementation can be arbitrary with that kernel.

## 5. A selective return

Use these finite terms, expanding the pair templates literally.

    S = λs x.⟨J₀ A₀(x), J₁ A(s s,x)⟩,         H = S S,
    G = λx.⟨J₀ A₀(L x), J₁ B(H,x)⟩.

For X = Y_H(a,b), (8) at h = H gives G X = H(L X). This proves (3). Both H and G always give Church pairs. H is injective on all closed classes by the first coordinate and the kernel of J₀.

**Checking Reads.** The first two head steps of H X end at its displayed pair with s s replaced by H. Before that, the last argument remains X. Thus an application endpoint on both sides exposes a common reduct of the two T inputs. An abstraction endpoint on both sides exposes a common reduct of J₀ A₀(X) and J₀ A₀(X′) in the first component. For this last comparison J₀ has two leading binders. Until the first contraction on the head path the applications retain their final arguments. After it the results are abstractions. The two cases cannot meet, even if the suffix reduces under those binders. In the latter case use [C020](../research/claims/C020.md) on the unlisted first tag. Either way we get a smaller common reduct of the tags. Project the first component twice to recover a common reduct of the two T inputs. At each binder the components are closed after undoing the same lift. Finally [the two original slots](../formal/FrontierResearch/TwoClasses/Return.lean) have smaller common reducts by the four shapes of C016, including both pending cases. This proves Reads. There is no condition on comparisons inside J₁. In [Gate.lean](../formal/FrontierResearch/TwoClasses/Gate.lean), `classifierSmaller` handles the last application and `gateReads` implements this argument. Its only extra premise is exclusion of A₀(X) from the list, established in Section 4.

**Failure of global commutation.** At X = T(I,I), we have L X = X but G X ≠ H X. Indeed X is no Y_H(a,b) by slot recovery, since d t never reaches an abstraction. Thus B(H,X) belongs to no block in (8) and cannot have the same image as A(H,X). By (5), R X and L(R X) are distinct. They form a proper two-cycle of F even though X was L-fixed. This check removes the commuting failure of the first attempt. The count is still infinite by (6).

## 6. One combinator on raw pairs

We now present the same range as the range of a pair classifier. It must keep the two prescribed equalities even on the *original* inputs. In particular the diagonal cannot be left free. Write K = λa b.a and K′ = λa b.b. Put

    b(x) = x K K I,     r(x) = x K′ I I,     wᵢ = ⟨eᵢ,eᵢ⟩  (i = 0,1)
    B₀(x,y) = r(x) (b(y) w₀ w₁).
    α(x,y) = ⟨J₀ ⟨π₁ B₀(x,x), π₁ B₀(x,y)⟩,
              J₁ ⟨π₂ B₀(x,x), π₂ B₀(x,y)⟩⟩.
    t(p) = ⟨α(x,y),α(y,x)⟩  for p = (x,y).
    c(p) = d t(p),     C = λs.c(π₁ s,π₂ s).
    U X = d ⟨H X,G X⟩,                  V X = d ⟨G X,H X⟩.

All formulas use closed abstraction. In particular no test of whether x or y is well formed is intended.

**Positive equalities.** For every x the two arguments to each J on (x,x) form a diagonal pair. This gives one common α-value. Direct reduction gives b(e₀) = K, b(e₁) = K′ and r(e₀) = r(e₁) = I. In particular b(e₁) →* K K K I →* K I → λy.I, which is K′ up to renaming binders. For i,j in {0,1}, B₀(eᵢ,eⱼ) = wⱼ and α(eᵢ,eⱼ) = k(eᵢ,eⱼ) where

    k(p) = ⟨J₀ ⟨u,v⟩, J₁ ⟨u,v⟩⟩,     m(p) = ⟨k(p),k(p⁎)⟩   for p = (u,v).

Hence α(e₀,e₁) = α(e₁,e₀), and both c-values agree. Separation of the resulting Z-values needs the kernel below.

**Range.** The forward and reversed α-values can be set independently to any two values of the form ⟨J₀ ⟨a,b⟩, J₁ ⟨c,d⟩⟩. For desired pairs of outputs use

    Pᵢ(D,E) = λz u v.z kᵢ (λw.b(π₁ w) D E),       k₀ = K, k₁ = K′.

Choose x = P₀(⟨a,c⟩,⟨b,d⟩) and y = P₁(⟨b′,d′⟩,⟨a′,c′⟩). Indeed b(x) = K and b(y) = K′. The term r(Pᵢ(D,E)) sends w₀ to D and w₁ to E. Thus B₀(x,x), B₀(x,y), B₀(y,y), B₀(y,x) are exactly the four columns required, in that order. This is a construction on terms and works for arbitrary closed arguments.

Taking the two desired values H X and G X proves the first law for every closed X. In the notation of Section 1, Z(p) = Y(α(p),α(p⁎)). On these values we have

    ⟨H Z(p),G Z(p)⟩ = q(t(p)).

The recursive step and its reversal therefore give U Z(p) = c(p) and V Z(p) = c(p⁎). This proves the second law and its companion. R X = T(U X,V X). The ranges of Z, R and Y coincide. In particular an arbitrary closed input which is not a Church pair has been covered.

**Exact kernel on all inputs.** By (4), c(p) = c(s) exactly when

    t(p) = t(s)  or  t(p) = q(t(s))  or  q(t(p)) = t(s).                (9)

This is reversal invariant. By (5) the entire symmetry test is α(p) = α(p⁎). We do not claim these tests decidable.

**Exact kernel on encoded data.** Use the displayed P₀,P₁ with a = c = u, b = d = v and a′ = c′ = v, b′ = d′ = u. This gives a closed encoding κ(p) with t(κ(p)) = m(p). No m(p) can be a q-value of a pair. If it were, the first projection of each k would be a J₀ output on some A₀(X). Each such tag has a singleton fiber. Thus both ⟨u,v⟩ and ⟨v,u⟩ would be A₀-tags. This forces u = v = e₂, whereas the first coordinate of an A₀-tag is a Church pair. Consequently (9) reduces on these inputs to m(p) = m(s), exactly p E s by J₀ and inclusion of E in the kernel of J₁. This argument counts all data, including terms containing the whole construction.

The two named points Z(e₀,e₀) and Z(e₀,e₁) use the very same m-values. They are distinct by the preceding paragraph and both are fixed by (1). The controlled set

    D = {Y(k(p),k(p⁎)) | p any ordered pair of closed classes}

has exactly these two symmetric classes. It has properly exchanged pairs too, for example p = (e₀,e₂).

**Exhaustive failure.** Equation (6) counts all closed fixed classes up to the kernel (4). None of the fixed classes in (7) is in D. Equality of the starting pairs fails because k(p) is a Church pair. The starting pair in (7) is no q-value and neither is m(p). This excludes both other alternatives in (4). Together with countability of syntax the unrestricted count is exactly ℵ₀. Thus the two return laws and all required positive identifications can coexist with the intended inequalities on an entire copy of the data. Coverage of symmetric values still fails.

## 7. Why changing G cannot restrict the range to D

A stronger statement covers both coordinates. Suppose a closed retraction onto D has the form

    R′ X = Y(M X,N X)

with closed M,N, with H and d kept as above. Then necessarily, on **all** inputs,

    M X = H(R′ X),                 N X = H(L(R′ X)).                     (10)

Indeed (4) and the exclusion of m(p) from the q-values give a cover by two tests on X.

1. ⟨M X,N X⟩ = m(p) for some p.
2. ⟨M X,N X⟩ = q(m(p)) for some p.

Both sets are closed under β and computably enumerable by finite conversion proofs. One must be universal by [Visser's theorem, as stated in Proposition 3.2](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5). Otherwise their nonempty open complements intersect.

If the first test were universal, evaluate at each data value Y(k(p),k(p⁎)). Since R′ fixes it, exact recovery on data gives the very same m(p) up to β. In particular π₁(M X) would retrieve J₀ ⟨u,v⟩ on each such X. These X are T-values. [A022, Section 6](../research/approaches/A022.md#6-the-obstruction) forbids this for the explicit J₀ already at p = (e₀,e₂) and p = (e₀,e₀). This excludes the first test as a universal one.

Consequently the second test holds for every X. For a witness p the input pair is q(m(p)). Its Y-value is Y(k(p),k(p⁎)) by (2), so that value equals R′ X. Reading the two coordinates of q(m(p)) now gives (10).

For M = H, injectivity forces R′ X = X, impossible since Ω cannot reach an abstraction and all data values can. Thus changing G alone cannot work, even without (3). More generally no injective M can work, since (10) would make the idempotent R′ injective and therefore the identity. The proof uses A022 only for the arbitrary-M strengthening. For M = H the first test already fails at the named diagonal point. There the first component would have to be k(e₀,e₀), whereas the first projection of H X is J₀ A₀(X), with A₀(X) outside the diagonal block.

This leaves unrestricted M,N open. Any retraction onto D could itself be composed with H and L as in (10). In particular this argument cannot exclude all retractions onto D.

## 8. Scope and next test

This is a new attempt within the [C016 route](../research/claims/C016.md). Unlike the collapse in [A017](../research/approaches/A017.md), the two named classes stay different. The [recurrent-slot obstruction](../research/approaches/A021.md) concerns the actual slots d t, not the initial coordinates of t. The extra fixed classes here come from an exact kernel calculation, independently of the rotation witnesses in [A025](../research/approaches/A025.md).

The next question is whether a closed M can map every input into {H Y(k(p),k(p⁎))} and satisfy M Y(k(p),k(p⁎)) = H Y(k(p),k(p⁎)) on the data, with a closed N supplying the matching reversed value on every input. This would suffice by (2), and (10) makes it necessary. The construction above supplies no such pair. The original problem remains open.

## 9. Verification and limits

The source calculations and Sections 4 and 7 use ordinary proofs. The two outside inputs are [Statman and Barendregt, pp. 2, 6–7](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) and [Berline, Manzonetto and Salibra, p. 5](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5) for the Visser theorem. Their SHA-256 values matched the [repository source record](../sources/README.md). The latter paper states the result for closed terms.

The five modules in [TwoClasses](../formal/FrontierResearch/TwoClasses/) use the repository's finite, untyped terms and β relation.

| Module | Checked statement and scope |
| --- | --- |
| [Return](../formal/FrontierResearch/TwoClasses/Return.lean) | Head calculations, size descent and (4) for d, assuming Reads. |
| [Range](../formal/FrontierResearch/TwoClasses/Range.lean) | Kernel for Y, (5), (6) and the representative-level equivalence in (7) via `outsideIff`. `act` proves fixedness. `many` supplies the infinite family. For the countable upper bound use [C001](../research/claims/C001.md). |
| [Gate](../formal/FrontierResearch/TwoClasses/Gate.lean) | Reads for H from the unlisted-tag condition Off. The return uses only Links, the positive part of (8) at H. Fixed classes on every closed input and infinitude follow. |
| [Data](../formal/FrontierResearch/TwoClasses/Data.lean) | With the first pair kernel Realizes 1, the second preserving E, Off and Links, the designated points are distinct, exhaustive on D and fixed. The whole family (7) misses D. |
| [Selectors](../formal/FrontierResearch/TwoClasses/Selectors.lean) | `rawAnchors` checks (0,0), (0,1) and (1,0). The (1,1) calculation is ordinary. `fourInputs` covers arbitrary four-column data. `anyInput` realizes H X and G X in order for every X. |

The existence and choice of the enumerators, the full kernel of J₁, the noncommutation test, the assembly of the raw C016 laws from these calculations and the obstruction (10) remain ordinary mathematics. The positive Lean control uses a different constant list and constant second classifier. It checks an actual instance of infinitude without partition premises. The negative control proves an erasing constant does not satisfy Reads. No bounded search or claim of decidability is involved.

Run the targeted build and kernel replay from the repository root with Lean 4.33.1.

```sh
cd formal
export LEAN_NUM_THREADS=1
lake build +FrontierResearch.TwoClasses.Selectors
for unit in Return Range Gate Data Selectors
do
  lake env leanchecker "FrontierResearch.TwoClasses.$unit" || exit 1
done
```

The [issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/70) records separate checks on the original branch. [Integration review](../reviews/A045.md) covers the shared audit and the ordinary assumptions.
