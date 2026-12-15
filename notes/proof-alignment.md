# Which fixedness proofs can be aligned?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741089264) · [Shift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741220502) · [Two readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741307390) · [Count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741437753) · [Exclusion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741492585) · [Dichotomy](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741536295) · [Second case](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7741652337) · [Review](../reviews/proof-alignment.md)

Use finite untyped λ-terms. Equality throughout means β-conversion alone, except for one explicitly specified congruence used to **restrict the domain**. A zero has no abstraction reduct. Let R be the least λ-theory containing β and identifying all closed zeros. We count **distinct β-classes**, even within a single R-class.

**Results.** There is one particular R-class C with these properties.

* For every n ≥ 1 a single closed operator has exactly n fixed β-classes in C. This even counts all its periodic members there. The selected terms differ by changing one repeated closed zero. Nevertheless there is no way to make the change while keeping a fixedness proof valid on arbitrary zero fillings.
* The operator fixes every constant abstraction outside C. Moreover, **every** closed operator keeping two of the selected terms periodic has infinitely many fixed classes. There is a closed injection into the solutions in this exclusion.
* For **any** closed H taking even one member of C into C, either every constant abstraction is fixed or H² sends the entire closed domain into C. In the second case we give a form for H and an unrestricted count by a tuple of equations. No bound on normalization or on the number of solutions enters this alternative.

Thus the obstruction to alignment is real even for a fixed congruence class with a simple description. It does not exhibit a finite count above one in the second case. [Q001](../research/problem.md) remains open.

## 1. The class

Write Ω = (λd.d d)(λd.d d). Concatenation of words of closed zeros acts from right to left, so (ab)x means a(b x), and the empty word is the identity. Letters are compared modulo β. Use fresh binders for

    Dᵥ = λd y.d d (v y)
    L(v,B) = λx.Dᵥ Dᵥ (B x),                 Sᵥ = L(v,empty).

Here v is a single closed zero and B is a finite word of closed zeros. Put C equal to the R-class of SΩ. These terms are unsolvable with exactly one initial binder. Head evaluation under that binder keeps advancing the state, prepending one v every two steps.

**All of C** consists of the L(v,B). Further,

    L(v,B) = L(w,E)   iff   v = w and vⁱ B = wʲ E as words for some i,j ≥ 0.  (1)

Indeed [the orbit calculation](open-invariants.md#1-two-exact-invariants) gives the meeting of the final states on opening at a fresh x. At an odd head stop only the operator changes. At a common reduct the operator also identifies the two halves up to β. One can continue the join from the first side to a two-half stop with developed letters, using the full developments below. The other side cannot be at an odd stop since the operator there is an abstraction. Comparing the bodies at a fresh y gives v y = w y and hence v = w by cancellation at zero operators. Similarly equality of two words applied to x is literal equality of lengths and of the corresponding letter classes. A nonempty word cannot reduce to x. The converse follows by advancing states.

For the class assertion, any R comparison can be witnessed by reductions ending in terms differing by disjoint replacements of closed zeros. To see this, an internal step in a marked zero is skipped on the other side. It remains a zero. Exterior steps replay, carrying, copying or erasing marks, since no zero can supply a binder. Two successive matches on a common intermediate syntax combine. Where their marked sites nest, use the outer site. The corresponding whole subterm is still a closed zero, since replacing closed zeros preserves closedness and reaching an abstraction, by the same replay in both directions. For transitivity with different middle reducts join these by confluence and replay the further reductions. This proves the assertion for any finite path of β and contextual replacements. Substitution preserves the closed generators.

Advance the SΩ side to λx.DΩ DΩ (Ωʲ x). Such stages are cofinal. A complete parallel development followed by the pending state contraction gives the next stage. For general L(v,B) also develop the letters, retaining the same classes. Each round extends a full development. By [the parallel triangle argument](finite-without-return.md#cofinal-finite-forests) these rounds overtake any finite competing path. The same procedure works below the outer binder. At the indicated SΩ stage the only closed zero sites are the literal Ω occurrences. In particular DΩ DΩ reaches a binder, and a suffix ending in x is open in x. After changes the resulting expression has two possibly different halves. Use

    Dₐ Dᵦ t →² Dᵦ Dᵦ (a t).                                                  (2)

This yields L(v,B). Conversely unfold enough times to obtain the length of B, then replace the Ω letters, including both halves. It would be insufficient to edit just the original spelling before unfolding.

## 2. A hit that forces all solutions into C

Suppose H is closed and H s₀ belongs to C for one s₀ in C. Use a representative L(v,B) for s₀.

1. Either H fixes every constant abstraction λx.c with c closed,
2. or openly in s, for some fixed number of letters, we have

       H s = λx.D_{a(s)} D_{b(s)} (E(s) x),                               (3)

   where a,b and each position of the possibly empty word E are closed unary operations. At **every** closed input with weak-head tree λx.⊥ their values are zeros. Here the symbol ⊥ represents lack of a weak head normal form. In (3) use the same syntax for D and words even at inputs where these operations need not output zeros.

Every output of (3) has this one-binder tree, because (2) continues forever without demanding the state. By (2), H sends every input with that tree into C. In particular H² maps every closed term into C. This excludes the first alternative, since constant abstractions are outside C by the persistence of x in every cofinal stage of §1.

**Proof.** Track the original s₀ through a join to a cofinal two-half stage of the target. The stage has developed closed zero letters, possibly with additional prefix letters. Leave each bare mark unopened in the restored syntax. When it supplies the binder in an application absorb that call, saving the argument with its own marks restored. The applied mark is a zero. Skip reductions internal to the marks. Substitute into the saved arguments at exterior steps. Accordingly, restoring a bare mark as s and an applied mark as s U, with U its saved argument, gives a reduct of the original open expression. At the actual filling the saved call reduces to the displayed mark. This is the [application replay](closed-arguments.md#2-one-code-returned-on-a-tuple-of-codes).

A bare mark can cover the entire target, giving the open identity. An applied mark can cover the body, giving λx.s U and hence the first alternative too. All other surviving marks lie **within closed letters**. Indeed a bare mark cannot be a two-binder half, a variable or a neutral expression with variable head. An applied mark has at its root an application whose operator reaches an abstraction, at either head stop of the state machine. It cannot be a letter applied to a suffix, since there the operator is a zero. It cannot be the two halves applied to each other since this exposes a binder. The remaining positions follow by inspection of d d (v y) and the path down to x.

We need the restored letters to depend only on s. A saved argument could still mention a local variable absent from its actual endpoint. The following erasure detail handles this. For the chosen s₀ = L(v,B), whenever an expression U(s₀) reduces to a term missing a free local name c, U(s) can also reduce to a term missing c. Use induction on the size of the actual endpoint. Replay with marks. The only possible remaining c comes from an argument saved inside an applied mark. In every reduct of L(v,B) T a reduct of T remains a **proper subterm**, by the final-state calculation in §1 since all letters are zeros. This also holds after any steps taken under the first binder before applying it, by substitution. Thus each saved argument at s₀ has a strictly smaller c-free endpoint. Use induction on it. Bound names are chosen apart from c. This removes c, and erasing finitely many names together follows by confluence. Apply the detail within each closed letter, taking account of the surrounding binders as local names.

The restored expression now has form (3). Its letter operations give zeros at s₀. All unsolvables with one leading binder agree on finite weak-head views in context. For a direct check, a demand exposes the first binder, and after opening it or applying it the remaining head calculation diverges. The divergence persists under substitution since the open body never reaches a variable head or a binder. All successful observations therefore transfer by replacing the demanded first binder at each copy, leaving undemanded occurrences alone. Hence the letter operations remain zero at every such input, as claimed.

**Counting in case 2.** Put k = 1 + length(E). Represent the output by the tuple of letters

    t(s) = (b(s), a(s), E₁(s),…,Eₖ₋₁(s)).

Write Lₖ for L applied to the first letter and the remaining k letters as a word. Then in β the entire fixed set corresponds bijectively to closed tuples z with z = t(Lₖ(z)), component by component. The shape Lₖ always has the one-binder tree, even with arbitrary initial letters, so each solution tuple consists of zeros. Equation (2) gives the two inverse maps directly. At fixed k the representation is injective for zero letters also by (1). No effective recognition of zeros is needed. The same correspondence respects the periodic actions, by iterating the two compositions.

If H has finite fixed count and merely has some **periodic** point in C, apply the dichotomy to a returning power of H. The first alternative there would give H-periodic constant abstractions with differing finite views, impossible by [the finite-count observation theorem](pointed-tests.md). The second puts every H-fixed point in C. There is at least one by ordinary self-application, so H itself now has a hit and must be in the second case.

## 3. Exact counts inside C

Take any closed A and B with zero outputs on every closed input. Put

    F s = λx.s (A(s) (B(s) x)).

This is in the first alternative. All constant abstractions are fixed. On C the entire periodic part consists exactly of the fixed terms

    Sᵥ     for     v = A(Sᵥ) = B(Sᵥ).                                    (4)

Indeed F appends two letters to the prefix in L(v,E). A return after r > 0 steps gives vⁱ E = vʲ E N by (1), with N the 2r successive appended letters in order. Lengths force i = j+2r. Thus v²ʳ E = E N. The first letter of E, if present, must be v. Cancel that letter and continue. All letters in E and N are v. Remove the prefix by (1). Conversely (4) gives a fixed point by two updates. This counts all representatives in the class.

Use Church pairs ⟨a,b⟩ = λp.p a b. Take a **fixed** closed K at which one can test any computably enumerable (c.e.) β-saturated set of closed terms by equality, as in [the exceptional parameter construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716259361). More explicitly, use [A105](joint-images.md) to express membership as equality of two closed functions at the argument. Use one classifier with the single block of arguments whose two projections agree, on the pair of outputs. Take K to be its value on the pair of identities. For a set P write E for the resulting term with E s = K exactly on P.

Define, for each closed normal tag t,

    W = λw v.Ω ⟨S_{w w v},K⟩
    Vₜ = W W (Ω t)                   Xₜ = S_{Vₜ}
    A(s) = Ω ⟨s,K⟩                   B(s) = Ω ⟨s,E s⟩.

In W use the literal S template with w w v open. We have Vₜ = A(Xₜ), a zero. Choose P to consist of the β-classes of n terms Xₜ with distinct normal tags, or any c.e. selection of these classes. Choose P after K. Both A and B have zero outputs. By cancellation at Ω and the pair projections, (4) gives **exactly** P. Distinctness is proved in §4.

**Alignment test.** A common proof of F(T(z)) = T(z) at a free name z would work at every filling. Here the two selected answers for n = 2 use a single repeated zero parameter in the S template. No such proof exists even after replacing them by arbitrary convertible representatives at two closed zero fillings. In fact suppose T takes two zeros to distinct selected classes and takes **every** closed zero to a fixed point. All its zero values belong to C by congruence and hence to our finite P. Prepare a term Z which waits for a β equality of T Z with any listed answer, then returns a zero whose image disagrees with that answer, choosing between the two given inputs. Such a [wait on its own syntax](equivariant-numberings.md#1-setting) is a zero whether or not it succeeds. Thus it must succeed, a contradiction. The argument also rules out a chain of such changes beginning at either answer. At every link zero fillings stay in C. Even an infinite c.e. selection works by searching for a certified matching tag and comparing it syntactically with the two known normal tags, using §4 for uniqueness. This is a failure to align **fixedness proofs**, although the answers themselves already agree modulo a single type of inert edit.

## 4. Why the selected terms cannot give an unrestricted finite example

Here K can be arbitrary in the definition of Xₜ. Suppose a closed observer U reaches two different Xₜ on starts of complete backward histories for the same closed G. A history is Y₀,Y₁,… with G Yⱼ₊₁ = Yⱼ. We require U Y₀ = Xₜ and U Y′₀ = Xᵤ for distinct normal tags t,u. This includes different periodic points with the identity observer. Then a closed term injects all closed β-classes into the fixed points of G.

### Checkpoints

For a fixed normal t use these finite trees, allowing arbitrary **closed** K fields independently. The letters a,b and entries of the list E in a cell come recursively from the grammar for V.

    Cell(a,b,E) = λx.Dₐ Dᵦ (E x)
    Wₚ(K) = λw v.Ω ⟨λx.D_{w w v} D_{w w v} ((w w v)ᵖ x),K⟩
    V ::= Wₚ(K) W_q(K′) (Ω t)   |   Ω ⟨Cell(a,b,E),K⟩,        p,q ≥ 0.

Every V is a zero. From any reduct of Xₜ one can reach a Cell in this grammar. A full development extends to a new such tree. For a cell, develop the children and use (2) to put the developed left letter first in the new list. In a Wₚ, after the full round finish the pending state contraction, giving Wₚ₊₁ with its K developed. In the first V alternative the root of the left application also contracts. Finish the state contractions in the substituted copies and the pending v binder. This gives the second alternative with repeated child W_q₊₁(K′′) W_q₊₁(K′′) (Ω t), where K′′ is developed K′. The prefix length is p+1. At Ω there is only a self-step. Develop the other payloads independently. Thus the full development argument in §1 applies. Arbitrary endpoints need not have these shapes before continuation.

**Disjointness.** No V terms of different tags convert, even with different wildcard fields. Suppose otherwise and take a smallest common reduct in node count. In the pending alternative, factor to a finite weak head stop followed by reductions of the two children as in [the orbit proof](open-invariants.md#1-two-exact-invariants). Before consuming the last argument a reduct retains Ω t there, with an operator reaching a binder. After consuming it we have the exposed alternative, with a pair as last argument. These cases cannot meet. Two pending readings force identical normal tags. For two exposed readings the two cells have a common reduct inside the pair.

In every cell reduct, under its outer binder and before its last argument, the operator consists of two halves applied to each other, possibly within a finite stack of pending binders

    R′ ::= Dₐ′ Dᵦ′   |   λy.R′ (E′ y).

Here a′, b′ and the letters in E′ are reducts of V entries, with E′ nonempty. The grammar follows by contracting inside entries, creating a pending layer at a self-application and concatenating words when consuming a pending layer. No letter supplies a binder. Descend through corresponding pending binders of the common reduct. At the two halves the positions of the zero operators in the bodies match. We obtain a strictly smaller common reduct of V entries of the two tags, impossible. The same descent in any common cell reduct now proves disjointness of the cells and in particular Xₜ ≠ Xᵤ.

### Two edits

Use the [bare call family](changing-arguments.md#2-a-whole-recursive-call-with-normal-halves). Choose normal Q with Q I reducing to G, with I the identity. One can guard each abstraction in G by a variable applied to that abstraction and then abstract the variable. Put

    L = λd q a v w b.q I
    Pᵣ = λx.x L Q r (x x)            Uᵣ = Pᵣ Pᵣ.

Here L denotes the control only. Tags r are arbitrary closed terms. We have

    Pᵣ Pₛ → Pₛ L Q r Uₛ →* G Uₛ.

After the first step the remaining path still works with an arbitrary replacement for Uₛ. Thus each Uᵣ is fixed by G.

At a marked call Pᵣ Pₛ of generation j read the entire call instead as Yⱼ. When its root contracts, mark the one new call Uₛ with generation j+1. The displayed calculation justifies the reading since G Yⱼ₊₁ = Yⱼ. Reductions elsewhere replay by substitution, copying or erasing whole marks, and steps strictly within the halves only change the tags. A whole uncontracted mark cannot supply a binder to an exterior step. This is the [local edit criterion of A151](regular-separation.md#4-quantitative-consequence-and-a-local-version) with histories in place of fixed exits.

If Uᵣ = Uₛ at inequivalent labels, track their two initial marks independently to a join, then apply the common observer. The two groups of surviving marks have no coincident sites since the respective tags are reducts of the original labels. They can nest, but only inside a tag. Read the first group as its history. The resulting expression converts to Xₜ. In it retain the second marks except those inside a replaced mark. If a second mark encloses a change, its tag may now be different, but the displayed replay works for **any** two tags. Reading these remaining marks as the second history therefore gives the simultaneous change on the maximal sites of the two groups. This same expression results in the opposite order.

Before that second change we can advance to a checkpoint for Xₜ, tracking the remaining marks. Indeed join with Xₜ and continue by cofinality. In a checkpoint every whole Pᵣ Pₛ lies inside a wildcard K. The only possible root redexes elsewhere have operator Ω's half, a two-binder D or a two-binder W. The tag t itself is normal. Pair constructors and the outer binder of a cell never supply such a redex. Thus editing any surviving marks still gives a checkpoint of tag t. In the reverse order the common simultaneous result converts to a checkpoint of tag u. This contradicts disjointness.

Consequently r ↦ Uᵣ is the claimed closed injection. In particular no computable β-invariant classifier total on the promised G-fixed inputs can distinguish two of its values. Precomposition would give a total classifier of all closed terms, constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

## 5. What changes at a bound variable?

Instead of changing a closed zero, allow a change in an argument of Ω that contains a bound name. Put

    Dᵢ = λd y.d d (Ωⁱ y),     Tᵢ = λx.Dᵢ Dᵢ x,       P x = Ω² x
    H s = λx.s (P x).

In this section i is a positive exponent. Both T₁ and T₂ are fixed. Their exterior head computations agree step for step, but the two sides of the fixedness comparison have to advance by a net 2/i state updates. These two terms are distinct even modulo R. Indeed a cofinal comparison for T₁ permits only the closed edits of §1. Comparing its resulting two halves to T₂ would require v y = Ω(Ω y) at a free y, impossible by zero cancellation. The second occurrence of Ω along the path to y is a real change.

They differ syntactically only within arguments of Ω. Yet **no open fixedness proof** can interpolate them even after changing representatives, subject to the following requirement. For an open expression T(z), all occurrences of z must be within arguments of literal Ω. These arguments may refer to local variables. For instance using Ω (z y) in the two halves gives the required two values by choosing z = I and z = Ω. The question is whether one can also have H(T(z)) = T(z) openly.

Suppose T(a) = T₁ and T(b) = T₂. Take a fresh x. In a reduction from T(a) x to a cofinal two-half stage for T₁ x, track the outermost indicated Ω applications. They can never supply binders. Skip their internal reductions and restore the arguments with z free, propagating substitution in the restored forms. At the endpoint every surviving mark lies inside the state expressions Ω y or Ωʳ x. The whole state machine and its operator cannot be such an application. Thus T(z) x openly reduces to

    D D′ B,       D = λd y.d d U(z,x,d,y),       D′ = λd y.d d U′(z,x,d,y).

Allow all displayed dependencies. The erased argument may have hidden a local name. Advance once to D′ D′ C with C = U(z,x,D′,B). Write gₓ(w) = U′(z,x,D′,w).

At either specialization, with i = 1 or 2, this new state is convertible to Tᵢ x. Continue a join to a literal two-half stage. The operator there is an application, excluding an odd head stop. Comparison of the halves gives D′ = Dᵢ at this specialization. Consequently gₓ(w) = Ωⁱ w openly in w there. Comparison of the final arguments gives Ωⁱᵖ C = Ωⁱʳ x for some p,r ≥ 0 at the specialization, whence C = Ωˡ x for some l ≥ 0 by cancellation. These statements are open in x, so also apply with x replaced by P x.

Now a single open proof at T(z) would give one join of the new state at x and at P x. At any finite head stop the final argument is the initial state argument updated a finite number of times. This holds even for arbitrary open U′. Pending first steps do not change that argument. Factor each path of this join once, getting counts n,m. Under the two specializations the resulting equality of last arguments gives

    i n + l = i m + l + 2.

The same n,m cannot work at i = 1 and 2. This obstruction uses the protected occurrences of z. With an unrestricted parameter a family λx.z (T₁ x) (T₂ x) is openly fixed and selects both answers at the two projections.

## 6. Boundary

The first case of §2 can impose two simultaneous tests on one hidden letter via the word return. It leaves infinitely many fixed classes outside C. In the second case all solutions are in C but each letter in the fixed-length representation has its own output equation. Treating two of those coordinates as the same unknown would reintroduce an extra equation. The selected answers of §3 cannot realize this second case at finite count by §4.

**Next question.** Can the operation z ↦ t(Lₖ(z)) in §2 have a nontrivial finite fixed set when t is closed on each coordinate and sends the one-binder unsolvables to tuples of zeros? A positive example would settle the corresponding unrestricted count by composition. A negative answer would exclude finite counts above one for all operators with even one periodic member in C. Nothing proved here puts an arbitrary finite example in C.
