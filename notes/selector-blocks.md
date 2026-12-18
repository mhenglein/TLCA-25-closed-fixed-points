# How many argument positions must survive?

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856244516) · [Selectors](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856414012) · [Copies](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856465853) · [Four waits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856617638) · [Stronger bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856658166) · [Review and checks](../reviews/selector-blocks.md)

All terms are finite, untyped and closed unless a free variable is specified. Equality is pure β. The tests include divergent inputs.

Let D have m ≥ 1 arguments and suppose D(x,…,x) = F x for every closed x. Fix two different solutions s,b of F. For each subset T of positions try b there and s everywhere else. Write τ for the least size of a set meeting **every** T giving b. Then for each n ≥ 1, **some reduct of Fⁿ x has at least τⁿ independently persistent occurrences of the free x**. After giving these sites separate fresh names no further reduction can eliminate any of the names. This counts actual uses of the input, excluding copies printed by constants. The two operators need not agree at a free variable.

There is a stronger one-step test involving solutions of rows with some arguments fixed. For example, if F x admits at most one such persistent site, every D has a **single position j** with the following property, simultaneously for all solutions s. Fix j at s. Fix any further positions at s and feed a common variable to all remaining positions. The resulting unary operation has exactly one periodic class, s. In contrast, for a literal three-argument majority law on all closed arguments, even when returning F of the repeated value, the number of persistent sites on the literal diagonal is unbounded at the first step.

The main tool is a strengthening of the [two adjacent tests](selector-comparisons.md#1-generated-relations). We allow one additional argument to move **backwards**. Section 6 explains why this matters for a smallest hypothetical finite count above one. We do not know how to force such a D from finite exhaustion, or how to turn arbitrary persistent copies into new solutions. [TLCA 25](../research/problem.md) remains **open**. These are ordinary proofs.

## 1. Four waiting programs

**Lemma.** For p ≠ s there is a closed t for which no program C satisfies

    C(p,t,s) = p,              C(t,s,t) = s.                              (1)

Equivalently the least reflexive application-compatible relation containing p → t, t → s and s → t omits p → s. Indeed one step of the generated relation is just an application of a common program to the sources and targets, by abstraction and pointwise application.

Suppose otherwise. Use [waiting programs](binder-return.md#a-waiting-program-with-a-specified-failure-path) t,v,u,w searching jointly for programs T,V,U,W satisfying (1) at these four pins respectively. A finite certificate gives both β proofs for each. Every such search here uses numerical self-reference to let each wait know the original finite texts, including its own. On a hit prescribe the following closed answers using those texts without expanding them.

Use Church pairs with projections z₁,z₂. For i in {X,Z} put

    H_X(z) = U(z₁,u,s),                   H_Z(z) = U(z₁,s,u),
    K_i(z) = W(p,z₂,H_i(z)),
    B_X(z) = V(K_X(z),s,v),               B_Z(z) = V(K_Z(z),v,s).

With the same fixed point combinator Y use

    X = Y(λz.⟨T(p,H_X(z),B_X(z)), B_X(z)⟩),
    Z = Y(λz.⟨T(t,H_Z(z),B_Z(z)), B_Z(z)⟩).

The four replies are

    t = H_X(X),       v = K_X(X),       u = Z₁,       w = Z₂.             (2)

The joint search succeeds by assumption. Unfold X. First B_X(X) = V(v,s,v) = s, so X₂ = s. Then X₁ = T(p,t,s) = p. Thus t = U(p,u,s) = p.

Independently H_Z(Z) = U(u,s,u) = s and K_Z(Z) = W(p,w,s) = p. This gives Z₂ = V(p,v,s) = p. Now Z₁ = T(t,s,p) = s since t = p. Thus u = s and w = p. Finally v = W(p,s,p) = s since w = p.

Substitute u = s, v = s and t = p in the **parameters** of the two abstractions. Their bodies now agree with z still free. Hence X = Z and p = s, a contradiction. No extensionality principle occurs. A single fresh wait searching for (1) and replying with the failing pin just obtained gives a failing **zero**, a term without an abstraction reduct.

The asymmetry matters. Adding t → p as well would require excluding

    C(p,t,s,t) = p,            C(t,s,t,p) = s.

In the calculation above the two applications of U would need fourth inputs u and p. They differ at the required final value u = s. Using z₂ instead needs X₂ = u and Z₂ = p before those triggers are available. We have no such extension here.

One other failed shortcut is to demand j = C(p,s,s,p) at the tested pin j. Together with the two four-place tests this would express each of p,s,j as C applied to four members of the same triple. Equal infinite unlabelled unfoldings of this equation system would not give β equality. In fact take p,s,j to be the first, second, third ternary Church projections and

    C = λx y z w.x (y p j p) p s.

Then C(p,j,s,j) = p, C(j,s,j,p) = s and C(p,s,s,p) = j by direct projection, with all three values distinct. This only refutes that single reply.

## 2. A common reading of two programs

Write [m] = {1,…,m}. For s fixed by F and T ⊆ [m] define

    R(x) = D(x on T, s elsewhere).

Include T in a family H if for **some** s and some closed h,y we have

    h(s) = s,            h(R(y)) = y,              y ≠ s.                (3)

The empty set cannot occur. A second periodic point of R suffices, by using the preceding power of R for h. When F has at least two solutions, [m] occurs. Use size zero for a least hitting set of an empty family.

**Theorem.** Some reduct of F x has at least as many independently persistent occurrences of x as the least size of a set meeting every member of H.

For each T in the finite family hardcode one choice of witnesses in (3) and a failing pin for y,s from §1. These choices can be nonuniform. Use one wait r searching for any of the chosen rows and any M with proofs of

    M(x,r,s) = R(x),           M(r,s,r) = s                              (4)

with x free. On a hit reply at r with the designated failing pin. Then C(a,b,c) = h(M(a,b,c)) passes (1) for y,s, impossible. So r is a permanent zero, with cofinal stages containing no proper closed zero.

Take a common reduct of F r and D(r,…,r). Track just the supplied wait in F and the supplied slots of D, keeping their origins separate. As in [combining two moves](selector-comparisons.md#2-combining-two-moves-at-waits), an exterior step can move, copy or erase a mark. The closed zero cannot supply a binder. At the join advance outermost surviving marks to clean stages, tracking both sides. Strict nesting across histories is now impossible since the inner mark would be a proper closed zero. Two coincident marks occupy just one position. Waits in unmarked constants require no special treatment.

Record the D indices of the shared positions. They hit every T. Otherwise replace the marked positions as follows and abstract the resulting term in x,y,z to obtain M.

| Position | Replacement |
| --- | --- |
| D slot in T | x |
| D alone, other slot | z |
| F alone | y |
| shared | s |

At (x,r,s) replay the D path, omitting steps internal to its marks. Marks only of F are restored by reducing r to their displayed reducts. This gives R(x). At (r,s,r) replay the F path with s everywhere, restoring all D-only marks. This gives F s = s. The resulting (4) is impossible.

**Persistence.** Lift the F path to a reduction of F x by replacing its surviving marks by x and ignoring steps inside them. Give these sites distinct fresh names. Call a site optional if some further reduction loses its name. One reduction loses **all** optional names by confluence, since a lost name cannot reappear. The other names survive every further reduction independently. Identifying free names changes no redex, so this continuation can be performed before or after identifying them. Specialize back to the displayed reducts of r. Each exterior step transports both histories. A copy of a shared site keeps its D index, and a one-sided mark cannot acquire a mark of the other history. Indeed all those marks occupy disjoint or identical positions and substitutions exterior to them preserve this property. Interior reductions of D-only marks simply advance their reducts. Thus the surviving shared indices still hit every T, with at most one index per persistent **original** site. Later multiplicities need no bound. This proves the theorem.

In particular a hitting set J of size at most the supremum of the numbers of persistent sites can be chosen once. With any fixed s on J the entire row on the complement has s as unique periodic point, and the same holds on any subset of that complement with the other positions fixed at s. More strongly h ∘ R has only s fixed for every h fixing s. It also has no other periodic point, by absorbing the remaining iterates into h. This last statement concerns a common argument throughout the remaining positions.

## 3. A uniform alignment when copying is bounded

Suppose the maximum K of independently persistent sites of x in reducts of F x is finite. If K = 0, split and erase the optional sites as above to see that F is constant. Otherwise there is a K-ary G with G(x,…,x) = F x openly. For **each** D as above there is a single assignment σ from [K] to {0} ∪ [m] such that for **every** closed t some closed L satisfies the open equations

    L(X; t,…,t) = G(X),
    L((Y_{σ(i)})ᵢ; Y) = D(Y),                   Y₀ = t.                 (5)

Here X,Y are lists of distinct variables. L can depend on t. A zero index means no match.

Choose a reduct attaining K. Give the K sites separate names and fill all optional sites with I. This gives G by abstraction. The diagonal equation follows by erasing the optional sites simultaneously. Each of the K names remains necessary by confluence with this erasing reduction. Also in **any** reduct of G(X) at most K sites can be independently persistent in total. To see this, the branch after erasure with the K names identified comes from F x. Join the arbitrary reduct to the erasure branch with the K names free. If it had more than K independently persistent sites, each would have at least one independently persistent descendant at the join, by simultaneous optional erasure. Distinct surviving origins remain disjoint. Identifying the K names would give too many sites in a reduct of F x.

If every assignment fails at some t, choose one such pin for each of the finitely many assignments. A wait r searches for (5) at r for any assignment and replies with that assignment's failing pin. Thus r is permanent. Join G(r,…,r) with D(r,…,r) and clean as in §2. Split the positions of the G reading by lifting to G(X), keeping the original slot of each occurrence. After eliminating the optional positions, precisely one **original position per G slot** has descendants. Indeed each slot is necessary and there are at most K persistent positions. All descendants of this position have the same D origin or all are G-only. This is σ(i). There may be [many copies](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856661503) of a surviving position.

Replace the G groups, including the shared sites, by the corresponding Xᵢ and the D-only groups by the corresponding Yⱼ. Replay the two readings as in §2. This gives (5) at r, a contradiction.

The image of σ apart from 0 is a hitting set for §2, by (5) and (1). Indeed for a missed T and witnesses (3) use L at t with

* s in every matched X slot and the second input of C in the others,
* the first input of C on Y slots in T and its third input on all other Y slots.

Apply h to the result. This gives (1) for y,s at every t. Conversely the matched positions of G hit its own family (3). For a missed subset use the first input there, the third input on all remaining unmatched X slots, s on matched X slots, and the second input at every Y slot. At (y,t,s) this gives the G row and at (t,s,t) it gives D(s,…,s). Again postcompose with h.

## 4. Exponential growth from a two-value table

Use just the supports

    H₀ = {T | D(b on T,s elsewhere) = b}

for fixed s ≠ b. Write τ for their transversal number, the smallest number of positions meeting them all. For D on a complete m-ary tree of depth n let a set of leaves be selected by the following rule. Start at the root and at each selected internal node select any set of its children in H₀. Take the selected leaves. Giving b to them and s to the rest gives b at the root by induction, since an unselected subtree gives s.

The tree has diagonal Fⁿ on all closed inputs. Thus §2 applies with h the identity and y = b. To meet every selection of leaves one must meet **every** selection within at least τ of the first-level subtrees. Otherwise choose a root support avoiding all such subtrees and, in each chosen subtree, a selection avoiding the proposed transversal. At depth zero one needs the single leaf. Inductively at least τⁿ leaves are necessary. Taking the product of n least hitting sets attains this size for the recursive selections. This proves the stated bound on Fⁿ x. For instance, if b is returned on each tuple of b's with just one s, τ ≥ 2. No law on other tuples is used.

## 5. Unboundedly many sites at the first step

For a ternary D consider the following weaker premises than a full majority law, with a ≠ b.

    D(x,x,z) is independent of z for every closed x,
    D(a,z,a) = a,            D(z,b,b) = b        for every closed z.       (6)

There are arbitrarily many independently persistent sites **in the first two arguments together** in reducts of D(x,y,z) with distinct free variables. This also holds on the literal diagonal.

Use inequivalent clean waits r,u₁,u₂,… . Require that no closed program on any finite list of these waits gives a on changing a first list from its waits to a, and b on changing a disjoint second list to b, with the opposite list left at its waits. Here the lists are disjoint in **argument positions**, even if wait indices repeat. This is obtained by a joint search for such certificates. On a hit set all waits to one failing adjacent pin from §1 and use two common arguments, ignoring the third input of (1). On a hit of equality between different indices reply instead with distinct numerals. Neither event is possible.

For any N the expressions D(r,r,uᵢ), 1 ≤ i ≤ N, have a common reduct by (6). Clean all their marks together. Continuing as in §2, keep just the persistent original positions for all the histories. More explicitly split the union of the clean marked positions into fresh names and erase all optional names in a single continuation. A persistent position in this split also persists in each lift **in which it is a mark**. In another history the remaining names may stand for literal closed zeros. Supplying these zeros allows no exterior redex that was unavailable with variables, and their internal steps can be dropped.

Write Aᵢ,Bᵢ for the sets of surviving original positions from the first and second slots of presentation i. These sets are disjoint at equal indices. For i ≠ j,

    Aᵢ ∩ Bⱼ ≠ ∅.

Otherwise change the first and third slots of i to a and the second and third of j to b. The wildcards uᵢ,uⱼ are different from each other and from r, so the changed groups are disjoint. Replay the two histories with the other groups restored at their waits. This is the forbidden certificate by (6).

Take independent fair bits on the finitely many original positions. The events of all zeros on Aᵢ and all ones on Bᵢ are disjoint for different i. Therefore

    ∑ᵢ 2^{−|Aᵢ|−|Bᵢ|} ≤ 1.

For N > 2ᵏ some presentation has more than k persistent sites in these two slots. Lifting that path and then identifying all three fresh names proves the claim. In fact the same proof works for different programs in the presentations whenever the pin equalities and the two activation laws hold. In that variant the lower bound is on some member of the family. A full majority law D(x,x,z) = D(x,z,x) = D(z,x,x) = F x for all closed x,z, with F fixing a,b, yields (6) for **each** pair of slots. At least two slots individually have unbounded counts. For a separately written F, a join at F r could supply some of the sites from constants. Section 4 still gives 2ⁿ on genuine input sites.

## 6. What the smallest finite count would require

Suppose the smallest finite count greater than one is n, attained by F with fixed set S. Use any presentation D with diagonal F on closed terms. For a nonempty proper block J a selector is a program P of the independent complementary arguments with

    P(X) = D(P(X) on J, X elsewhere)

at every closed tuple. Such programs exist by ordinary recursion. The fixed set of the diagonal of P is contained in S, so is a singleton or all of S. In the latter case replace D by P and repeat. Arity decreases. This preserves the fixed set, though the diagonal operation itself can change.

If we stop at arity ≥ 2, **every** selector of **every** nonempty proper block has the same singleton fixed set {c} on its diagonal. For disjoint blocks solve their two selector equations simultaneously with x on the first block, y on the second and x on all remaining positions. The answers x,y equal the same D tuple, giving a common fixed point. Compare singletons with each other and every block with a disjoint singleton.

For any s in S other than c and any nonempty proper block T, the row R of §2 has two solutions s and P(s,…,s) ≠ s. It therefore has at least n by minimality. For the full block this is automatic. Thus **all** nonempty subsets belong to H, and §2 gives at least as many persistent sites as the residual arity in **every** closed presentation of its diagonal. In particular for a residual G as in §3 with one site per slot, no slot can be unmatched in (5).

An overlap calculation explains a limitation. Suppose two blocks J,K carry selectors with disjoint diagonal fixed sets. Put x on J outside K, y on K outside J and x outside their union. Solve x,y simultaneously by the two selectors on their complements. If x = y their diagonal fixed sets intersect. Otherwise supplying first x and then y on the overlap gives x and y respectively by the selector laws. This is a second solution in the overlap **row**. There is no reason for either answer to be fixed by the original diagonal. The [majority table on labels](pin-interpolation.md) supplies conflicting constant selectors on two-slot blocks but has infinitely many diagonal solutions.

There is also a difference between open and closed erasure. Take the full law of §5 and let c be a [tagged fixed point](paired-inputs.md#1-keeping-the-input-free) of F. If D(c,c,z) could lose the free z in a reduct, track the two tagged seeds separately to that reduct. At generation i replace each surviving seed by λp f.f (Fⁿ⁻ⁱ⁻¹ X), with X chosen separately for the two origins and n larger than all generations. The usual seed cut gives a term independent of z for D(Fⁿ X,Fⁿ Y,z). At X = a, Y = b this would give D(a,b,a) = D(a,b,b), a contradiction. Even the independence law for every **closed** z need not give the required erasure.

**Next question.** Can one force a multi-slot residual presentation, or obtain incompatible constraints on all the rows when the reduction ends at one slot? A unary residual and unbounded copying are both still possible in this argument. None of the bounds excludes a finite exhaustive list on its own.
