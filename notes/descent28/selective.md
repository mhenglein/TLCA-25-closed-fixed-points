# Collisions confined to fixed values

28 December 2026 · [S28 plan](plan.md) · [Lean input](Pull.md) · [A115](../represented-actions.md) · [C021](../../research/claims/C021.md)

## Objective

Change the coverage requirement in [E28](../codes28/wait.md). Admit an additional link for an input only after seeing a finite proof of its fixedness for the **installed** operator. The original, unconditional representation in A115 allows infinitely many unrepresented fixed points. With the new links we can cover all fixed points. We give an exact preimage rule even before proving that the represented values are different. The unresolved issue is which represented fixed values coincide.

All letters denoting terms range over finite closed untyped terms. Equalities of terms mean β-conversion. A label denotes an element of a nonempty effectively numbered set M with c.e. equality on numerical names. Let σ on labels have a computable implementation on names. Use a c.e. assignment of raw terms x to labels, single-valued and invariant under β, onto M. For example take every closed x converting to a Church numeral for a name. Write x ↦ a for that assignment. Make a choice p(a) of one raw name for each label in the mathematics. No program computes a canonical representative of a class. A115's unused binary operation can be first projection.

## Program

Let e₀, e₁ be distinct closed normal witnesses as in [Tags](../../formal/FrontierResearch/RepresentedActions/Tags.lean). Use ordinary pairs and the one-binder literal list J. Write

    d(x) = ⟨x,e₀⟩          r(z) = ⟨z,e₁⟩
    C[x] = J(d(x))         C a = C[p(a)]          H z = J(r(z)).

H uses the corresponding closed abstraction. Let E(z,a) be an extra request relation, c.e. on syntax and names, saturated under β on its first coordinate and name equality on its second. Print all matching instances, including every answer name.

    d(x)     — d(y)         x ↦ a, y ↦ a
    r(C[x])  — d(y)         x ↦ a, y ↦ σa
    r(z)     — d(y)         E(z,a), y ↦ a

For the proposed policy use two designated stationary labels. Enumerate all (z,proof) of H z = z, assign each such record to one of the designated labels by a total computable rule, and saturate the resulting pairs by enumeration. No uniqueness of assignments is required. A bounded negative test on each proof is allowed. Uniformity here is on numerical syntax including the proof. In particular it need not give a closed term deciding which label an unknown value denotes.

At index e for a proposed trial program, form the finite text J with e in its selector and decoders, and thus H. The trial program on input a level checks finite witnesses for one of the three rows against these texts, using a fixed valid reflexive data link on failure. As in [A115 §1](../represented-actions.md#1-the-representation), use both parity addresses, a selector on fresh variables and literal branch bodies. In the successor case use the very list matrix with the local bound enumerator in its recursive position. Substitution of the actual enumerator produces C[x′] literally, with x′ decoding to x. The raw and extra rows likewise use the decoded expressions *inside* the tags. The numerical recursion theorem matches the trial program to its index. Membership tests on all correct records terminate because certificates are finite. All records, including failed ones, terminate for the indicated total policies. Saturation ensures that the expressions in these templates belong to the same relations as their intended inputs. Every permitted request, including every spelling of a raw input, is covered up to β. No decision procedure on the range of C is used.

Give a raw data tag its assigned label and an endpoint program the label installed at its level. Unexposed endpoint programs are applications with injectively numbered final addresses, and data tags are abstractions. Thus these are consistent assignments on the original syntax. Assign any label elsewhere. These are the requirements of Menu in [Pull](Pull.md). In particular a pair of endpoints with identical *values* need not have identical assignments. We prove below when this is possible.

## Reflection up to an explicit region

The three kinds of links give C[x] = C a for x ↦ a, H(C a) = C(σa), and H z = C a whenever E(z,a). For any subset R of labels satisfying

* every target of E lies in R,
* σ maps R into R, and
* C a = C b and a in R imply b in R,

we have

    C a = C b   ⇒   a = b or (a in R and b in R).                   (1)

Proof. Use the equivalence on labels joining identical labels, or labels in R with equal C values. It is preserved by σ using the represented action. Prove that labels of any two raw names whose C expressions have a common reduct are equivalent, by strong induction on that reduct's node count. Read the C021 chain between the literal data tags. Link edges preserve the assigned label. Two unexposed programs meeting give the same address. An exposed tag cannot meet a pending application. Two exposed data tags meeting give identical labels by functionality on raw β-classes. Data and request tags cannot meet. Two exposed successor requests give a smaller join of the literally nested C expressions. Apply the induction hypothesis and then σ. Lastly, in any comparison involving an exposed extra request, the two labels have equal C values by congruence and link realization. One belongs to R by admission, hence both do. This proves the equivalence on every edge and therefore (1). The induction is on actual endpoints, with no bound on costs after composing conversion proofs.

If every E(z,a) requires H z = z, take R to consist of labels a such that C a is fixed. Each extra request has z = H z = C a. For forward closure, fixedness gives C a = C(σa), and saturation is automatic. **Any unintended identification of labels must be over an actual fixed value.** Further, if every H-fixed z has an extra request into a designated set and every designated label is stationary, the entire fixed set is exactly the image of that set. Nothing here proves how many of those images differ.

## Exact preimages without label separation

Assume now that σ is injective and that E admits only actually fixed inputs with stationary targets. Then H is injective on *all* terms and

    H X = C a   iff   ∃ b, σb = a and X = C b.                    (2)

To see this, fix X. Mark a packet if it is equal to r(X), or equal to d(y) with y ↦ a and a satisfying the right side of (2). The predicate respects β. At r(Y) the mark means Y = X. At a valid data tag it says just that the corresponding label has the stated preimage. These tests are exact by the two projections and distinct tags.

Every print has the mark precisely if its assigned label has that preimage. For a successor print this follows from injectivity of σ. For an extra print use z = C a and σa = a, and again injectivity. Thus the mark agrees across every link. The least-equivalence direction of C021 transports it across equal list values. Starting at r(X) proves cancellation against r(Y) and necessity in (2). Sufficiency follows from the represented action. This argument uses no effective way of testing marks or finding a predecessor.

In particular C a fixed implies a has a σ-predecessor b with C b = C a. Repeat at b. Every representative of every fixed value has a complete backward history in that very fibre. This strengthens the history test for this modified program. It only needs (2), and cannot be substituted into E28, whose arbitrary waits need not satisfy the admission rule.

## Two applications and a remaining obstruction

1. Use two stationary labels and a disjoint copy of the natural numbers with successor. The numerical chain has no full backward history, so by (1) and (2) all its labels stay distinct and separate from the two stationary ones. There is just one possible nontrivial equality left.
2. For the duplicate readers take T x = λf.f (x (λv.f v)). Use as labels the image of T modulo identification of all members of [the default set D](../readings27/codes.md#1-the-proposed-two-class-carrier). A name for the label of T x is the text of x. Equality is c.e. by conversion or membership of both representatives in D. The operation σ[T x] = [T² x] is computable on names. It is injective because T is injective on its image by [the two-head calculation](../codes28/wait.md#a-necessary-depth-condition-for-every-fixed-code), and every member of D is already fixed by T. Indeed if T u and T v belong to D for u,v in the image then T u = T(T u) forces u = T u, and likewise for v. The two stationary labels are Curry and the default class by the [reader calculation](../readings27/construction.md). One must restrict to the image before claiming injectivity. The distinct classes Ω and λx.Ω x have identical T images.

For a total assignment of certified records into these two labels, both examples thus have the prescribed action, the collapse of the intended duplicates in the second example, and **no extra fixed values**. What may fail is preservation of the distinction between the two stationary labels. An indiscriminate constant assignment already joins them by the fixedness proof for the other label. Also (1) alone does not exclude accidental entry of nonstationary labels with complete histories into a fixed fibre in the second example. The [two-command construction](two.md) removes that issue by replacing the carrier with just the two outputs and exploiting their joint behavior. It still needs separation.
