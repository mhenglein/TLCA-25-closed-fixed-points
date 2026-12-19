# Binding-time witness flow

19 December 2026 · [Issue #164](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/164) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/164#issuecomment-7869619053) · base 4712113 · [script](../experiments/small-census/bindtime.py)

**Status: not reviewed.** Q001 stays open. The script imports `witness.py`, and through it `selfvac.py`, `census.py`, `selfcall.py` and `returns.py`, all unchanged. [WIT](witness-flow.md) itself also still awaits review.

## Result

WIT labels all copies of a node of G alike, so it cannot tell a copy whose binder has fired from a live one ([witness-flow §8](witness-flow.md#8-limits)). A refined test, **BT**, adds to each label its *status*: the set of the node's static binders whose instance has fired. Its proof (§1–3) stands on its own. It does not use the 0-CFA Φ, and it keeps the conclusion of Theorem WIT.

- **3 of the 12 open operators of size 13 are settled**, all on F itself:
  - λx y z.y x (x (x (λu.y)))
  - λx y.y x (x (λz.x (λu.y)))
  - λx y z.y (x (x (z (λu.z))))

  So 9 of the 33 of #163 remain open (§6). *(19 December 2026: [need-of-z](need-of-z.md), #165, proves need for all 9, and with Theorem BT under need settles 7 of them, so 2 remain open.)*
- **A second argument for three hand proofs.** BT also certifies 3 of the 4 operators that [five-erasing-calls](five-erasing-calls.md) settles by hand (§6).
- **4 of the 14 size-12 test cases are certified**, all on F itself. Hand proofs already settle all 14 ([passive-shapes §6](passive-shapes.md#6-census)).
- **Run through size 13 (§5).** BT certifies 350 operators that the routes of `selfvac.py` and WIT leave. It certifies none of the 50,776 operators that the census finds to have exactly one class. Of the 126 listed operators of size 13, 12 remain without a certificate: the 9 open ones, the fourth operator of five-erasing-calls, and the two controls of WIT with one class.
- **Mutations (§4).** Of eleven deliberate bugs, seven each make the test certify an operator with one class. The other four certify none through size 13, and §4 says why the proof needs them all the same. A replay of actual reductions, with origins and binder pointers, checks Lemmas 2 and 3 directly (§8).
- **Why the rest fail (§7).** For 7 of the 9 open operators and all 10 remaining test cases, every failure goes back to one label: (1, {0}), an iterate after its head step. If every instance of that label were known to keep z, the operand check would pass. That is the need of z itself. The other 2 open operators fail at operands even then.

## 1. Instances and binder pointers

Let G = λa.T be closed, and consider the reducts of Gⁿ z = G (G (… (G z))) for n ≥ 1. Number the nodes of G in preorder, so 0 is the root and 1 its body. For a node q, bind q is the set of abstraction nodes strictly above q.

Every node u of a reduct has an *origin*: a node q of G, or p\* for the outer applications, or z. Substitution copies nodes with their origins. A node with origin q also carries one *pointer* for each m ∈ bind q. The pointer goes either to a live abstraction node with origin m or to "fired".
- In Gⁿ z each node of a copy of G points to the abstractions above it in the same copy.
- A step contracts (λx.b) r. Let w be its abstraction node, with origin ℓ.
  - Every node of b that points at ℓ to w now points to "fired".
  - Each occurrence of x bound by w is replaced by a copy of r. In the copy, pointers to nodes inside r go to their copies, and the other pointers are unchanged.
  - All other pointers are unchanged.

The **status** of u is the set of m at which u points to "fired". The **label** of u is (q, status), or p\*, or z. For a label c = (q, s) and a binder ℓ ∈ bind q ∖ s, write c + ℓ for (q, s ∪ {ℓ}).

**Lemma 0.** In every reduct:
- (P0) a variable node whose origin is bound at ℓ points at ℓ to the abstraction that binds it;
- (P1) every pointer that is not "fired" goes to an ancestor;
- (P2) if u points at ℓ to a live w, then u and w have the same pointer at every m ∈ bind ℓ.

*Proof.* All three hold in Gⁿ z, inside each copy of G. Take a step at (λx.b) r, with w as above.
- (P0) An occurrence bound by w is replaced. Every other occurrence in b keeps its binder and its pointer. In a copy of r, a binder inside r is copied with the occurrence and the pointer follows it, and a binder outside r is unchanged.
- (P1) The contractum replaces the redex, so the nodes of b lose only two ancestors, the redex and w, and their pointers to w become "fired". A copy of r stands below every ancestor of the redex. Its pointers go either into the copy, or to ancestors of r, which by (P1) lie above the redex.
- (P2) Suppose u points at ℓ′ to a live w′, and let m ∈ bind ℓ′. Firing w changes the pointer at origin ℓ of exactly the nodes that point to w, so u and w′ change together. Now let u lie in r.
  - If w′ lies in r, both are copied, and their pointers at m are redirected alike.
  - Otherwise the common pointer at m goes to an ancestor of w′ by (P1), which lies outside r and is unchanged. ∎

Two consequences are used below.
- **(C1)** A variable with label (q, s), bound at ℓ, is bound by an abstraction with label (ℓ, s ∩ bind ℓ). This follows from (P0) and (P2). Call this the *binder label* of the variable.
- **(C2)** If u points at ℓ to a live w, then status(u) ∩ bind ℓ = status(w). This follows from (P2).

A child c of u in slot k is **native** if all three of these hold:
- its origin is the static child of the origin of u in slot k;
- c and u have the same pointer at every m ∈ bind(origin u);
- if u is an abstraction, c points to u at the origin of u.

A native child of a node with label (q, s) has label (c₀, s), where c₀ is the static child. By (P0) it is never a variable bound at a binder in s. The operator of an outer application is always its own copy of G, with label (0, ∅). It is counted as native too.

## 2. The flow

A **position** is one of these:
- (r, k), for a label r and a slot k of its kind: operator and operand for application labels, p\* included, and body for abstraction labels;
- the top.

The **native label** of ((q, s), k) is (c₀, s) for the static child c₀. If c₀ is a variable bound at a binder in s, there is none. The native label of (p\*, operator) is (0, ∅). The top and (p\*, operand) have none.

BT computes the least sets gr(π) of **grafted** labels that contain p\* ∈ gr(top) and p\*, z ∈ gr(p\*, operand) and are closed under the rules below.
- cont(π) is gr(π) together with the native label of π.
- An abstraction label f is **live** if it lies in cont(a, operator) for some application label a.
- args(f) is the union of cont(a, operand) over those a.
- For f = (ℓ, t) and a label c = (q, s), **ℓ can fire for c** if three conditions hold: ℓ ∈ bind q ∖ s, s ∩ bind ℓ = t, and c is not a variable bound at ℓ.

The rules:
- **(B1) Substitution.** Let c = (q, s) ∈ cont(π) be a variable bound at ℓ, and let f = (ℓ, s ∩ bind ℓ) be its binder label.
  - (a) If c ∈ gr(π), then args(f) ⊆ gr(π).
  - (b) If π = ((q′, s′), k) with ℓ ∈ bind q′ ∖ s′ and s′ ∩ bind ℓ = s ∩ bind ℓ, then args(f) ⊆ gr((q′, s′) + ℓ, k).
- **(B2) Contraction.** Let a ∈ cont(π) be an application label, and let f = (ℓ, t) ∈ cont(a, operator). Then gr(π) contains:
  - cont(a, operand), if the native label of (f, body) is a variable bound at ℓ, or gr(f, body) holds a variable bound at ℓ whose binder label is f;
  - (c₀, t) + ℓ, if (c₀, t) is the native label of (f, body) and c₀ is not a variable bound at ℓ;
  - every b ∈ gr(f, body), and also b + ℓ whenever ℓ can fire for b.
- **(B3) A binder fires above a grafted label.** If c ∈ gr(π), f = (ℓ, t) is live and ℓ can fire for c, then c + ℓ ∈ gr(π).
- **(B4) A binder fires above the owner.** Let π = ((q′, s′), k), and let f = (ℓ, t) be live with ℓ ∈ bind q′ ∖ s′ and s′ ∩ bind ℓ = t. Then gr((q′, s′) + ℓ, k) contains gr(π), and also c + ℓ for every c ∈ gr(π) for which ℓ can fire.

The script starts from the top and computes only positions of labels reached through cont. It repeats all four rules until nothing changes.

### Lemma 2: every label stands where the flow allows

**Claim.** Take a reduct of any Gⁿ z with n ≥ 1.
- Its root has its label in gr(top).
- Every node that is not a native child has its label in gr(π), where π is its slot under the label of its parent.

By §1, native children have the native label. So every node has its label in cont(π), and every label of a reduct is reached from the top.

*Proof.* In Gⁿ z the root is an outer application, and every operand of an outer application is an outer application or z. Every other node is a native child.

Now suppose a reduct satisfies the claim, and contract (λx.b) r at a node with label a in position π. Let w be the abstraction node, with label f = (ℓ, t) ∈ cont(a, operator). The label of r lies in cont(a, operand), and f is live.

**The contractum at π.** It is shown to be in the set that (B2) adds to gr(π).
- Suppose b is an occurrence of x bound by w. Then the contractum is a copy of r, with its label in cont(a, operand). The label of b is a variable bound at ℓ with binder label f, by (C1). It is either the native label of (f, body) or lies in gr(f, body), and in both cases (B2) adds cont(a, operand).
- Otherwise the contractum is b with its label updated.
  - If b is native to w, it points to w at ℓ, and its label becomes (c₀, t) + ℓ.
  - If b is not native, its label b₀ lies in gr(f, body). The new label is b₀, or b₀ + ℓ when b points to w. In the second case ℓ can fire for b₀ by (C2), since b is not an occurrence of x bound by w.

**Inside b.** Take a node u of b that is not an occurrence of x bound by w, and a child c of u in slot k. After the step u has its old label, or that label + ℓ if u pointed to w. The child is c with its label perhaps + ℓ, or, if c was an occurrence of x bound by w, a copy of r. The label of the copy lies in cont(a, operand) ⊆ args(f).
- **c native.** If ℓ ∈ bind(origin u), then u and c point alike at ℓ.
  - Suppose c is an occurrence of x bound by w. Then u points to w at ℓ, because u is not w. Let (q′, s′) be the label of u. Then ℓ ∈ bind q′ ∖ s′, and s′ ∩ bind ℓ = t = status(c) ∩ bind ℓ by (C2). So (B1b) puts the label of the copy into gr((q′, s′) + ℓ, k).
  - Otherwise u and c gain ℓ together or not at all, and c stays a native child of u.
    - If u points to w, so does c, and both lose that pointer.
    - If u does not point to w, then c points to w only if it is the body of w. But u ≠ w, since u lies in b.
- **c not native.** Its label c₀ lies in gr(π′), where π′ is its old position. The new pair of labels is one of the following.
  - The old labels: nothing changes.
  - u keeps its label and c gains ℓ. Then c points to w and u does not. By (C2), ℓ can fire for c₀, and (B3) applies.
  - u gains ℓ, and c keeps its label or gains ℓ too. Then u points to w. By (C2) for u and for c, (B4) applies.
  - c was an occurrence of x bound by w, so it is a variable bound at ℓ with binder label f, by (C1). If u keeps its label, (B1a) applies. If u gains ℓ, (B1b) applies, with (C2) for u and c.

**Copies of r** keep their labels. Inside a copy, a native child stays native, since its pointers and its parent's are redirected alike.

**Every other node** is unchanged, because by (P1) only nodes of b point to w. ∎

## 3. Witnesses

For a set E of abstraction labels, let A_E be the greatest sets of labels with these properties:
- z ∈ A_E;
- a variable label lies in A_E if and only if its binder label is not in E;
- an application label a lies in A_E only if cont(a, operator) ⊆ A_E or cont(a, operand) ⊆ A_E;
- an abstraction label f lies in A_E only if cont(f, body) ⊆ A_{E ∪ {f}}.

### Lemma 3: a label in A_E keeps a witness

**Claim.** Take a reduct t of any Gⁿ z with n ≥ 1. Every node of t with a label in A_E has a free variable that is z or is bound in t by an abstraction whose label is not in E.

*Proof.* By induction on the size of the subterm at the node.
- **z.** The node itself.
- **A variable.** The node itself. By (C1) its binder has the binder label, which is not in E.
- **An application label a ∈ A_E.** Some slot k has cont(a, k) ⊆ A_E. By Lemma 2 the child in slot k has a label in A_E. By induction that child has such a variable, which is free in the application too.
- **An abstraction label f ∈ A_E.** By Lemma 2 the body has a label in A_{E ∪ {f}}. By induction the body has a free variable that is z or is bound by an abstraction whose label is outside E ∪ {f}. That abstraction is not this one, whose label is f. So the variable is free here too, and its binder label is not in E. ∎

Another abstraction with the same label f may bind a variable inside this body. The rule for f then counts that variable as bound although it is free. That costs precision, never soundness, because the lemma never uses such a variable as a witness.

### Theorem BT

**Let G = λa.T be closed. Suppose cont(top) ⊆ A_∅ and cont(a, operand) ⊆ A_∅ for every application label a reached from the top, p\* included. Then G has countably infinitely many closed β-fixed classes.**

*Proof.* As for [Theorem WIT](witness-flow.md#theorem-wit), with Lemmas 2 and 3 above in place of the Lemmas 2 and 3 of WIT.
- **Need.** By Lemma 2 the root of every reduct has a label in cont(top) ⊆ A_∅. By Lemma 3 the reduct has a free variable, which must be z.
- **No mixed call.** By Lemmas 2 and 3 every operand of every reduct has a free variable. So the closed operand J of a literal call never occurs.
- **Conclusion.** With H = I, [unreadable-cycles §3](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence) gives the injection. ∎

The first hypothesis follows from the second at p\*, as in WIT. gr(top) is the least set that contains p\* and is closed under (B1a), (B2) and (B3). gr(p\*, operand) contains p\* and is closed under the same rules. Neither position has a native label, and neither has an owner for (B1b) or (B4).

BT needs no flow Φ. A β-step contracts an abstraction that literally stands in an operator slot, and cont(a, operator) records exactly those. args(f) collects the operands from the same slots.

### Computing A_∅

As in [WIT](witness-flow.md#computing-a_), the script computes, for each reached label, the minimal sets K of abstraction labels such that the label lies outside A_E exactly when E ⊇ K. The rules:
- a variable gets {its binder label};
- z gets nothing;
- an application a gets the unions K₁ ∪ K₂, with K₁ from a label in cont(a, operator) and K₂ from a label in cont(a, operand);
- an abstraction f gets K ∖ {f} for every K of a label in cont(f, body).

A label lies in A_∅ exactly when ∅ is not among its sets.

## 4. What each rule does

`bindtime.py --mutations` drops each rule in turn. Seven mutations then certify an operator with exactly one class. `--search` finds the first such operator in order of size:

| Dropped | First operator with one class it certifies |
| --- | --- |
| (B1) | λx y.y (x (λz.y)) |
| (B1b) for native variables | λx y.y (x (λz.y)) |
| (B2) | λx y.y |
| the foreign case of (B2), which keeps b itself | λx y.y (x (λz.x) (λz.y)) |
| (B4) | λx y z u.y (x (λv.u) x) |
| p\* in gr(p\*, operand), so that only n = 1 is followed | λx y.y (x (λz.y)) |
| the f removed by the abstraction rule | λx y.y |

The two new controls, λx y.y (x (λz.x) (λz.y)) and λx y z u.y (x (λv.u) x), join the nine of WIT in the script. The other five operators in the table are controls of WIT already.

Four mutations certify no operator with one class through size 13.
- **(B3)** and **keeping a grafted label that equals the native label.** Dropping either changes no verdict of the run through size 13 (`--compare`, §8), and without either the replay of §8 still finds no reduct that breaks Lemma 2. The proof of Lemma 2 needs both all the same. (B3) covers a grafted node whose binder fires after the node was grafted. The second covers a grafted node that carries the native label by coincidence. So no test here shows that they matter, and only the proof says they do.
- **The top check** follows from the operand check at p\*.
- **Without the operand check** no operator with one class passes either. The proof still needs it, because it excludes the literal calls.

`--replay --only MUTATION` runs the replay of §8 with a mutated test. It catches all seven mutations of the table: each yields a reduct with a label outside the flow, or a closed node with a label in A_∅. It catches neither of the first two above.

## 5. Run through size 13

`bindtime.py --sizes 1-13 --shard i/4 --out …`, for i = 0 to 3, writes one line for each closed normal operator of size up to 13, 186,642 in all. Each line names the first route that certifies the operator, or "-". Each shard takes about a minute.

| Size | Operators | Certified by BT | Census status of those | UNSETTLED left without a certificate |
| --- | --- | --- | --- | --- |
| 2–9 | 1,065 | 0 | | 0 |
| 10 | 2,549 | 2 | INF | 0 |
| 11 | 9,254 | 9 | INF | 0 |
| 12 | 35,168 | 51 | 47 INF, 4 UNSETTLED | 10 |
| 13 | 138,606 | 288 | 261 INF, 27 UNSETTLED | 141 |

- BT certifies no operator that the census finds to have exactly one class. There are 50,776 of these through size 13.
- The 10 of size 12 are the remaining test cases, which hand proofs settle.
- Of the 141 of size 13, 12 are on the list of 126 (§6). The template certificate of #157 settles the other 129, because the list of 126 is what census.py and template.py leave.
- Of the 27 UNSETTLED operators of size 13 that BT certifies, 6 are on the list. The template certificate already settles the other 21.

BT gives up after 400 refined labels, which counts as a miss. This happens on one operator only, λx y.y (λz u.y z) (x x), on its three T-VAC targets, whose long chains of binders allow many statuses. Every certificate of the run reaches at most 84 labels. A first run without the cap stalled on that operator. On the 181,069 lines that it finished, it agrees with the capped run line for line.

## 6. The 12 and the 14

The open operators of size 13 that BT settles, all on F itself:

```text
λx y z.y x (x (x (λu.y)))
λx y.y x (x (λz.x (λu.y)))
λx y z.y (x (x (z (λu.z))))
```

BT also certifies 3 of the 4 operators of #161 that [five-erasing-calls](five-erasing-calls.md) settles by hand, all on F itself. This gives them a second, automated argument:

```text
λx y z.y (y (λu.y) (x x))
λx y z.y (λu.y) (y (x x))
λx y.y (λz u.z y) (x x)
```

On the fourth, λx y.y (λz u.y z) (x x), BT fails the top check on F itself and on its T-SELF target, and gives up on its three T-VAC targets (§5).

The 9 that remain open:

```text
λx y z.y y (x (x (λu.y)))
λx y z.y z (x (x (λu.y)))
λx y.y y (x (λz.x (λu.y)))
λx y.y (x (λz u.y)) (x x)
λx y.y (x (λz.x)) (x (λz.y))
λx y.y (x x) (λz.x (λu.y))
λx y.y (λz.x x) (x (λz.y))
λx y z.y (λu.y) (x (x z))
λx y z.y y (x (x (λu.z)))
```

The size-12 test cases that BT certifies, all on F itself:

```text
λx y.y (x (x (λz.y))) x
λx y.y (λz.y) (x x) x
λx y.y (λz.y) x (x x)
λx y.y x (x (x (λz.y)))
```

The other 10 fail BT on every target tried, like the 9:

```text
λx y.y (x (x (x (λz.y))))
λx y.y (x (x (λz.y y)))
λx y.y (x (x (λz.y) x))
λx y.y (x (x (λz.y) y))
λx y.y (x (x (λz.y)) x)
λx y.y (x (x (λz.y))) y
λx y.y (x (y (x (λz.y))))
λx y.y (x (λz.y)) (x y)
λx y.y (x x) (x (λz.y))
λx y.y y (x (x (λz.y)))
```

The script keeps the 12 and the 14 in its list LISTED.

**The first example of WIT's limits** is λx y z.y x (x (x (λu.y))). WIT fails it because a bare y from a fired copy reaches the body of λz. BT keeps that y in the bodies of λz labels with status {0, 1}, the copies whose λy has fired, and away from (2, {0}), the body of the live outermost λy. So (1, {0}) keeps its witness.

## 7. Why the rest fail

`bindtime.py --operator … --explain` prints, for each target, the positions that may hold a closed term, the reached labels that may be closed, and the body of every reached abstraction label.

**Status merges depths.** Take λx y z.y y (x (x (λu.y))). Its labels are 1 for λy, 2 for λz, 11 for λu and 12 for the y of λu.y. Write X for the inner iterate.
- In the outermost copy, the operand of y y is X (X (λu.y)). It contains y and keeps it in every reduct, because each step leaves a term y R at the head.
- One copy deeper, the argument of λy is λu.y. Two copies deeper it is λu.λu.y. There y′ y′ reduces to λu.y, which erases its operand. So X (λu.λu.y) reduces to λz′.y, a λz whose body is the bare y of the outermost copy.
- All copies below the outermost have status {0, 1}. So BT lets the operand of y y be (2, {0, 1}) with the body y, which is killed by {(1, {0})}.
- Then y y (λz′.y) is killed by {(1, {0})}, so (2, {0}) is too, and (1, {0}) is killed by ∅. The outer applications receive (1, {0}), so p\* is killed by ∅ as well. The top check and the operand check at p\* fail.

In fact no instance of (1, {0}) is ever closed. It is a reduct of some Gᵏ z, and it keeps z.

**Need would be enough for 7 of the 9.** Every instance of (1, {0}) arises when an outer application G X is contracted, with X a reduct of Gᵏ⁻¹ z. So it is a reduct of Gᵏ z, and the need of z implies that it keeps z. `--assume-need` removes the killing sets of (1, {0}), as a diagnostic only.
- Then BT passes on 7 of the 9 open operators and on all 10 remaining test cases.
- The two controls of WIT with one class still fail.
- The 2 open operators that still fail have operands that BT cannot show to stay open even then: λx y z.y (λu.y) (x (x z)) and λx y z.y y (x (x (λu.z))).

So for these 17 the only obstacle is need. Need is hypothesis (a) of the injection, and with it BT proves hypothesis (b). *(19 December 2026: [need-of-z](need-of-z.md) proves this as Theorem BT under need, and proves need for all 9 open operators, 8 by certificate and 1 by hand. So the 7 are settled, and 6 of the 10 test cases get a certificate. The 2 others have need as well, and only hypothesis (b) is missing for them.)*

## 8. Validation

`--replay` tests Lemmas 2 and 3 on actual reductions. For each target G it builds Gⁿ z for n = 1, 2, 3, with origins and binder pointers as in §1. It follows the reducts breadth first, about 1,500 for each n at most and none over 250 nodes. On every reduct it checks:
- the root has its label in gr(top);
- a native child has the native label, and every other child has its label in gr of its slot;
- a node whose label lies in A_∅ is not closed, which is Lemma 3 with E = ∅;
- when BT passes, no operand is closed and the reduct keeps z.

It runs on every target of the known cases, the controls and the 26 operators of §6, which the script keeps in LISTED.

| Check | Result |
| --- | --- |
| Known cases and the eleven controls, nine of WIT and two new (`bindtime.py`) | PASS |
| `--mutations`: the seven mutations of §4 caught by controls, and the other four recorded as having none | PASS |
| `--search` for each mutation, through size 13 | the seven operators of §4, and None for the other four |
| `--compare` for (B3) and the native label, on the 70,290 operators of the run that the routes before BT leave | no verdict changes |
| Full run through size 13, four shards | 186,642 lines |
| Cross-check against the census verdicts | PASS: every verdict has a line, and no operator with one class has a certificate |
| The 126 listed operators | 6 BT, 9 C002, 5 CYCLE, 51 INJ, 17 WIT, 26 ZERO, 12 without a certificate |
| `--replay` | PASS on all 53 targets of 39 operators, 46,098 reducts |
| `--replay --only MUTATION` for the eight mutations of the flow and the one of the witnesses | the seven of §4 caught; (B3) and the native label not caught |
| `--explain` and `--assume-need` on the 9, the 14 and the two controls | done |
| `scripts/check.py` | infrastructure PASS, gate PASS; research experiments and formal NOT_RUN |
| `git diff --check` | PASS |
| `scripts/reproduce.py`, and a replay of the run from a clean export | see the issue thread |

## 9. Limits

- BT is not reviewed, and neither is WIT. The proof of Lemma 2 is a case analysis over one β-step, and a review should recheck each case against §1.
- Status distinguishes a fired copy from a live one, but not copies at different depths (§7). Every copy below the outermost has the same status.
- The diagnostic `--assume-need` is not a certificate. It shows only what a separate proof of need would add. *(19 December 2026: together with a proof of need it is one, by [need-of-z §3](need-of-z.md#3-need-with-bt).)*
- The run covers sizes 1 to 13. It certifies no operator with one class, which is evidence for the soundness of the script, not a proof.
- BT gives up after 400 refined labels (§5). A miss is unknown, so the cap costs precision, not soundness.
- The replay sees few reducts of the powers n ≤ 3 only. It can find a mistake in the flow, but it does not prove Lemmas 2 and 3.

## 10. Implications and next question

- The 33 of #163 now stand at 24 settled and 9 open. *(19 December 2026: 31 settled and 2 open after [need-of-z](need-of-z.md).)*
- For 7 of the 9, and for all 10 remaining test cases, BT reduces the question to the need of z. This is the first hypothesis of the injection, and the second then follows from BT. Need is a statement about one term family, Gⁿ z, and does not involve the literal calls.
- The two others need a sharper treatment of operands, not just of need.
- Three hand proofs of five-erasing-calls now have a second, automated argument, which a review of either can compare.

**Next question:** can the need of z be proved for the 7 open operators by a flow that distinguishes copies by the call site that fired their λy, as a 1-CFA does, or by a direct induction on the form of Gⁿ z? With need, BT settles all 7.

*Followed up in [need-of-z](need-of-z.md) (#165), by a direct induction on the iterate. NEED proves need for 8 of the 9 open operators, and a hand proof covers λx y.y (x (λz u.y)) (x x). With Theorem BT under need this settles all 7. The other 2 lack only hypothesis (b).*

## Commands

```sh
python3 -B experiments/small-census/bindtime.py
python3 -B experiments/small-census/bindtime.py --mutations
python3 -B experiments/small-census/bindtime.py --operator 'λx y z.y x (x (x (λu.y)))'
python3 -B experiments/small-census/bindtime.py --operator 'λx y z.y y (x (x (λu.y)))' --explain --assume-need
python3 -B experiments/small-census/bindtime.py --replay
```

- The first prints one line per known case and control, then PASS, in about a second.
- The second prints `caught` seven times and `no control` four times, then PASS, in about 6 s.
- The third prints `BT F itself`.
- The fourth prints `-` and the reasons. Then, for F itself, it prints the labels that may be closed and the body of each reached abstraction label, and last the diagnostic with need assumed, which passes.
- The fifth prints one line per target, then PASS, in about 2 minutes.

For the full run, make the census verdicts in a directory `$out` as in [abstraction-valued-selfcalls](abstraction-valued-selfcalls.md#commands), then run:

```sh
for i in 0 1 2 3; do
  python3 -B experiments/small-census/bindtime.py --sizes 1-13 --shard $i/4 --out "$out/b-$i.tsv" &
done; wait
python3 -B experiments/small-census/bindtime.py --crosscheck "$out"/b-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv \
  --open experiments/small-census/unsettled-13.txt --still-open "$out/still-13.txt"
python3 -B experiments/small-census/bindtime.py --search --sizes 1-13 \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv "$out"/v13-*.tsv
for i in 0 1 2 3; do
  python3 -B experiments/small-census/bindtime.py --compare "$out"/b-*.tsv --shard $i/4 &
done; wait
for m in no-substitution no-native-substitution no-contraction no-foreign-body \
         no-owner-fire no-iterate no-binding no-fire merge-native; do
  python3 -B experiments/small-census/bindtime.py --replay --only $m | tail -1
done
```

- Each shard of the run takes about a minute.
- The cross-check prints one line per size, census status, certificate status and route. It ends with `126 listed operators: 6 BT, 9 C002, 5 CYCLE, 51 INJ, 17 WIT, 26 ZERO, 12 without a certificate` and PASS.
- The search prints each mutation with the first operator with one class it certifies, or None.
- Each comparison prints its share of the 70,290 operators, with `0 with another verdict` for no-fire and for merge-native, in about 90 s.
- Each replay with a mutation prints whether the replay caught it.
