# All nonperiodic histories in the actual rows, with or without delay

27 December 2026. C0 local, 2d6fe3160a8816a06a16f183d0a870122a509a89, #150 comment 8119658690. A new construction independent of the two-key bounds. Ordinary proof in pure beta, including reductions everywhere on finite syntax modulo renaming. See §7 for exactly what was checked formally.

## 1. Statement

Use the single list of heights §§2–4 and its corrected tail rule. Use the actual literal B, P=B B, I=λs.s, Ω=(λx.x x)(λx.x x), [d,y]=λh.h d y, V(d,y)=List([d,y]) and

    F_d(y)=Ω d V(d,y) P,          R_d=λw.F_d(w w),          b(d)=R_d R_d.

The complete approval test is allowed, as is any total effective restriction with literal delivery. All ordinary actual packets [d,y] have y a proved F_d-fixed point. At each approval one side is [d,F_d^(N+1)(x)] with x a proved fixed point, the other [d,b(d)]. Rejection gives two I's. Delays N can be any nonnegative numbers, **including all zero**. No price bound and no key supply condition. As usual the templates can contain finite syntax of the checker itself, and the proof checks are total on syntax. Let Λ be closed terms modulo β.

**Ordinary case.** Every F_c is injective on Λ. In each row the entire nonperiodic part is, up to abstract isomorphism, countably infinitely many copies each of the successor on ℕ and translation by one on ℤ. In particular there is a *single closed program* producing Zₙ(c,t), taking the index as a numeral in the convention of §2. For all closed c,t and n≥0,

    F_c(Zₙ₊₁(c,t)) =β Zₙ(c,t).

None of these terms is periodic. All of their classes are distinct as a function of (n,[c],[t]). Thus even the distinct two-sided orbits contain a copy indexed by **the entire closed quotient** in every row. The displayed action is the inverse of the index successor on these representatives. Existence of this program does not give a procedure deciding whether an arbitrary input is in such an orbit.

**One extra link.** Rebuild the program including the first address

    [K,Z₀(K,I)]             [K,Z₁(K,I)]                                (1)

with the prescribed K and all ordinary trials one later. The same equations and injectivity in (n,[c],[t]) hold. In row K the whole component of Z₀(K,I) consists of that fixed class and exactly its chain Z₁(K,I), Z₂(K,I), … of nonperiodic predecessors. The sole nonsingleton fibre has inputs Z₀(K,I), Z₁(K,I). Apart from this component and any other cycles, K again has exactly countably infinitely many copies each of the two shifts. The other rows have the ordinary description. None of this decides whether Z₀(K,I)=βb(K) or Z₀(K,I)=βP.

Unlike history-link §5, which can arrange prescribed components on a new operator given information on cycles, here the work is for the original list even with arbitrary unbounded approvals. The delayed argument of 8119391582 also excluded uniformly bounded incoming families in a different price. This proof instead tracks the specific offers of a bounded opposite arm. It concerns periodicity and disjointness and makes no analogous assertion about all such price families.

## 2. A closed driver that never quotes its inputs

Use t₀ and successor s of heights §3 to take literal indices u₀=t₀, uₙ₊₁=s(uₙ), with no index reductions. Any ordinary numeral can also produce this syntax by iteration up to β. For a closed c, with c inserted as one expression, set

    A_c = λk u t.Ω c V(c,k k (s(u)) t) Dec(u),
    Zₙ(c,t) = A_c A_c uₙ t,
    Sₙ = Dec(uₙ).

There are three weak head steps giving literally

    Ω c V(c,Zₙ₊₁(c,t)) Sₙ.                                         (2)

The tag is the last supply and is passed as a whole. Abstracting c, the index and t gives a single closed map. Dec computes a closed term from the **number n alone**, without c or t. Its target for some rₙ will be

    D(rₙ) = (λw₁ … w_{rₙ}.P) I … I

with rₙ arguments and all w's unused. D(0)=P. Each Sₙ will reduce to D(rₙ) and hence to P. The usual finite interpretation of a numerical syntax output suffices. No protected price is needed in this construction.

We use ordinary parallel β rounds ⇒, including idling. Write (p,q):x~y for some x ⇒ᵖ T ⇐ᑫ y. If (p,q):x~y and (i,j):y~z, then (p+i,j+q):x~z by the rectangle. Advancing x by k rounds yields (p,q+k) to y. In particular advancing x by an arbitrary finite amount while forgetting the right length keeps p.

**Terminal bound.** No reduct of P is of the form U I. P itself has last operand B≠I. Its first contraction gives H P with H a zero as in retained-key §1, and every subsequent reduct still has last operand a reduct of P, itself a zero. Such a term cannot be I. But an expression with r trailing I operands still has at least r−1 of them after one parallel round for r>0. Only the innermost of the r applications can initially have an abstraction as operator, and I is normal. Consequently

    (p,q):Sₙ~P   implies   rₙ ≤ p.                                  (3)

First advance Sₙ to D(rₙ), without changing the left budget. This reasoning does not need a bound on the decoder's own reduction length.

## 3. Which right-hand terms suffice?

Start at a=0 in the ordinary case, a=1 with (1). Call x eligible at n≥a if one of the following c.e. conditions holds.

* For some d and positive l, x =β F_d^l(x).
* For some m<n and closed d,t, x =β Zₘ(d,t).

Only closed x are used. No x is eligible at n<a. Finite proofs are checked against the actual installed syntax. Given eligible x, choose by deterministic dovetail a witness and a comparison

    (i,j): x ~ F_d(y).

In the first case take y=F_d^(l−1)(x), itself periodic. In the second take y=Zₘ₊₁(d,t), using (2) and Sₘ →* P. This uses delivery only for m<n. One may simply enumerate the required joint certificates in a fixed order. Word y is always eligible at n+1.

For every budget b form the finite list O(n,x,b) of second components z of **all** occurrences of the literal form

    v [e,z],     e and z closed,

in the bodies of all b-round reducts of V(d,y), with v the outside list binder opened fresh. Check occurrences also under binders, interpreting their indices correctly. Finite branching of ordinary parallel reduction gives an algorithm. Two facts:

1. Every z on this list is eligible at n+1. By heights §4 the occurrence is the original wrapper, in which case y →* z, or a print. This holds under pending index supplies by filling pending parameters with literal iterates of s. Closedness of the observed pair makes the filling irrelevant. The raw program at the resulting actual index reduces both to this pair and to its delivered literal answer. I cannot join a pair. Pair projection gives z convertible to the corresponding second component. An ordinary end is fixed in some row. An exceptional end in (1) is at index 0 or 1, each less than n+1 because here n≥1.
2. If V(c,w) ⇒ᵖ T ⇐ᵇ V(d,y) for closed c,w, then **w ⇒ᵖ z** for some z on this very finite list. On the left mark its single old wrapper. It survives once at v in every reduct by the exterior invariant of heights §4, with neutral pair head. Each parallel round induces at most one round in w. In particular a supply substituting a linear wrapper carries the parallel reduct of its argument without acting on it a second time. No substitution into the exterior changes its closed payload. Thus the literal marked pair in T, which is on the other side too, supplies z. Neither path was finished to some later normal shape.

These facts require no recognition of the source of a wrapper by the algorithm. It can take all the indicated closed occurrences. In particular it need not decide whether a specific proof will or will not use a raw end. The first fact, including the case of an unfinished print, guarantees that the later searches halt.

## 4. The table and the diagonal

An item at stage n is (x,p,q) with x eligible there and p,q any nonnegative integers. The item is a match for c,t if (p,q):Zₙ(c,t)~x. Its children are all the items

    (z,p+i,0)   for z in O(n,x,j+q+3),      cost of this item = p+i,

with i,j from §3 for n,x. The cost p+i is assigned to the **parent** before any choice of z. By §3 these children are eligible, whether or not the parent is a match. If it is a match then

    rₙ ≤ p+i                and some child is a match for c,t.          (4)

Indeed use the rectangle and the three steps of (2) to get (p+i,j+q+3) from that display to F_d(y). Split at Ω with the same two budgets. At the terminal use (3). At V use the exact second fact of §3. The next comparison is already at a literal endpoint on the right, with q reset to zero.

For every h, build a table with levels n=0,…,h. At level n start all items having a code ≤h that includes n,x,p,q and a finite proof of eligibility there. Common effective coding and exhaustive proof search suffice. Also include all children of items at level n−1 for n>0. Repetitions are harmless. Set

    rₕ = 1 + sum of all costs at level h of this table.

No test of a match is used. **Totality** follows by strong induction on h. For each of the finite tables, the only proof search required for an eligible item at n≤h is that for the step to F_d(y), given that some eligibility witness exists. It terminates by §3 since every earlier-index call used to justify it has index <n≤h. Eligibility of the children does not use any delivery from Dec at n or later. A literal proof or finite parallel computation may mention such a decoder or do bounded work in its syntax. It never waits on the completion of that computation. In particular Sₕ need not be run to set rₕ.

Use the actual fixed program indices for these operations. In the existing list one needs just the numerical self-reference of Dec to write the Z-templates in proof checks. With (1) take numerical self-reference of the list sides and Dec together. The list programs still compute literal answers by finite operations independently of the success of Dec. In particular an occurrence of (1) is delivered **as syntax** without asking the displayed Z for its terminal. The ordinary admission tests check finite proofs, with bounded negative tests if used. Thus the raw delivery needed for eligibility is available unconditionally, and does not invoke the induction hypothesis for an index not yet treated. The output D(rₕ) is finite syntax constructed directly. The resulting program on uₕ reduces to that term. This proves totality of all the required uses of Dec.

Suppose Zₙ(c,t) is β-equal to some x eligible at n. By confluence there is an item witnessing the match. Choose h at least n and at least a code for that item with an eligibility proof. It starts at level n of the table for h. By (4) a match reaches level h, where **every** cost is strictly smaller than rₕ. This contradicts (4). In particular all comparisons with earlier levels are excluded, even when keys and tags are different, and no Zₙ at n≥a is periodic at any key.

## 5. Recovering a tag from an equality

Equality of any two displayed states forces equality of the keys by (2) and cancellation of the zero-headed applications. At the same level it therefore suffices to compare states at the same literal c by congruence. First consider n≥1. For a common reduct W of Zₙ(c,t) and Zₙ(c,u), factor each path to **that endpoint** into weak head and internal work. The head prefix either stops before the last supply or takes all three supplies.

* Before the last, W has the form L t′ with t →* t′ (or similarly for u). L has an abstraction reduct because the operator of the remaining tag can reach a lambda by the unused prefix and internal work preserves this by confluence.
* After the last, W is a reduct of (2). The operator at its outer application is a zero.

Mixed stops are impossible. If both stop before the last, read the last operands to get t =β u. If both have passed it, use the common reduct of the V terms found literally inside W. In it mark the old packet from the first side. It cannot be a print on the other side. Its second component comes from Zₙ₊₁(c,t), which by §4 cannot be convertible to any ordinary printed end or to (1), since n+1≥2. Thus it descends from the other old packet and gives a common reduct of Zₙ₊₁(c,t) and Zₙ₊₁(c,u) **strictly smaller than W**. Induction on the size of W, with n allowed to increase, proves t =β u.

## 6. The kernel, the first level and the components

Here are details independent of any supposed separation. F_d(x)=βF_c(y) forces d=βc. For F_c(x)=βF_c(y), if x and y differ, both old arguments have to match prints in the common V reduct. Otherwise direct projection equates them. Ordinary approved ends at equivalent keys are all β-equal to b(c). Indeed the approved iteration is a fixed point by the written comparison and the literal link identifies its F-image with the default's, by the front/back calculation of heights §2. The old-versus-print comparison includes the key and thus uses *only* ends at the correct key class. This proves injectivity in the ordinary case and off K in the variant.

In the special row write J₀=Z₀(K,I), J₁=Z₁(K,I). We know J₀≠βJ₁. The special link makes F_K(J₀)=βF_K(J₁)=βJ₀ and J₀ fixed. The only possible inputs in a collision are now b(K), J₀, J₁. The first two are fixed and have the same image only if they already agree. If b(K) has the image of J₁ then b(K)=βJ₀ as well. This gives exactly the fibre claimed in §1. The proof does not decide the equality of the two fixed names.

At n=0, apply the kernel result to F_c(Z₁(c,t)) and F_c(Z₁(c,u)). Both inputs are nonperiodic by §4 so neither is J₀. Hence equality implies equal inputs and then t=βu by §5. This proves the full reflection. In the special row Z₀(K,t) with t≠βI is also nonperiodic. Its preimage Z₁(K,t) is outside the double fibre by §5 and §4. A periodic output of period l would also have preimage F_K^l(Z₁(K,t)), forcing that input periodic.

Only J₀ and J₁ map to J₀. Every later point of that chain has a unique preimage, namely its successor in the enumeration, because the only doubled output is J₀. Thus its entire component is as stated. Outside that component the action is injective and no point maps in or out, so each remaining component is a cycle, a one-sided or a two-sided shift. The ordinary case is globally injective. For the one-sided shifts take all distinct normal Church numerals, each outside the image since every image is a zero. For the two-sided shifts use the terms in §1 with pairwise inequivalent normal tags other than I. They have arbitrarily many predecessors and no positive period. In the special row they cannot lie in the exceptional component, by distinction of levels and tags. If any two of their forward orbits meet, cancel the common power by injectivity on the complement. If one initial term maps to the other in k steps, it equals the latter's unique k-th predecessor, impossible for k positive by §4 or for k zero by tag reflection. Countability supplies the matching upper bounds for the two shift counts. This argument makes no assertion about the number of cycles.

## 7. Evidence and limits

Lean 4.33.1 by stdin, Diagonal.lean with warnings as errors, checks the literal delayed spine, the rectangle with two lengths, Stage.before, Table.move and Table.avoids over finite lists of actual items. The latter uses Table.Ready for coverage and the construction of the limiting number. Tags.reflectPositive checks the common-reduct argument and the last-supply split for every positive n. Inputs include Clear P, the exposures and delayed deliveries, Table.exactOld and legal, and the precise list endpoint comparison in Reading with Good. Axiom reports use only propext, Classical.choice and Quot.sound. The template invariant, computable search, self-reference and final action classification are ordinary arguments. The earlier Single.lean is the simpler two-supply instance without the tag. Elaboration corrections included an implicit zero binder and an accidentally shadowed tag in the parameterized version.

Deterministic controls.py on Python 3.12.5 uses de Bruijn syntax. It checked 2366 bounded stack endpoints with a mock retained head, 30 unfinished list endpoints with a finite mock list and 160 three-supply drivers, retaining the exact last tag before each supply and literal delivery after. No inference for unbounded list behavior from these controls.

The comparison cannot exclude J₀ against a fixed opponent by (4). At the first stage the reset can offer exactly J₁, whose index is one rather than strictly less than one. A limitation of the method is not itself a merger. No positive lower bound greater than one on the total fixed count has been obtained.
