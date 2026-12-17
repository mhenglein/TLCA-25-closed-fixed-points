# How much of a partial printer must a depth test read?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818637569) · [Price](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818826938) · [Partial tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818951531) · [Exactness](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7819018917) · [Review](../reviews/bounded-reading.md)

One can decide each bound L ≤ m of [Nested cuts](nested-cuts.md) even for a printer allowed to wait forever before approving individual inputs. Charge for the time of approval and for the proof on the list side. During the tests at the first successful m every new activation used in a supplied comparison has padding **strictly less than m**. More precisely, when testing the input of an instruction of padding N, every branch pays

    sum of squares of activated paddings ≤ (b + m − N + 3)²,

where b is that input's reverse proof price. There is a total computable bound on the size of a witness for each accepted query, including every true query in the range (5), when the size of the installed program, the original certificate and the depth budget are bounded. This includes the work on the other side of the comparisons.

The square estimate applies to the particular reference paths in the search. It says nothing about the duration of arbitrary β computations in the tested term. In particular, one cannot infer invariance of the answer under editing an unevaluated part of the printer. The program syntax itself occurs in the terms. Also, for large m a test may still activate the instruction it started with. We do not get a contradiction from strict decrease relative to m. [TLCA 25](../research/problem.md) remains open.

## 1. Programs that can wait

Use the [normal generators, S and shared terminal P = D D Q](nested-cuts.md#1-the-list-and-the-new-terminal) with all names as there. Work in pure β. Write δ(W) for least display depth and ρ for the minimum among raw prints. Count parallel β rounds, including idle rounds, using the [directed budget](../formal/FrontierResearch/Directed/Budget.lean). A display of depth zero is a reduction to P. At a positive depth take any wrapper in a finished list field and continue at the payload. Keep enclosing names free. All reductions between choices are unrestricted.

Take an arbitrary partial computable program on addresses j ≥ 0. On success it supplies a closed input x and a proof

    x →* T ←ᵇ B[x].

Here b counts parallel rounds from the literal field to the join. Count a finite s of external steps to first success, with a fixed machine convention. Malformed answers can be treated as no approval. Verify the finite proof against the actual syntax, using [the same effective installation](nested-cuts.md#5-a-computable-test-for-the-threshold). The default back is always successful with x=S, b=0 and s=0 by convention. An unapproved front need never activate. For a success put

    N = j+s+b+10,       Y = Bᴺ[x],       h = N².

Write Aᵧ for the normal guarded code of Y. Keep the ten literal layers B¹⁰[M I] on **both** sides. As before M has the outer guard t I at a variable index, and can execute any specified program at a supplied numeral. Require two behaviors.

* On a success M reduces to the expression obtained by taking I under h unused binders, supplying h successive arguments I and then supplying Aᵧ.
* Otherwise M has no abstraction reduct.

To implement this, first run the external machine with a counter and verification of the returned certificate. Only on a success dispatch to the forward syntax decoder with the code of the entire specified expression. Use an ordinary head-strict simulation, for instance the [two stack program](proof-bounds.md#2-a-machine-that-keeps-the-invariant) with a final branch handing the output stack to the interpreter. Prior to that dispatch a nonterminating run has no weak head form. The outer t I guard permits a normal implementation by guarding the applications under the index binder. Equivalently give every introduced identity guard t I to the head computation when needed. Each such finite delay peels to I, and a divergent simulated head run cannot expose a binder earlier. The displayed h-fold delay is manufactured **after** the counted simulation. Its own running time is not included in s.

Usual address normalization may precede any of these reductions. When a call on an unnormalized address reaches a binder, the normalized version has a binder reduct as well by confluence. The h-fold delay is independent of the representation of the numeral.

## 2. The numerical threshold and the promise at a root

Call a failed raw print a stall and write it B¹⁰[Z], where Z=M I has no abstraction reduct. Every successful instruction has x=S **modulo β**, by the link with the back and the supplied proof. The same link gives B¹¹[Z]=S for every stall. It need not give B¹⁰[Z]=S.

Put L equal to the minimum of N+δ(x) over **successful** instructions, with infinity allowed. We still have

    L+5 ≤ ρ ≤ L+10,         δ(S)=ρ+1,         P=S iff L is finite.         (1)

For the inequalities use the [ten-layer argument](nested-cuts.md#5-a-computable-test-for-the-threshold). At a finite raw minimum the ten choices are forced, since a departure gives a shorter raw display. Thus the decoder has a binder reduct and is successful. Normalizing M to Aᵧ then spending two parallel rounds loses at most five choices in total, forcing the N further old choices. This uses no fixedness hypothesis on other raw slots. Each display from S stays within the classes of S and Bʳ[Z] for stalls with 0 ≤ r ≤ 10. Indeed at S or at such a power with r>0 use a finished join to compare each slot with the literal old slot or a new print. At r=0 there is no display. All those classes go to S in at most eleven applications of F, so a display ending at the fixed P gives P=S. The other direction uses the cofinal openings of P as before.

For a class X say it has k guaranteed levels if k=0, or it has an abstraction reduct and every choice in every finished field on it has k−1 guaranteed levels. In this argument the classes in question at positive k have actual finished representatives. By the same reading, every fixed class has four guaranteed levels. So does **any** Bʳ[W] with r≥4. Induct on k up to four, using that a new print has ten literal levels and that at a fixed class the old choice is again fixed. In particular the [root test](nested-cuts.md#2-the-root-test) terminates on every spelling with these four levels. The proof needs exactly the binder demands through the first four activations.

## 3. A price which survives a different order

Suppose M I reaches R in r rounds and its final application fires. Write the path as an operator prefix taking i rounds to a binder, followed by j rounds from that binder applied to I, so i+j=r. The second part includes the firing round. This decomposition holds even when other redexes in the body are contracted in that round.

The program has succeeded. There is a common continuation

    R →* T ←ᵏ Y,                  k + N² = r.                           (2)

Project the i-round prefix over the prescribed preparation of M. The [rectangle](../formal/FrontierResearch/Directed/Budget.lean#L47) gives i rounds from the prepared program to a reduct of the binder. To obtain any binder, that program must first consume h=N² identity arguments. At each step there is only one redex, on the spine. A nonidle parallel step removes one binder. Thus i ≥ h and I Aᵧ reaches that binder reduct in i−h rounds. Append the final operand I. Combine this comparison with the j-round suffix by the directed triangle inequality. Advance I Aᵧ I to Y on the charged side by another rectangle. This proves (2), allowing a new common endpoint. No claim is made that the supplied computation ever contains the prepared program.

The [stdin proof](../experiments/bounded-reading/trace.py) checks (2) with actual terms and Red, Rounds and Compare for arbitrary h and normal code given the preparation and decoding paths. In particular s ≤ r and j of the **address** is bounded by r too. The instruction can be read by bounded simulation at this point. Below we use j for the address only.

If instead the last operand stays in place, we have R=M′ I. An early spelling W reducing to R cannot have a display of depth d with

    max(1,d)+5 < L.                                                    (3)

A display forces a binder and hence success. For d=0 first open P and take its old input. Factor W →* M′ I to its outer application stop, leaving operator and operand reducing separately to M′ and I. A positive display requires the binder so can also start with this head prefix. M′ normalizes to Aᵧ by confluence. The simultaneous normalization and two decoding rounds give a display at Y of depth at most max(1,d)+5. Its N old choices are forced by (1), contradicting the definition of L. This is a reason to reject short queries at such a leaf without waiting for the program.

## 4. What if a root test stalls?

Here is the extra point needed to make an exact test near the end of the ten fields.

**Lemma.** If W has any display at depth at most three, every candidate stop in the root test at W can be settled. This holds without a promise of four guaranteed levels.

Extend a depth-zero display by one old choice if necessary. Suppose one stop fails to settle. The finite tests then supply at that stop partial normal components D,D,Q with holes having no weak head form at their local names. Write C for this damaged application. The stop is on the weak head route to the first binder. By factorization there is a positive display of the same depth d ≤ 3 from the stop before the internal work producing C.

By the [two traversals](nested-cuts.md#2-the-root-test), C reaches

    Bᵘ[Z],                    0 ≤ u ≤ 3,                              (4)

with Z admitting no abstraction reduct. More precisely a surviving hole is confined to the recursive call or the passive operand at every successful activation. The first blocked call can be taken as Z, without reducing to the blockage. It is closed relative to **the new field names**. It may have other free variables. Marking the holes by a second inert unary constructor throughout the activation leaves all these marks in Z. A hole cannot supply a binder even on substitution. Its no-weak-head property is preserved by reduction and substitution, by following the divergent operator path, which never consults an external variable.

### Projecting to partial normal components

Box the operators of just the two outer applications at the stop as in [Normal inputs §1](normal-inputs.md#1-a-projection-for-any-literal-target). The reductions to the partial components are internal. Lift the reduction to the positive display. The [common reduct projection](normal-inputs.md#keeping-an-arbitrary-common-reduct) gives an endpoint E reached by internal steps from that decorated display and by internal steps followed by crossings from boxed C.

On the C side start the second marks on its holes. Outside them boxed C is internally normal. This property persists to E. Indeed an internal step can only occur inside a marked hole. At a crossing outside, the result and the inserted argument have root boxes, so no new internal redex is created outside, just as in the ordinary projection. The contents of a marked hole may receive substitutions and take any internal or crossing steps. Their erasures still have no weak head form. In particular a crossing cannot need a binder furnished by a hole. After erasing the first boxes we have a genuine reduction from C to the erasure of E carrying these second marks.

Independently, on the display side mark just the old D D of its terminal as in [Nested cuts §3](nested-cuts.md#3-the-terminal-in-a-normalization). We distinguish the two cases of its decoration.

* **Bounded openings.** If the first blocked generation is j≤3, the erasure of E has a display at depth d+j. In the terminal calculation some earlier marked generations may still be present. Unroll each to the blocked generation, by ordinary steps after erasing boxes. Equivalently in the finite expansion argument replace generation j by a fresh z and each earlier generation by the indicated body leading to z. The closed terminal's internal reductions are independent of the d old wrappers. Join openly to Bʲ[z Q] and restore D D, finishing the exterior. Hence C has a display of depth at most six.
* **Unbounded openings.** Every surviving old self-application in E must be inside a second mark. Each such D D would otherwise be an internal redex by the unblocked-generation calculation. Marks inside either half could not hide that redex by supplying a binder, and neither half of the old call can change internally. After erasing boxes join the two reductions from C, to E and to (4), with the second marks retained. This uses ordinary confluence with an inert unary constructor, allowing work inside. On the E continuation the old self-applications can still be tracked in the erasure. They remain inside second marks since those cannot supply a binder. On the (4) continuation all second marks are inside copies of a reduct of Z. Indeed the old wrappers keep that payload whole and no substitution enters Z from a new field.

The latter case is impossible. Continue from the join to cofinal waves of the competing display, tracking its closed self-application. For clarity use a constant for D D with a sole step to its body containing the constant. Its marked full development has the parallel triangle, as in [the interval proof](nested-cuts.md#6-an-operator-with-a-conditional-count). The canonical waves carry this mark at the terminal. Yet after (4) any surviving mark is still inside an abstraction-free reduct of Z closed relative to the u enclosing field names. Such a reduct cannot enclose this selected D D. The applications D D and D D Q and the selected field binders all admit abstractions. Every intervening ancestor between a binder and its selected payload contains that field's local head a free. More explicitly, a surviving whole Z in the completed display is reached through its original u protected wrappers, possibly with exterior copies. A copy enclosing the selected mark must be on that same path. Trace the u original wrappers from the root. At each step a surviving holder on the marked path must be the selected wrapper of that field, by its permanent head and the right edge into the selected payload. The copy of Z cannot include a free reference to a binder between it and the root, since it started free of all enclosing local names and no substitution enters it.

In the bounded case apply the [nested cuts](nested-cuts.md#4-all-earlier-operands-at-once) to (4), extending through old P choices to depth u if necessary. The target payload is Z. No early ancestor of Z has a display by confluence. Thus some fresh print has a display of depth at most 6+3−1=8, contradicting (1). For u=0 the contradiction is already the abstraction-free root. This proves the lemma.

## 5. The search and its cost

Maintain an input W, a reference X and a supplied join

    W →* R ←ʳ X.

Start with a certified fixed input x, X=W=x and r=0. Here are the reference forms and the rules. Whenever a payload is selected from a supplied comparison, use the **early** operand W′, before its independent completion. Keep all enclosing names free.

* At a certified fixed reference X use its b-round comparison from B[X]. The triangle gives a join from B[X] at r+b. At a literal reference B[V] use that field itself at r. Continue the join to [the cofinal waves](proof-order.md#1-the-two-index-schemes) from that field. Use as many waves as the available rounds. This is a finite calculation by parallel development, or search for the guaranteed further reduction on W using the computable reference endpoint.
* Read every supplied old or new slot. The original input is a reference, with at most the available rounds inside. Each new slot starts at a raw B¹⁰[M I], with at most that many rounds inside. The cofinal waves normalize the index at installation, and use full parallel development inside old payloads without exterior block completions there. Consequently these bounds hold on the actual payloads. Each early W′ reduces to the specified payload and comes with the required join. In a literal chain count down the remaining layers. After the last layer of Bᴺ[x] the reference is the certified x.
* At M I inspect its supplied reference path. If the final application has stayed in place, give a negative answer at this leaf, justified for short queries by (3). Otherwise use (2), obtaining reference Bᴺ[x] with budget r−N². The program has succeeded by step r, and the required continuation can be found by finite proof search. This transition consumes no depth. It cannot repeat immediately since N≥10.

### Deciding a root without the full promise

At a fixed reference, at Bᴺ[x] during any of its countdown to x, or at a raw reference with at least four literal layers left, use the ordinary root test. For the remaining cases after the leaf rule there are one, two or three literal layers before M I.

First look for a short witness. If W reaches P it also has a display with one choice. By [the exact early choice](nested-cuts.md#4-all-earlier-operands-at-once), applied to the first comparison above, some supplied early operand reaches P itself. The fresh alternative would give a raw display at depth at most three. Thus try the root at every early slot. A new slot has ten guaranteed levels and can be tested immediately. The original slot has one fewer literal level, or gives the leaf rule and possibly the new reference Bᴺ[x]. A negative leaf cannot miss a root since max(1,0)+5 < L. This recursion stops after at most three choices. Only exact root successes at the references with four guaranteed levels are needed as witnesses.

Absence of a witness excludes the root. A witness gives a literal display at W of depth at most three, even if W itself cannot reach P. Now run the actual root test there. It terminates by §4. This last check is necessary.

### Depth k

Test the root first and recurse on all early operands when the answer is negative and the budget allows another choice. The leaf rule is as above. Every acceptance has an actual witness, and the test is complete for

    max(1,k)+5 < L.                                                    (5)

Indeed (1) excludes fresh departures in the exact early choice lemma at every step where a display of the required depth exists. The reference path to a pending M I excludes the last remaining discarded possibility by (3). The extra root searches are only for termination and do not reduce the subsequent depth budget.

For the numerical bound let b₀ be the initial reverse price. At depth n the budget r plus the sum of all N² already subtracted on that branch is at most (b₀+n)². Every available reverse price is at most b₀+n. This is true initially. An ordinary choice adds at most b₀+n to the total and the next square covers that. At an activation the new N is at most the square root of the available budget. Its b is at most N. Debiting N² preserves the total. This induction also applies during a preliminary root search, taking n ≤ k+3. It proves the announced estimate. There is no bound of this size on the uncharged path from W.

### Finite thresholds even with partial authorization

Proceed from zero up to m as in [the total version](nested-cuts.md#5-a-computable-test-for-the-threshold), stopping on a first success. At each trial bound l we know L≥l and always L≥10. Run the finitely many address simulations through l steps at j≤l. These recover **all** successful instructions with N≤l. Try the depth l−N at their inputs. Condition (5) holds because N≥10. This decides L≤m.

At the trial l the sum of squares of activated paddings on a branch of any one of these searches is at most

    (b + l − N + 3)² = (l − j − s − 7)².

In particular all activations on those reference paths are among the successes already known by external simulation. Their individual padding is at most l−7. Use the list of successes to read the data at a firing, without any further search for approvals.

**What is effective about the other side?** Fix an encoding. For any bound on the combined length of the partial program index and a written fixedness proof of the input, enumerate the finitely many possibilities. Syntactically verify the proof against the uniformly installed program. At any given depth budget run the above search on every valid instance. It always terminates, even without (5). For each positive test retain a genuine reduction witnessing the answer, reconstructing it by the indicated head paths, completions and selected descendants. Taking the maximum length gives a total computable bound on a witnessing path for every such affirmative query satisfying (5). It also bounds its parallel price. This argument would not follow just by enumerating programs promised to halt at every address. There is no assertion of a small bound or of a bound on all paths.

## 6. A self-reference permitted by this bound

For example at an address we can run a test of L ≤ m for an arbitrarily specified finite m **on the very same installation**, even if approving at this address is conditional on the answer. The theorem quantifies over arbitrary partial programs for the authorization. Compute syntax by the program recursion theorem and treat evaluation of the authorizer in the external simulations as simulation for a finite step bound. No subprogram for actual approval has to be invoked as a total oracle. The other searches concern finite syntax and are total by §§3–5, regardless of the halting set. If an authorizer first waits more than m of its own external steps before approving, its own output is not one of the trials tested at m. This does not exclude the code of that authorizer from reductions during those tests.

For fixed finite m one can enforce L>m by giving every success more padding than m. Likewise waiting for all smaller finite tests to fail does not prove the infinite conjunction. A key problem with a simple descent is numerical. Even with the new estimate the same instruction N can become available during its own test once

    N ≤ b + L − N + 3.

This condition can be strengthened as below. Earlier ones may be available much sooner. The strict decrease relative to L does not imply a strict decrease relative to N or to the remaining display depth. Working until a repeated activation appears therefore has no established stopping rule which proves separation.

**A sharper necessary condition.** If b=0 no activation is possible, since the budget never starts growing. Otherwise let B₀ be the largest reverse price encountered at an actual fixed reference so far, initially b. For 0<C≤3+2√2 use the quantity

    C B₀ + r/B₀.

A fixed choice increases it by at most one before any increase of B₀. After a debit of a² at a new activation the new reverse price is not used until a literal countdown of a layers has finished. If that countdown is abandoned for another raw print, give up that pending change of price. On completing it by old choices, an increase of B₀ costs, together with the debit, at most

    C(a−B₀) − a²/B₀ ≤ a.

Indeed the new B₀ is at most a in this case, the new denominator only helps, and C−1 ≤ 2√C gives the inequality. There was no intervening replenishment on those a choices. All abandoned or nonincreasing updates can be ignored in upper bounds. Thus the quantity just before any new debit is bounded by Cb plus the number of choices taken, excluding the ten preceding raw countdown choices which add nothing. Each such debit of n² at depth d therefore requires

    2√C n ≤ Cb + d − 10

by the arithmetic-geometric mean inequality. A repeat of the original instruction needs k ≥ 7 + 2√C N − Cb since d ≤ k+3. None of these inequalities exclude a repeat at an arbitrarily large depth.

One can also choose the serial charge to be any computable function H(N) ≥ N². In the square argument debit H(N) instead. For instance H(N)=2ᴺ with N≥10 restricts the padding of each inner activation to at most 2 log₂(l) at the tested threshold l. This changes the program. No uniform bound on l follows.

For arbitrary partial programs (1) remains valid. Coverage needs a further condition. If every closed fixed point outside P,S has at least one successful instruction with that input, the count is one for finite L and two otherwise by the links. The [old negative walk](nested-cuts.md#6-an-operator-with-a-conditional-count) with all its old requirements should not simply be assumed available. With a stalled front the auxiliary raw payload itself may fail to equal S. It suffices for coverage to exhibit a walk down the designated old slot using only certified fixedness at that slot, leaving the other raw slots unrestricted. The existing root test on that walk terminates by the four guaranteed levels. Any fixed x outside P,S supplies such walks of any prescribed finite length by joining each time to B[x]. This observation gives no proof that approving these new certificates is safe.

**Next question.** At a hypothetical first threshold, can one exclude a second activation of a previous instruction on the selected branch by tracing where the proof price was replenished? The computation at each length permits tests of this on the installed syntax. It does not justify replacing an unactivated program by a new one in a proof.
