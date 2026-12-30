# Unbounded prices without augmenting the tester

27 December 2026. C0 local, issue 150 comment 8118975809, base 2d6fe3160a8816a06a16f183d0a870122a509a89. All statements use finite untyped terms up to renaming, reduction under binders, and pure beta. The numerical installation and the list arguments are ordinary, with the separate formal checks in §6.

## 1. Statement

Use the single five/three list and terms of heights §§2–4 including its reviewed tail rule. Set I=λs.s, δ=λx.x x, Ω=δδ, [d,y]=λh.h d y, V(d,y)=List([d,y]), F_d(y)=Ω d V(d,y) P. Use the actual B=λx.x M x D I (x x), P=B B, H=B M B D I with D in that installation, K its arbitrary closed tester. The approved ends are [d,F_d^(N+1)(x)] and [d,b(d)] at that address for N≥0, with b(d)=R_d R_d and R_d=λz.F_d(z z). Inert ends are I. Use protected delivery of the actual packets. The selector and the markers are unchanged.

At a redex L N, charge when some single closing substitution of all exterior names (surrounding binders included) makes L,N both beta-equal to B. A parallel beta round costs one when it selects at least one such source redex, zero otherwise. Call price-zero steps protected. Write d(U,W) for minimum price on U's arm to a common reduct with W, unlimited on W's arm, infinity if none. This is the price of 8117629289. Use its substitution and rectangle rules, including arbitrary advance on the left and protected advance on the right, plus price factorization at the exact endpoint as in 8116790629. See also 8118465707. A price bound allows arbitrary uncharged work.

**Result.** There are explicit, pairwise inequivalent closed normal keys D₀,D₁,… . Whenever even one approval has key beta-equal to Dₙ, one can construct a closed Tₙ with

    Tₙ =β P,                d(Tₙ,P) = n+1.

The actual approved spelling of that key can differ arbitrarily from Dₙ. The ordinary v2 schedule supplies such an approval for every n with Dₙ ≠β K, hence with at most one exception. More generally, under any restriction keeping the same list, if only finitely many of the Dₙ have approvals then the rows of infinitely many of these normal keys admit closed injections of the entire beta quotient into their fixed classes. Thus off-key uniqueness forces arbitrarily high prices to P, **for any K**. No requirement about the price of the fixedness proofs used by the approvals.

## 2. Two pending supplies

Take E=λp q r s t.I so B E →* I by protected steps, and write v for a free letter. Define

    L₀ = λr.v r r B                     R₀ = λr.v B r r
    Lₙ₊₁ = λr.v r ((r E) Lₙ B)           Rₙ₊₁ = λr.v r ((r E) Rₙ B)
    Aₙ = λv.Lₙ B                        Cₙ = λv.Rₙ B
    U₀ = v B B B                         Uₙ₊₁ = v B Uₙ
    Dₙ = λv.Uₙ.

The normal halves of each pending redex ensure that its first contraction is a whole beta step, even at open v. This step is charged. At level zero put v=λa b c.B b. At a positive level put v=λa b.B a. The resulting operator reduces to λr.B r and then to B using its actual leading binder. The operand is B. At a positive level the result reduces to v B (Lₙ B) or v B (Rₙ B) with just the protected B E computation and one I application. Hence both Aₙ and Cₙ reduce to Dₙ at price n+1 and Dₙ is normal. The different numbers of two-argument nodes before the final three-argument node distinguish these normal forms.

For **every** term Q, even allowing different reductions of Q,

    max(d(Aₙ,Q),d(Cₙ,Q)) ≥ n+1.                                       (1)

Q can have extra free variables, or be closed as in the formal version. If Q reaches two abstractions, factor both paths at their first binder. The deterministic weak head prefix is the same. Hence the two body comparisons have one source for the Q arms. At budget zero both initial supplies at level zero remain literally pending. Here is why they cannot have one source.

### Crossing at the middle operand

Suppose W reaches both (λr.v r r B) B and (λs.v B s s) B. Factor both paths into weak head followed by work below the spine. The two stopping positions on the deterministic weak head path are ordered. They cannot coincide, as that would require the same body to have two different normal forms. Write the earlier position as (λr.N(r)) d, where d →* B and N(r) reduces to one of the two normal triples with its r open. The later target must be obtainable from N(d).

Follow the weak head of N(r) up to its neutral v display. Substitution of d preserves this path and cannot take it further. Thus the later supply comes from a whole contraction (λs.M(r,s)) e(r) before that display. To see the claim even for a nonnormal d, expose those open head steps in order on the path from N(d). At each step either the desired target is already obtainable below the spine or that step can be taken. In the first case the open redex must be at the whole term, since no other head step has an abstraction as its immediate operator after substitution. The display itself cannot provide the later supply, since it is headed by v. Consequently

    M(r,e(r)) →* earlier triple at r,          M(d,s) →* later triple at s.

The head of M with both variables free must reach v. The two tests force some variable head before any substituted argument is used. It cannot be r, which remains free in the first test, or s, which remains free in the second. An abstraction or any different variable is excluded by shape. The three arguments are now compared separately. In the middle position the same term m(r,s) must give r and s respectively. Its open head is either r or s, with no arguments because that head survives bare in one test. Bare r fails in the second since d reaches an abstraction. Hence e(r) →* r. At the position which changes from B in the first test to s in the second, the head cannot be r because that would give a neutral in the first test. It must be bare s, forcing e(r) →* B. This contradicts confluence. Both orientations have such a position.

### Arbitrarily many intervening gates

For budget n+1 and a pending layer above level n, force the first contraction on each arm. If not yet fired, the endpoint was still literal, so extend the common-source arm over that contraction, leaving n rounds available below. If already fired, at least one was spent. Advance the resulting left terms to v B (Lₙ B) and v B (Rₙ B), using the left rectangle. The two common-source reductions to neutral v spines share the same first head display. Project to its last operand to get a new common source for the two level-n pending terms at budget n. This proves (1) inductively. There is no assumption of a uniform direction on the two paths out of the source.

## 3. Inserting the two spellings into one finite reduct

Choose an actual approval at key d =β Dₙ. From P go to Ω K V(K,P) P. Make one front step at each level down the child retaining the old packet until the chosen level. At that level make a front and deliver the newly created token. The result has a distinguished packet [d,F_d(Y)] with Y=F_d^N(x). Leave all other positions in this finite expression unchanged. In this packet alone substitute

    [Aₙ, Ω Cₙ V(d,Y) P].                                              (2)

The resulting whole term is Tₙ. The two exact occurrences replaced are the first projection of the pair and the first argument of Ω in its second projection. No other copies are changed. This is external syntax construction. The price upper bound n+1 follows by taking the two normalizations in parallel. The comparison arm from P advances the two d independently to Dₙ by confluence and normality. The same method works at a back, after the default opening.

## 4. Every possible partner of the distinguished packet

A join to P must take at least one step at P. Its operator is initially a lambda whereas the outermost operator in (the whole) Tₙ is a zero and stays one. That first step yields H P. Advance this on the right to Ω K V(K,P) P by protected steps as in 8117629289 §4. Split the Ω spine to compare the lists at the original left price.

Here the selected packet is in an already expanded finite tree. Its head wrapper persists. For precision, extend the exact one-sided slot reading of 8117629289 §4 to a stage with **any finite prefix of tail children**, one designated token at any node, and the original list on the right. At the current stage, factor each path at its precise weak head stop, retaining the price for below-spine work on the left. The complete steps at that stage prepend a front, moving the previous token once into the first child, and leave all older tail children in order. Use actual successor iterates, without normalizing any pending index in a comparison. At a stop before the last supply, the current tail argument is exposed separately, whether or not its operator is a lambda. If the mark is in that tail, descend there. If the current token is marked, either both current arguments are exposed by splitting the preceding application, or both waiting operators are lambdas. In the latter case open them at a new name. Their bodies are stages with the chosen token in the first child and an open final tail. One has descended to a proper subterm of the common endpoint in all cases. To clarify the split before the last supply, after zero through three of the five head steps the operator of the stage is an application carrying the current argument. After four it is a lambda. Internal work at that stop cannot contract on this spine, on either side.

A tail with the mark in it has a stage child applied to a further tail. Such a child cannot reach a lambda. Its head walk keeps taking whole stage blocks. Opposite it a bare tail variable is impossible and a back generator must have reached its split. Before the split its operator with a supply remaining could still reach a lambda. This is impossible at an application of an actual child to a tail. After the split take the enclosing application apart and follow the part with the mark. An already advanced child in head position causes no difficulty, since the *entire* path from the child applied to a tail preserves that application. The same applies to the exposed child of an expanded back. This gives the induction on the joint endpoint, with the marked position retained through the initial finite tree. At the matching neutral wrapper the restricted left price still applies. Open pending names can be closed, since both selected token sources are closed. Mixed stops use the actual operator shapes, not a reconstruction from the eventual beta classes of slots.

It follows that (2) faces an old or raw item on the right. Deliver the raw by protected steps. I cannot match a pair. The first component of the resulting pair is some d′ and the second is F_d′(u) or b(d′), or in the old case P with d′=K. The default opening is protected since the body of R has Ω head. For a second component P apply the same forced first step and protected advance as for the outer P, now against Ω Cₙ V(d,Y) P. Pair projection and zero-spine splitting therefore yield both comparisons

    d(Aₙ,d′) ≤ i,                  d(Cₙ,d′) ≤ i

from any initial left budget i. It is essential that one and the same **spelling** d′ is available at the start of those two right paths, not just convertible outputs. This remains true if the two copies have been reduced differently before the join, because protected delivery is projected against those very reductions and supplies the whole original packet as the new comparison source. Equation (1) gives i≥n+1.

The same reasoning applies to a comparison of Tₙ with Tₘ when m≠n. On the right keep track of the single changed packet too. All unmodified packets work as before. If (2) meets the modified packet of Tₘ then Aₙ =β Aₘ, impossible by normality and the distinct D's. In particular

    d(Tₙ,Tₘ) ≥ n+1      for m ≠ n.                                   (3)

The upper bound to P used a particular path out of P and does not give the same upper bound in (3).

## 5. Which keys are available?

In ordinary v2, if Dₙ ≠β K, submit b(Dₙ) and its literal one-step proof. The negative key test can never reject it. For arbitrary restrictions, Dₙ has the form Γₙ(B) of 8116790629 by replacing each displayed B in Dₙ with r. For n positive project the first field with λx y.x, and for n zero use λx y z.x. Applying B to that projection result gives p with λr.p Γₙ(r) =β B. Thus if no key beta-equal to Dₙ is approved, the zero-price hypothesis of the previous result is vacuous and the whole closed quotient injects into that row. In particular under off-key uniqueness at most one n can lack an approval. For a total computable list one can find an index with key reducing to Dₙ whenever one exists by dovetailing. To produce arbitrarily large successes even without knowing the possible exception, search adjacent n and n+1 together.

## 6. Status and boundary

Lean 4.33.1 by stdin, warnings as errors, Locks.lean. Currency.cross excludes a common predecessor of the crossing redexes even at an open variable with an arbitrary normal abstraction. PairedKey.closedTwin checks (1) on real closed syntax at identical budget n, including the two different paths of an arbitrary closed source. Smaller budgets pad to n. Setup requires normal B,E, an actual abstraction B and B E →* I. PairedKey.joint and sharedNF give the common beta class and its normal representative. The reports use only propext, Classical.choice and Quot.sound. The literal instantiation of B and E, the upper price schedule, distinctness of the normal forms, the list proof and its effective control are ordinary. No Lean theorem about a completed numerical installation is asserted.

The direct Python 3.12.5 de Bruijn control uses one mock five-argument and one one-argument opening with normal children. It checks all pending shapes and the closing witness and normal form in 80 traces at depths 1 through 20, and exhibits 38 common-source peaks with nested or disjoint sharing. Without the guard r E it demonstrates 31 collective openings in one round. The controls are deterministic, with no inference about arbitrary syntax from their size. Earlier code iterations corrected scoping of open substitution and elaboration details before the Lean run.

The simple proposal to carry these different keys by a stationary closed state has an obstruction. A sequence of uniform bounded-price transitions between different Tₙ is impossible by (3), even with unlimited work on the other arm. Changing a single parameter by a beta equality of bounded cost in a fixed context would give precisely that. Unguarded concatenation prepays all supplies, and literal normal halves of different depths cannot themselves be convertible states. Freeze that proposed transition. A growing sequence can still give an actual nonperiodic backward history, or a marker for a special link. The missing implication is how to exclude a reset to an approved *fixed* packet, without assuming that all backward histories are periodic. No conclusion on the main count.
