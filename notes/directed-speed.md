# Exact prices of literal returns

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7834258842) · [First bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7834890998) · [Syntax](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7834942169) · [Failed extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7835046091) · [Rates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7835239048) · [Finite graph](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7835368132) · [Review](../reviews/directed-speed.md)

For example put B = λx y z.f(y x z x) and apply B to three copies of B. The three firings leave f applied to the very same term. The first firing at each new output needs the second argument of the preceding output. Its origins go back through the third argument, then the first. Different choices give actual fractional average costs. One example at this width is B = λx y z.f(x z z z). The prices of exposing 1,2,3,4,5,6 layers there are 3,4,6,7,9,10. The limit per layer is 3/2.

The [question about acceleration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/open-acceleration.md) matters because positive open rates tending to zero would give a fixed class of rate zero for every closed operator with finitely many fixed classes. A bound for a small **number** of contractions leaves open the use of arbitrarily long argument lists. Here is a calculation for any finite number of contractions.

* With a literal one-layer weak-head return, the whole price sequence is determined by the finite supply calculation below. The rate is the greatest ratio on a finite directed graph. This statement allows arbitrary intermediate pushes.
* When each pop has one fewer stack argument than its predecessor, including arbitrary projection handoffs, the spectrum at width a is exactly
```text
                 p/q,         1 ≤ q ≤ p ≤ a.                            (1)
```
  The first a+1 layers suffice. The first n outputs cost at least a+n−1. Unless the rate is a, **no** positive finite price divided by n attains the limit on this spelling. These statements concern literal returns. With just a fixed equation modulo β, even two events per layer permit an unbounded additional cost for [comparing the hidden state](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/rate-transfer.md#2-exact-rate-with-two-head-steps-per-layer).
* A particular self-copy of an argument closed apart from f is forced for **all** literal returns. The first bound in (1) uses how the pop that captures this argument feeds the next layer. Three events already falsify that particular inference when pushes are allowed.

These are ordinary proofs in finite untyped λβ. The [original count question](../research/problem.md) remains open.

## 1. Prices from a trace

Work with the only possible free variable f. Write P for a term whose deterministic weak-head contractions reach f P **literally**, up to names. At each such display continue in its operand. No reduction inside a pending operand or under an unapplied binder is part of this trace. Those reductions are fully allowed in the price. Number layers from 0. There are a>0 contractions, called pops, per layer. The arity at a pop is the number of arguments, including the one consumed, in

```text
        (λx.M) U V₂ … Vₖ → M[U/x] V₂ … Vₖ.
```

Give each pop its own fresh token on all roots inserted for x and on the result root of the contracted redex. Carry all older tokens by union, combining the replaced variable with the inserted root and the contracted **application** with the result root. Discard tokens on the consumed lambda. A supply is an edge from a pop to a later one whose consumed lambda bears its token. Start with all sets empty. The rank of a pop is the greatest length in edges of a path ending there. Equivalently the date on the binder, where inserting a token means taking the maximum with one plus the source rank. Initial dates are zero.

For n>0 let dₙ denote the fewest parallel β rounds from P to a common reduct with fⁿ P, with any reduction allowed on the latter side. A round selects any set of existing redexes, contracting inside first. Then

```text
          dₙ = 1 + greatest rank in the first n layers.                  (2)
```

Here are details of the projection used in (2). The rules are the [rank and supply projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/open-speed.md#2-transporting-a-supply-of-an-argument). Project the **finite specified** path from P to fⁿ P across one simultaneous step from P. At its first redex either the step contracts this redex, so that the target skips it, or the same head redex is available on the target with reduced components. In both cases the next source state is related to the resulting target by one simultaneous step. This follows by substitution of the simultaneous reduction of the operand into that of the body. Substitution takes the maximum of the two root dates, including the old variable date, and raises each insertion and the result by the consumed date plus one. A root raised on the outside of a subterm is carried at its root when it contracts. In particular substitution preserves the bound on the ranks of selected redexes. A selected application in a substituted body already had a lambda as left child. A newly exposed application of a substituted lambda is not selected by this projection. At a display the relation descends to the operand. Thus surviving events keep their inherited ranks and the **actual last source state** has a step to the projected endpoint. This argument iterates for any finite number of rounds.

From date zero the dates after k rounds are at most k. Only events of rank <k can have been skipped. A join has the first n displays with no events on the target, giving the lower bound in (2). For the other direction take k **complete** developments. Every redex left after a complete development is new. A new redex has its operator lambda from the result of contracting an application in operator position, or from substitution into operator position. This includes the case where a contracted body is just the replaced variable. In every case the lambda root receives at least the creator's date plus one. Thus, by induction, every redex after k complete developments has date at least k, as do all head events thereafter. The inner-first order develops even redexes in discarded or copied operands before the outer redex. No old residual remains. For k equal to the right side of (2), the projected finite path has no events left. Its endpoint is therefore the developed P itself, reached also by projection **from fⁿ P**. This last assertion needs the literal tail. An unrestricted β-join giving a unary observation alone would not justify it.

### An exact finite graph even with new pushes

At the start of each layer the state for this calculation is **the whole substitution term**, with no pending frames or implicit environment. In particular, two occurrences of identical subterms have distinct addresses. This state suffices even for the marks. To see this, unfold any saved value at every occurrence of the variable it interprets, adding the variable's marks and the pop token on each inserted root. Pushing then just separates a literal operand from its operator. Popping is exactly the marked substitution above. Lookup only unveils the copy already placed at that occurrence, with the union of the marks on any intervening aliases. At a display we keep the marked operand, discarding the head and its application. These statements follow by induction on the actions, with the unfolding of older environments done first. No sharing or update of a stored operand is used. Thus two states giving the same marked term have identical future readings and output marks up to renaming fresh tokens. Alternatively one can do the entire calculation by literal substitution, without closures.

Number the pop positions from 0 to a−1. For each pair (i,j) retain the least delay d≥0 of a supply from i in layer 0 to j in layer d, if any. A zero delay requires i<j. A fresh token's trajectory is independent of older tokens. Each edge occurs with the same delay from **every** starting layer, since the unlabelled term returns exactly.

This list is computable from a single finite layer. Give every input syntax node a distinct auxiliary colour. Propagate by the union rule just given, with fresh pop tokens as well. Remember the colours read on the successive binders and those on all output nodes of P. To follow a token after the first layer, use the resulting relation between input and output nodes, and the relation between input nodes and consumed binders. Images of unions are unions of images. A shortest path from the token's first output set to any reading visits no node twice. If a delayed supply exists, a delay of at most the number of nodes of P suffices for that pair. This uses finite syntax **only after** the complete unlabelled state recurs. It puts no general bound on duplication along an arbitrary reduction.

The right side of (2) is one plus the maximum edge count of any walk of total delay ≤n−1 in this finite graph. Earlier arrivals are allowed. Any walk is realized by concatenating translated edges. Conversely replace each edge in a path by its least-delay edge, translating the entire remaining path when necessary. This is an optimization over actual forward traversals. No backward matching of histories at a join occurs.

All cycles have positive total delay. The maximum of (edge count)/(total delay) over simple cycles is the rate ρ = lim dₙ/n. Indeed deleting cycles leaves fewer than a edges and repeating an optimizing cycle gives the matching lower limit. There is a cycle because the prices are unbounded. Otherwise a fixed number of complete developments would expose arbitrarily many displays in one finite term by (2). In particular all literal returns have positive rational rate. This finite graph argument alone gives no uniform lower bound of one.

## 2. An argument enclosing the binder which captured it

The main issue is a lower bound independent of the size of the finite program. To see what the syntax adds, run weak head on raw subterms with their environments. Pushing saves the current right child with the current environment. Consuming a lambda extends its environment by the top frame. A bound-variable lookup enters the saved closure. Unfolding the environments gives ordinary substitution at each step, by induction. The environments of the finitely many closures are well founded by creation time. All saved values, when unfolded, are closed apart from f. This allows copying them under arbitrary binders without capture. At the unary display the saved operand is a raw subterm S at a nonempty address d of P, and its environment σ gives

```text
                 P|d = S,         Sσ = P.                                (3)
```

The address is nonempty because the frame was pushed at a right child. It belongs to the original P, including in a run which followed many stored closures. Record binder bodies, left and right children as separate directions.

**Address lemma.** Some occurrence of an environment variable in S has address b strictly above d, when both addresses are drawn from the root. The inserted term U is exactly P|b. The binder of this occurrence in the original P is on the path from b to d, including b and excluding d.

Follow d repeated indefinitely in raw S. At some first point an edge is missing. In P the same failure is exactly |d| directions later by P|d=S. Since Sσ=P, the traversal in S must have hit a variable replaced by σ before following the missing edge. Write b for the position of this variable. Then b is a prefix of d b as both are on this periodic word. The variable originally at d b in P is inside the inserted closed U=P|b. Its binder must be there too. It is bound above d since it was free in S. This proves the lemma, including strictness. Equivalently, if depth counts binder bodies and i is the variable's index in the environment of S, with 0 nearest,

```text
                 depth(b)+i < depth(d).
```

The environment entry was supplied by an actual pop of that static binder. This pop, say h, captured precisely U, and h's token is on the root of U at b in the new P. Indeed an event's token is added to each insertion and is preserved on copies of the root. In the closure description one can delay adding it until lookup or until reading out the environment. This use of (3) concerns a specified forward run. It asserts neither equality of histories from distinct sides of a conversion nor equality of the static and dynamic occurrences.

## 3. Shortening the stack

Suppose now the successive arities are a,a−1,…,1. Number the pops 0,…,a−1. Each supplies its immediate successor in the layer by the result root. Each contraction except the last must return a lambda already at its root. A new push would have increased the next arity. Initially write

```text
                 P = B₀ U₁ … Uₐ,
```

where B₀ is the initial lambda. The trace goes along successive binder blocks. Within a block it opens consecutive literal lambdas. At a handoff it looks up a variable and continues with an already consumed argument Uⱼ as the next operator. Those arguments in the initial stack are literal, each closed except for f. Thus no handoff adds internal structure to a block before entering it. The last block is some B = λx₁ … xₘ.M, beginning at pop s=a−m, and is either B₀ or an earlier Uⱼ, j≤s. Its final body M must be an application. A free head f alone would have no operand. A bound variable returning the entire f P would have to return one of the initial Uⱼ literally, because no intervening push was possible and the block began with empty environment on its bound names. Each Uⱼ is a proper subterm of P, too small even to contain P. This size argument would fail for a newly built closure. Its left child can be f or a variable giving f. Its right child gives the S of (3).

Write L for a left turn, R for a right turn, H for a binder body. There are just two forms of d.

```text
       Lᵃ Hᵐ R                    if B = B₀
       Lᵃ⁻ʲ R Hᵐ R                if B is the j-th argument.
```

The address lemma gives an insertion at b on this path made by pop h in the final block. We claim that its token supplies a pop k **no later than h in slot order** in the next layer.

* If b lies on the initial application spine, P|b is a prefix B₀ U₁ … Uₖ, with k possibly zero. It cannot include operand Uₕ₊₁, because Uₕ₊₁ is itself P|b. Thus k≤h. A root mark of the prefix is on B₀ if k=0. Otherwise it passes through the contraction consuming Uₖ to its result. In both cases it reaches pop k.
* Otherwise b is at B or after v of its leading binders, v<m. The v=0 case includes a stored B supplied by an earlier projection. Its root mark, or the mark on the indicated inner lambda, reaches pop k=s+v. The handoffs of the repeated computation really do select this operand. Substitution into a lambda's body does not remove its root mark. With i the index of the variable selected by the lemma, h=a−1−i and v+i<m, so k≤h. The lemma precludes any position at or past M.

Consequently there is a translated edge h→k in the very next layer, k≤h. Follow it and then follow consecutive result edges back to slot h. With initial and final segments to and from h, (2) gives dₙ≥a+(n−1)(h−k+1).

## 4. Computing the exact spectrum

Give a supply from slot i to slot j at delay d>0 the score

```text
                      (i+1−j)/d.
```

Let r be the greatest score. It is ≥1 by §3, so d>a cannot improve it. Use just the first a+1 layers. The potential r·layer+slot increases by at least 1 at each edge, including the intralayer ones. Hence dₙ≤r(n−1)+a. For a maximizing edge write q=d and p=i+1−j. Then 1≤q≤p≤a and j≤i. Repeating that edge and returning to i by consecutive pops gives

```text
          a + p⌊(n−1)/q⌋  ≤  dₙ  ≤  a + (n−1)p/q.                       (4)
```

The lower path starts at 0 and finishes at a−1 in some layer below n. Thus ρ=p/q. In case ρ=a we get dₙ=an for every n. Otherwise write n−1=tq+u, 0≤u<q. The lower bound in (4) is strictly greater than nρ unless p=a and u=q−1. In this last case q>1. The maximizing edge goes from a−1 to 0. Before the t repetitions, add u repetitions of the earlier adjacent-layer return through h in §3 on the way to slot a−1. These add at least u>0 edges and still end within n layers. This proves strictness on the given spelling.

For realization pick any integers as in (1). For a map τ from {0,…,a} into {1,…,a}, use

```text
         B = λx₁ … xₐ.f(x_{τ(0)} x_{τ(1)} … x_{τ(a)}),
         P = B B … B                       (a operands).
```

In the next layer each B has the marks of the chosen operand and the fresh token from the pop which supplied it. Its interior is unmarked. This holds by induction, since all the marked positions in the returned P are roots of the copies. Each successive lambda of the operator therefore has just the token of the preceding pop at consumption, except the first one. If Rₗ is the rank of the first pop at layer l, the remaining ranks are Rₗ+j at slot j. Tracing the first operator backwards through the selected slots of this **one literal computation** gives exactly

```text
    R₀=0,     Rₗ=max { R_{l−d}+τᵈ(0) | 1≤d≤l },     dₙ=a+R_{n−1}.
```

Choose the orbit 0→1→…→q−1→p→p, with 0 going directly to p when q=1, and send unused slots to p. Then

```text
                    Rₗ = p⌊l/q⌋ + (l mod q).
```

Indeed this sequence increases by at least one per layer, and by exactly p in q layers. A delay below q earns d, and longer delays earn p. None exceeds the claimed value. Equality uses d=l for l<q and d=q thereafter. This realizes every rate in (1) on normal halves, with the exact price measured by actual display cost.

## 5. A failed inference with new pushes

Put A=λz x.(λy.f(y x))(x x), P=A A A. The trace is

```text
             P  →  (λx.(λy.f(y x))(x x)) A
                →  (λy.f(y A))(A A)
                →  f((A A) A).
```

Arity is 2,1,1. The address lemma selects U=A A, at the left child of P, captured by y. The mark from y is on the next layer's inner application. It passes through the z result to the binder of x. But x does **not** supply y in that layer. The result root is on the y **application**, not the y binder. Moreover every y binder is already present in the interior of a copy of A, with no tokens on that binder. Thus y does not reach the next y by any supply path. The actual fast chain uses x→z in the next layer via the rebuilt x x, followed by z→x within the layer. Its rate is two. Inserting arbitrarily many dead parameters and applying them before the y call preserves the failure.

A finite graph with just one edge of delay m>1 has rate 1/m. The [queue example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/open-acceleration.md#6-why-the-chain-alone-does-not-prove-the-general-bound) realizes a slow cycle like this **alongside** faster feedback. Deleting the other feedback while retaining a literal one-layer return has not been justified. In particular §2 gives a real occurrence with real provenance, but not the required order of the next paid events. What remains for literal returns is exactly whether some cycle must have edge count at least its total delay. An answer there would still need a further argument about arbitrary fixed equations and closed substitution.
