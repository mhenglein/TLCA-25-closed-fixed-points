# Associativity on closed inputs

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857389563) · [Finite split](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857570464) · [One presentation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857704183) · [Antichains](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7857820954) · [Checks](../reviews/closed-associativity.md)

Work in pure β on finite untyped terms. Use all closed inputs, including divergent ones. Indicate free variables explicitly. A zero in the reduction arguments is a term with no abstraction reduct. Use “absorber” for an algebraic zero.

Let p be a binary program associative on closed inputs. Suppose p(x,y) at distinct free variables is a zero. Take a central idempotent e, so

    p(e,e) = e,             p(x,e) = p(e,x) = h(x)     for all closed x.

**Theorem.** Let W be a closed unary program with

    W x = A(h(B x))                                    for all closed x

for any closed A,B. Suppose there is a finite bound on the number of independently persistent occurrences of the free x in reducts of W x. Then W has just **one periodic class** over all positive periods together. In fact for every closed t there is a closed D such that

    D(x,t) = W x,            D(t,y) = W y              for all closed x,y.    (1)

The separate choices of D need not be computable. The proof allows unbounded copying in p and closed laws throughout. Neither commutativity of p nor an absorber is required.

For instance, suppose a closed program retracts the closed terms onto a nontrivial monoid of β-classes with a closed multiplication. If any member has no abstraction reduct then **every presentation** of this retraction on closed terms must have unbounded width. So must both inputs of the product obtained by retracting both arguments. This obstructs the [construction via two idempotents](finite-joins.md#2-from-finitely-many-idempotents-to-every-count). It does not yet exclude it. [TLCA 25](../research/problem.md) remains **open**.

Even with **no bound**, two periodic classes of W require computable infinite antichains of values of the split programs in a substitution preorder (§6). Those values need not be periodic.

The plan is to compare the two bracketings at three separate waiting terms. Split the inner products according to whether a mark survives on both sides. The resulting programs can vary between comparisons. The finite bound keeps track of just enough of each split to use three different comparisons in succession.

## 1. Comparing open programs

Use a finite set U of closed terms called pins. For expressions P(X), Q(Y) in two disjoint lists of fresh variables, a comparison over U consists of a closed program H and a list of pairs

    (lᵢ,rᵢ) in (X ∪ U) × (Y ∪ U)
    H(l₁,…,lₘ) = P(X),      H(r₁,…,rₘ) = Q(Y)                            (2)

with the indicated variables **free**. The edges are the pairs of variables. We allow any repetitions and missing edges. Pairs of pins are allowed. Comparisons reverse by transposition. They can be used in parallel inside one program by joining their argument lists. The program may contain further literal occurrences of the pins. All comparisons at given programs and pins with a prescribed upper bound on the edge relation can be searched for by enumerating finite syntax and β proofs.

We use [clean waiting programs](binder-return.md#a-waiting-program-with-a-specified-failure-path). A common search can mention the original finite texts and on first success instruct each program to return its own specified answer, by numerical self-reference. Include in the search a proof of equality of any two indices, with reply by distinct Church numerals at all indices. This event cannot win by confluence. On permanent waiting, the programs are inequivalent zeros with cofinal reducts containing no proper closed zero. When a search succeeds we rely only on the certificates it found and the prescribed replies.

**Composition.** Suppose U,V are disjoint sets of indices of permanent waits. Let P(X) and Q(Y) have a comparison over U, and Q(Y) and R(Z) one over V. Then P and R have a comparison over U ∪ V whose edges lie in the relational composite of the two edge sets. In particular no extra edges arise through a pin.

Join the two middle readings at the free variables Y. In each reading mark just the substituted entries of its list, retaining the index in that list. Free variables and closed zeros cannot supply a binder. An exterior step transports a marked term as a whole, allowing loss or copying. Interior steps keep wait marks closed zeros. Carry both histories along while advancing the outermost wait marks of the union to clean stages. No wait can now contain another strictly, and no opposite waits can coincide by disjointness and inequivalence. Each free Y occurrence is marked from **both** sides with the very same name since the programs are closed. No such occurrence lies inside a closed mark.

In the common term give each marked position a fresh argument. Use these pairs, writing (l,r) for an entry from the first comparison and (s,t) for one from the second.

| Position in the middle | Pair |
| --- | --- |
| Free name r = s | (l,t) |
| Wait r from the first | (l,r) |
| Wait s from the second | (s,t) |

On the left replay the first history with its l entries, skipping reductions inside replaced marks. Restore second-only waits by reducing s to the displayed reducts. On the right replay the second with its t entries and restore first-only waits. This proves (2), also for marks under binders by capture avoidance. Only the first row can give an edge and it follows two edges. This proves the rule for any finite string of comparisons with mutually disjoint pin sets.

Disjointness matters. An unmatched variable followed by a pin, and that same pin followed by another variable, can supply a new edge at a coincident mark. Even the two identity readings of a single variable, specialized in the middle to the same wait, illustrate the problem.

## 2. Two ways of choosing comparisons

**Finite choice.** Suppose a finite list of conditions on tuples of closed terms is given. Each is computably enumerable on syntax and invariant under β. Suppose at any tuple of distinct permanent clean waits one condition must hold. Then a **single** condition holds on every tuple. Otherwise hardcode one failing tuple for each condition. Prepare one waiting program per tuple entry, searching jointly for a condition at their own texts. On success prescribe its failing tuple. This is impossible by invariance. Permanent waiting gives a condition after all. Fixed additional closed parameters may be used throughout.

In particular if two programs agree on all closed arguments, their expressions P(x) and Q(y) have a comparison over any singleton {t} allowing the edge x to y. Indeed at a permanent wait u join P(u) and Q(u). Mark the supplied u on both sides and advance outermost marks to clean stages. Shared positions give (x,y), positions from just one side give (x,u) or (u,y). Replay as in §1. Use finite choice with one condition. For several arguments use a distinct wait per position. The only allowed edges link corresponding arguments. One may then prescribe the same pin at all positions.

**A fixed assignment.** A free variable site is persistent if after renaming just that occurrence to a fresh variable no reduction loses the new name. Renaming or identifying free variables cannot change which steps are available. If a finite group of sites is needed jointly then one site is persistent. Indeed give the sites distinct names, take a reduction losing each individually dispensable name and join these reductions by confluence. This erases all dispensable names at once since an absent free variable cannot reappear. Consequently each persistent site has a persistent descendant after any finite path. Distinct origins have disjoint descendants.

Write K for the maximum number of persistent x sites over all reducts of W x, supposed finite. By [Selector blocks §3](selector-blocks.md#3-a-uniform-alignment-when-copying-is-bounded) there is one program G with G(x,…,x) = W x openly and the following property.

* If J(v,w) has J(x,x) = W x for all closed x, then some function

      σ : {1,…,K} → {v,w,–}

  gives comparisons of G(X) with J(v,w) over **every** singleton pin with edges only from Xᵢ to σ(i). A dash permits no edge.

Choose a reduct attaining K. Give the persistent sites distinct names, replace dispensable sites by I = λx.x and abstract, obtaining G. Simultaneous erasure shows the diagonal equation. Each name remains necessary and has exactly one persistent site in every reduct. To see the upper bound, join any reduct to the simultaneous erasure branch, with the K names kept distinct. At the join, persistent sites have separate persistent descendants. Identifying names on the erasure branch would otherwise give more than K for W.

At permanent waiting join G(u,…,u) with J(u,u), marking the slots, and clean. Split the G marks into separate names and erase all dispensable ones, transporting the opposite history too. The exterior reductions replay since the restored marks are zeros. A position from G shared at the clean join retains the same J origin in all its copies. A G-only position cannot acquire any J origin. Indeed the two sets were disjoint or coincident and an exterior contraction transports such marks intact. Reductions inside a J-only mark simply advance it. Thus one surviving **original** site per G slot gives a function as above, even if the erasure path makes further copies. Use finite choice on the finitely many functions. In case K = 0 the same argument uses the empty function.

The condition used for a function is existence of the two finite open proofs at the given pin. No search has to certify boundedness or persistence.

## 3. Three arguments at a join

Use three distinct permanent waits a,b,c. Join

    p(p(a,b),c) = p(a,p(b,c)).

In the left history mark whole inner products p(a,b), in the right whole p(b,c). They are zeros since substituting zeros for free variables creates no crossing redex. Also mark the supplied individual waits within these products and outside them. Clean the **wait** marks at the join. The whole products may have many copies, reduced independently. Within each history its whole copies are disjoint and always retain their boundaries. Every surviving left a or b mark lies inside a left copy, and left c marks are exterior to all such copies. Similarly every right b or c mark lies inside a right copy, and right a marks are exterior.

A wait mark is shared if both histories mark that position. Its label must be the same from both sides. Give each whole left copy a sign + if it has a shared **a**, and − otherwise. Give each whole right copy + if it has a shared **c**, and − otherwise. Then

    no shared b joins a left + to a right +.                              (3)

Indeed at a shared b the two enclosing subtrees are nested, allowing equality. If the left copy is inside the right, a shared a in it would be a right a inside a right copy. In the reverse inclusion a shared c in the right copy is impossible.

These signs give outer programs L and R, with **open** equations

    L(x,x,c) = p(x,c),               R(a,y,y) = p(a,y),                  (4)

where a,c now stand for variables. Obtain L by projecting the left reduction back to the free inputs of the outer p. Drop steps in whole products and in exterior c marks. At the end replace the occurrences of its first input by two variables according to sign. Keep the second input one variable. Form R symmetrically. This construction gives finite witnesses of (4), even if some signs do not occur.

More precisely there is a comparison of the expressions

    L(p(a₊,b₊),p(a₋,b₋),c₀),         R(a₀,p(b′₊,c₊),p(b′₋,c₋))          (5)

at fresh variables with pins labelled a,b,c. The only variable pairs allowed are

    a₊ → a₀,         bᵢ → b′ⱼ if (i,j) ≠ (+,+),          c₀ → c₊.       (6)

The other pairs allowed have one variable and the pin of that same letter, in either orientation consistent with (5). The three pin labels are retained even when their values coincide.

Indeed give each wait position an argument as in §1, using the sign of the enclosing product from the relevant side. A shared position gives an edge as in (6) by (3). Restore unshared opposite marks as before. Replay after duplicating whole products as necessary. More explicitly, the projected outer term with **each** occurrence of its grouped input given a separate name has one such name per whole copy at the join. Plug in the appropriate fresh product from (5) separately at each name. All internal paths to the corresponding whole copies replay with the letter variables, dropping only steps internal to the individual waits. This proves (5) even though two copies assigned different letters with subscripts may have been made from an already reduced product.

## 4. Using the comparison three times

For each L,R from (4) define

    J_L(v,w) = A(L(p(e,B v),p(e,B w),e)),
    J_R(v,w) = A(R(e,p(B v,e),p(B w,e))).

Write J′_L, J′_R for the expressions obtained by reversing the arguments of each displayed inner p. By centrality J_L and J′_L agree at every closed pair, and similarly for R. All four diagonals give W on closed terms. For instance L(p(e,B x),p(e,B x),e) = p(p(e,B x),e) = p(B x,e) by (4), centrality, associativity and idempotence.

Choose in advance four auxiliary closed pins d₁,d₂,d₃,d₄. Fix G as in §2. Use as finite list of conditions on the triple a,b,c one condition per pair σ,τ of functions from its K slots to {+,−,unmatched}. Each condition asks for

1. some L,R and proofs of (4) and the comparison (5) restricted by (6), including its pin rule,
2. comparisons of G with J_L using only edges of σ, separately at d₁,d₂, and of G with J_R using only edges of τ, separately at d₃,d₄.

These conditions are computably enumerable and invariant under β of the triple. At any three distinct permanent waits §3 and then §2 give one of them. By finite choice **one pair σ,τ works for every triple**, with possibly different L,R. The use of four particular pins here avoids asking the search to certify a universal equation on closed inputs.

Now let all four auxiliary pins and five further pins r₁,…,r₅ be different permanent clean waits. We will eliminate this proviso in §5. Use the fixed σ,τ at the following triples, with the indicated *active* letter.

| Instance | Triple of pins | Active | Comparison after substitution | Permitted edges |
| --- | --- | --- | --- | --- |
| 1 | B r₁, e, e | a | A(p(B x,e)) to J′_L₁ | x to + |
| 2 | e, B r₃, e | b | J_L₂ to J_R₂ | all except (+,+) |
| 3 | e, e, B r₅ | c | J′_R₃ to A(p(e,B y)) | + to y |

In each row the subscript on L or R specifies the instance. Specialize inactive variables to e and active variables to B applied to their own fresh variables. For each active pair in (5) put B around the corresponding argument of the comparison program. Its pin is now the single rᵢ. The two sides of every inactive pair are both e and can be hardcoded. Postcompose with A. The first and last rows reverse (5), using (4) and p(e,e) = e with the exterior active variable still free.

Fill the gaps by the following comparisons in order. Use fresh names for each program's argument list, identifying consecutive lists only at the join.

    J′_L₁  →  J_L₁  →  G  →  J_L₂          at r₂,d₁,d₂
    J_R₂   →  G     →  J_R₃  →  J′_R₃      at d₃,d₄,r₄.

The steps between primed and unprimed programs use agreement at all closed pairs and §2. Only corresponding positions can be linked. Across the first G any edge path has the same sign at each end, since it uses the **same index** i and both signs have to be σ(i). The second G has the same feature with τ.

Apply composition from §1 to the resulting nine steps. A path would have to enter the second row at + and leave it at +, excluded by (6). Hence the two unary expressions

    P(x) = A(p(B x,e)),                  Q(y) = A(p(e,B y))

have a comparison with **no edges**, over the nine permanent pins.

## 5. Returning to closed inputs

Apply finite choice with a single condition to the nine pins, asking only for this last comparison. It works, in particular, with all nine values assigned the same arbitrary closed t. Use a first argument for every pair (x,t), a second argument for every (t,y) and the constant t for every (t,t). This gives D(x,t) = P(x), D(t,y) = Q(y) openly. Only now use the closed agreements with W. This proves (1).

As in [Tree presentation §1](tree-presentation.md#1-two-readings-at-one-argument), (1) is preserved by precomposition and postcomposition. If W has two periodic classes then some power fixes two distinct classes s,b. For every t the same property for that power gives D(s,t) = s and D(t,b) = b. This fails the [two adjacent tests](selector-comparisons.md#1-generated-relations). Self-application gives a fixed point, proving uniqueness.

**Application to a monoid.** Let h be a retraction and p the product after applying h to both operands. The unit e gives centrality, p(x,e) = h(x) on closed inputs, and p is associative there. If a member z of the monoid is a zero then p(x,y) cannot reach an abstraction at free arguments since p(z,e) = z. Apply the theorem with A,B the identity. Every presentation of h has unbounded width since h fixes the entire nontrivial monoid.

In fact all outputs are zeros in this case. An open weak head form could only have head x or y, with some number k of operands. At three copies of Ω = (λd.d d)(λd.d d), associativity then equates Ω with 2k operands to Ω with k. The head Ω has only the idle contraction and supplies no binder, so k = 0. Neither projection satisfies the two unit laws on a nontrivial monoid. By weak head standardization the open weak head run is infinite and stays so after substitution. In particular e is a zero. Substitution of e therefore cannot increase the width of the other variable. Drop internal steps of marked e copies and replay exterior reductions with a free variable. Any individually erasable free site in this projection would still be erasable with the copies restored. Consequently both input widths of p are unbounded by the two presentations p(x,e) and p(e,x).

## 6. A necessary condition even without a width bound

Suppose W has two periodic classes. Keep the other hypotheses but discard the bound on W. Write 𝓛 for the binary programs J_L from §4 as L ranges over programs satisfying (4) by the indicated splitting of a reduct of the outer p. Allow *any* partition of its first input occurrences into two parts. Use likewise 𝓡 and the second input. These families are computably enumerable on syntax.

For closed u,v let ≤ denote the **preorder** on closed terms generated by v → u, closed under application. Thus each step is C(v) → C(u) for some closed C, with constants allowed, and we allow any finite chain. On taking the equivalence of mutual reachability we obtain a partial order. Every J(u,v) from either family is between W v and W u in this preorder, by changing one input at a time.

**Claim.** There is an infinite computable sequence of different clean zeros such that, for one of the two families, after deleting at most two indices, at **every** ordered pair u,v of different remaining indices the corresponding values J(u,v) contain a **computable infinite antichain**. The algorithm need not be uniform in the pair. Here the order is the one for that pair.

To see this, use a common positive power Wⁿ fixing two different classes s,b and a failing adjacent pin t for them. Choose countably many clean waits searching jointly for any edge-free comparison of P and Q from §4 over any finite set of these pins. Reply to that event by t at every index. This would give D(s,t) = W s and D(t,b) = W b by the proof of §5. Postcomposing by Wⁿ⁻¹ contradicts the failing pin. Thus they are all permanent, using the usual safeguard for distinct indices.

At two different such waits u,v we have an additional comparison rule. If

    J(u,v) ≤ J′(u,v),

then J(X₊,X₋) and J′(Y₊,Y₋) have a comparison over {u,v} with **no edge from + to −**. For the opposite exclusion reverse the given inequality and transpose the comparison.

Indeed represent the inequality by a chain of comparisons with no free arguments, using pairs (v,u) at intermediate steps. Start with the specialization of the two variables to u,v. End by reopening the last u,v to the two new variables. To compose despite the common pins, use the proof of §1 with one extra case. A coincident wait on two sides can only have the same index. Join its two pairs (l,r),(r,t) to (l,t). Since no pair carries u to v, a path from + to − is impossible. An entry at just one side keeps a pin with its **own** index in the table of §1. This argument includes a chain of length zero.

**A choice lemma.** Let a nonempty set S(T) of values be given at each closed tuple T by a computably enumerable β-invariant relation. Suppose ≤ is a computably enumerable preorder on those values. If no infinite antichain exists, then for any two tuples I,J some x in S(I) and y in S(J) satisfy x ≤ y.

Indeed suppose there is no such pair. Call a value m intermediate if

    no x in S(I) has x ≤ m,           no y in S(J) has m ≤ y.

Take any finite list of intermediate values, initially empty. Test at T whether some m in S(T) is above a member of S(I) or below a member of S(J). These are two separate positive tests. They fail at J and I respectively. Also test for some m in S(T) above or below each particular listed value, separately for each direction. The upper tests fail at J, the lower tests at I. None is universal. By finite choice there is T passing none of the tests. Any m in S(T) is intermediate and incomparable with every listed value, giving an infinite antichain by induction. In fact if the basic data are effective and I,J fixed, the next value can be obtained effectively. Use waits searching for a hit in those tests and replying with I or J as indicated. The waits are permanent and an m can be found by positive enumeration at that tuple.

**Apply the lemma twice.** Take one ordered pair of probes for 𝓛, and a disjoint ordered pair for 𝓡, from the sequence of waits. Suppose neither associated set of values contains a computable infinite antichain. Use the effective conclusion of the choice lemma with the particular tuples fixed. Let the allowable witnesses at a triple T be precisely (4)–(6) with explicit splitting proofs for L,R. Existence at every triple follows by §3 and finite choice with just this one existential condition. Select five more distinct waits, avoiding the four probes, and use the three triples T₁,T₂,T₃ of §4.

1. Associate to a witness its J_L value at the first pair. Restrict the allowable witnesses to those whose value is **above some value at T₁**. This is a computably enumerable condition, and the lemma with I = T₁ gives at least one such witness at *every* triple.
2. On the restricted witnesses take J_R values at the second pair. Apply the lemma with I = T₃, J = T₂.

The result is one witness at T₂ with left value above that of a witness at T₁, and right value above that of a witness at T₃. No joint decision of inequality failures was required.

Now fill the first gap of §4 using J_L₁ to J_L₂ over the first probe pair with no + to −, and the second gap using J_R₂ to J_R₃ over the second pair with no − to +. Keep the two primed steps. All seven comparisons have disjoint pin sets. Again a path would require the missing (+,+) in (6). This contradicts the choice of the sequence of waits.

If all left pairs give computable infinite antichains, take that family. Otherwise omit the two indices of a failing left pair. Then every remaining right pair gives a computable infinite antichain. This proves the claim.

### Consequences and limits

For a monoid retract h with a zero in the reduction sense, take A = h and B the identity. Then the antichain lies in the monoid. If there are only finitely many idempotents, all but finitely many terms of the antichain are **not** idempotent. More strongly each positive power can be used in place of the postprocessing h, by taking A(x) = h(x)ᵈ in a monoid with two idempotents. The idempotents are still fixed. This gives a possibly different test for each d.

In the commutative monoid case even a specified side must give such antichains. Use p(p(a,b),c) = p(p(b,c),a) throughout. In (4) use the same kind of outer split on both sides of the join, writing R(a,y₊,y₋) = L′(y₊,y₋,a). The nesting restriction is unchanged. The terminal expressions become A(p(B x,e)) and A(p(B y,e)). The two inner orders give the same closed probe values by centrality. Thus both families in the argument can be taken to be the first. Reverse the product for the other side.

One cannot assume the partitions into signs match just because every finite set of them can be refined. Take copies on each side indexed by binary strings of length n. In comparison i call a string + if its i-th bit is one. Permit every middle edge except between two + signs for **that** comparison. The three rows of §4 at indices a,b,c can transmit a path whenever a ≠ b or b ≠ c. Choose a left string with bit a on and a right one with bit c on. Make bit b zero on a side where it has not already been set. This is an abstract obstruction to that particular use of refinement. It supplies no λ realization.

**Next question.** Can the split values at the probes be forced to solve the square equation, or can one force a comparison between them using the hypothesis that the only idempotents are the unit and absorber? The diagonal of a split being a retraction gives no immediate equation on its off-diagonal values. The necessity of the antichains is independent of finiteness of the idempotents, and no associative operation has been extracted from an arbitrary two-point fixed set.
