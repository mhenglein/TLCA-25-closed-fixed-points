# When one external argument separates all forward orbits

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828607546) · [Absorption](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828650041) · [Exact retention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829108583) · [Orbits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828855167) · [Review and replay](../reviews/external-arguments.md)

Use finite untyped terms and β alone. All substitutions avoid capture. An expression **needs** a free name a if no reduct omits it. Otherwise it **loses** a. Both tests respect conversion by confluence. A **zero** has no abstraction reduct. Write I = λx.x, δ = λd.d d and Ω = δ δ. No normalization of the inputs is assumed.

Consider one open application z V containing the only route to a. These three possibilities are compatible.

* The expression needs a with z free.
* At z = λv.I it loses a.
* At z = Ω t, for **every closed t**, the expression needs a but is the same β-class independently of t.

In fact we can prescribe **any** computably enumerable list of preserving unary terms in place of the Ω t. There is still just one written occurrence of z, and just one of a.

The quantifiers matter. Given instead any computably enumerable family of expressions with the first two properties (the erasing value may vary), one can choose a **single** zero W such that z = W t separates every pair of inequivalent closed tags, even between different expressions. For example, if an external argument is lost at one periodic point of F but needed at every open power, the closed map t ↦ W t separates **all forward orbits** under F, already by that argument test. In §5 we show why this does not supply fixedness. [Problem 25](../research/problem.md) remains open.

## 1. One path can identify a prescribed list

Take a total computable enumeration of written closed Pᵢ. Repetitions are allowed. A nonempty c.e. list can be presented this way. Use an extra I and dovetail to include the empty case. For actual syntax take Scott numbers

    0 = λs z.z,          S n = λs z.s n

and a normal closed Q such that Q I i = Pᵢ at each numeral i. The usual decoder from codes of closed terms suffices. For instance compute a code by simulation on the numeral, produce a normal combinator program tree, then fold it with application and the fixed combinators, as in the [compiler and fold](../formal/FrontierResearch/Generator.lean). This gives a written program on the numerals. Add a fresh head variable recursively before each application and abstract it to give Q. Applying Q to I restores the program. This uses effectiveness of ordinary numerical computation in the λ-calculus, with no inspection of a supplied λ-argument as syntax. The Lean test takes the Pᵢ literally equal to Q I i.

Let c and e be the first and second binary selectors. Use one normal half V. In the definition below l and r stand for d d c and d d e, d a variable at this point. S n means the displayed **literal abstraction** with n in its last position.

    L(d) = λq n v.l n (r (S n) (l (S n) v))
    R(d) = λq n v.r (S n) (l (S n) (q I n (r n v)))
    V    = λd h.h L(d) R(d) Q
    Aᵢ   = V V c i,            Bᵢ = V V e i
    Dᵢ v = Bᵢ₊₁ (Aᵢ₊₁ v).

Here Dᵢ v abbreviates the expression on the right. Seven head contractions give

    Aᵢ v →* Aᵢ (Dᵢ v),           Bᵢ v →* Dᵢ (Pᵢ (Bᵢ v)).                 (1)

In a forward calculation use the raw Pᵢ. Note that both Aᵢ v and Bᵢ v are zeros for every v. Their deterministic weak head computations repeat (1) at the same or the next index, with the changed argument. They do not enter that argument. Use [weak head factorization](../formal/FrontierResearch/WeakHead.lean) for arbitrary reduction.

For every i and j≥i,

    Aᵢ v = Aᵢ (Dⱼ v),            Bᵢ v = Dⱼ (Pⱼ (Bᵢ v)).                 (2)

Induct on j−i. For A expose Aᵢ₊₁ by (1), use the induction hypothesis on it and fold back the outside Aᵢ step with Dⱼ v in place of v. For B expose Bᵢ₊₁ at the head, use the induction hypothesis there and fold the original step inside Pⱼ. No inverse substitution or comparison of residuals is involved. Hence

    M(z,a) = A₀ (z (B₀ a)),
    M(Pᵢ,a) = A₀ (Dᵢ (Pᵢ (B₀ a))) = A₀ (B₀ a).                         (3)

One can see a literal join between the first and last terms. On the first make i B expansions at the head of the original right input and i+1 A expansions, always at the last A of the inserted D. On the last use i+1 B expansions and i A expansions. The endpoints agree. Each arm has 7(2i+1) steps. When the Pᵢ are Ω i, the inserted zeros are all distinct by the rigid Ω and the distinct normal numeral operands. The phenomenon does not require a second external path, copied external inputs or equivalence by observations.

## 2. Exact survival of the argument

The following statements are equivalent for this code.

1. Every Pᵢ a needs a.
2. B₀ a needs a.
3. M(z,a) needs a.
4. The common value in (3) needs a.

Failure of 1 gives a closed representative for B₀ a by (2) at any failing index. This loses a in 3 and 4 as well. Also 4 implies 3 by substitution. The converse direction uses the **implementation** of (1). Constant A and B returning I would satisfy the β-equations in (1) without preserving any input.

### Finite approximations

Start the two rows with Ω at depth zero, applied to the index and argument. For each successor use the right sides of (1) with **all** recursive operators taken from the preceding depth, including the calls one index higher. This is simultaneous substitution of two row bodies, before evaluation at any particular index. Suppose 1 holds. At every depth, every numeral i and any input u needing a, either approximating row applied to i and u

* has no abstraction reduct, and
* needs a.

At depth zero the last operand cannot be consumed. For the step the same assertions apply by induction to each recursive call as soon as its input is known to need a. In the B row the input to Pᵢ is the previous B row applied to i and u. It is a zero needing a. Consequently Pᵢ applied to it needs a. Indeed if there were a loss, mark this operand. Skip internal steps in it and keep all exterior steps with a fresh variable at its position. It cannot supply a binder. Every surviving copy still needs a, so none can be present at a loss. This would lose the fresh input to Pᵢ, contrary to 1. The result of Pᵢ need not itself be a zero. Apply the two surrounding rows by induction. The same proof covers any finite composition of rows, with independent choices of indices.

### Why arbitrary reductions are covered

Start in a term with a free and two other letters for the full operators V V c and V V e **before the index**. Fill these two letters by the actual operators. A full parallel development contracts the redex V V in each surviving copy. It makes exactly the development of the template with those changed operators inserted. This follows by structural induction since neither operator initially is a binder. Complete the selector and q steps independently at each copy. The result is the developed template with the two one-layer row bodies installed, the new recursive calls still filled by the original operators. This is [commutation](../formal/FrontierResearch/JoinCost/Expose.lean#L34) followed by four head steps, even under binders. Call it one wave.

If a reduction in k parallel rounds removed a, k waves would remove it. In fact any first parallel step can continue to the full development. Push the remaining k−1 steps along that continuation and the extra four head steps, by the [rectangle](../formal/FrontierResearch/Directed/Budget.lean#L55). There are at most k−1 steps left to a reduct still omitting a. Induct. At the endpoint of the waves, changing the remaining operator fillings to Ω cannot introduce a. But read with Ω, the result is β-equal to the starting expression with the k-th approximations. This follows by substituting through each template development, with one fewer remaining layer on each successive wave. The approximations preclude this loss for B₀ a or A₀(B₀ a). This proves 2 and 4. In particular every word of A₀ and B₀ acting on a needs a. The argument also works at an arbitrary term u needing a by keeping its syntax as part of the template.

For 3 the term at z=λv.I loses a regardless of the list. With preserving entries, every reduct for z free retains a and must also retain z, by specializing a hypothetical z-free endpoint to this eraser and joining to a loss. The role of a is direct. At each open spelling obtained by reducing M(z,a), every surviving a is in a right operand to a z head. For instance begin with the given single z application and note that it cannot contract or receive a substitution into its head. More generally, the next argument allows any number of copies and different positive arities.

## 3. Choosing the zero after the family is given

Let Hᵢ(z,a) be any c.e. family of finite expressions, with the following **promises** for all entries.

* Hᵢ(z,a) needs a at free z.
* For some closed Xᵢ, Hᵢ(Xᵢ,a) loses a.

Other named parameters can be held fixed. Let S be any c.e. family of expressions needing a. There is a closed zero W such that for all i,j and closed t,u,

    Hᵢ(W t,a) = Hⱼ(W u,a)     implies     t = u,                           (4)
    Hᵢ(W t,a) is unequal to every member of S.

Each left side still needs a. For each individual i this is a λ-definable injection after abstracting the remaining parameters. Inequality is pure β, and there is no promise of a way to tell i from j. The programs are effective given the two enumerators. The promises themselves are not tested by the program.

### One term erases at every arity

Use D = λd y.d d and K∞ = D D. Two head steps remove one argument, so K∞ u₁ … uᵣ →* K∞ at every r. If Hᵢ(Xᵢ,a) loses a, the [mask projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/driven-returns.md#1-exact-projection-through-a-substitution) gives an actual reduct of Hᵢ(z,a) with every a under a z-headed spine. In outline, lift exterior redexes, keeping an open spine z applied to all the operands it has acquired. On consuming another operand at an inserted binder, mask the larger application on the open side. Interior work is skipped. Under substitutions copy and update the hidden arguments too. The unmasked part at the endpoint is a-free. Since a differs from z, every remaining a is in an operand at some positive arity. In particular Xᵢ can always be replaced by K∞ for the loss. The other extremum is Hᵢ(Ω,a), which needs a since a loss would replay with z free through the inert Ω. Both statements permit contexts that erase or duplicate their inputs or have a divergent head.

### One protected equation

Adapt the [one-equation construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection). Protect all members of S and all Hᵢ(Ω,a) from equality to **any** expression omitting a, in the least λ-theory containing β and

    W = λt.K∞.                                                            (5)

Wait for a finite proof violating any of these requirements, returning the right side of (5) if successful. This is a c.e. search on syntax. A success would already make (5) a β-equality and contradict the actual need of a in the protected expression. So no such proof exists, and the equation is used only in the separation proof.

We specify the failure behavior, since an arbitrary nonterminating implementation need not have it. Put

    E = λd c n.c I c n d,         Wₙ = E E C n̄,         W = W₀

with normal numerals. Use a normal closed program C. On input c,n,d the program C I checks up to stage n of the search, giving λt.K∞ on success and d d c applied to the next numeral otherwise. Use **free** c,d in this specification so the failure answer is normal and therefore reached literally. To supply the actual written code W, from a numerical index e write normal Cₑ using a simulation of e and the normal-code transformation of §1. The recursion theorem on indices supplies e doing precisely the bounded test with the syntax E E Cₑ 0. No evaluation of W is needed to write this syntax. The test simulates a bounded proof enumeration and never asks whether W is a zero. The construction is the same as in the linked proof. Use a selector for success, with its nonnormal answer supplied after the test, so only the selector and the failure branches need a normalization argument.

Thus Wₙ →* Wₙ₊₁ beginning with its **only** redex E E. This path contains the full development. The same rectangle argument as in §2 makes the stages cofinal, meaning every reduct of W reaches a stage. No stage is an abstraction, so W is a zero. Neither proper application prefix of a stage is a zero since E E and E E C both reach binders. All other proper pieces are normal. Also Wₙ itself has immediate operator reaching a binder.

### Provenance at a comparison

Start at the open reduct with the covering spines, then fill z by W t. Mark exactly the designated inserted **applications** W t. A syntactically identical occurrence in the context, in t or in the waiting program does not acquire a mark. Each residual is a closed application whose immediate operator is a reduct of W and whose last argument is a reduct of t. It cannot contract at its own root. Exterior contractions transport whole marks, and internal steps advance just the relevant field. The marks of one side are disjoint. The covering spines cannot contract either. Every remaining a stays in an operand of at least one such spine. No a can enter a designated mark. These facts follow step by step, including under any additional binders.

At a common reduct with a second such expression, carry the two records independently. If the tags differ, opposite residuals cannot coincide, by equality of the last arguments. Advance the W part of every outermost residual of their union to a stage, still tracking both records. Opposite residuals can now nest only inside the label. No proper part of a stage could be such a zero, and the stage itself has an immediate operator reaching a binder. This argument controls actual reduction histories. It makes no attempt to align two reductions backwards.

Replace all u-side residuals by Ω. This replays the second path from Hⱼ(Ω,a) by skipping internal work. In the first record each a still has a guarding application with its W operator intact. Indeed a closed u mark cannot cover that a. If it covers the t mark inside its label, the t spine to the a must stay inside the label, since leaving it would cross a right edge on the operator path. That would put the a inside a closed mark too. The only possible interference with a surviving guard therefore changes its **label**, which (5) ignores. By (5) eliminate the outermost guarding spines. They consume all their operands regardless of number. This gives a forbidden proof of loss in the protected theory. Against a member of S use just the first record and no replacement. This proves (4) and avoidance. To see why a one-argument eraser is insufficient, use the spine z a (λw.w a). At z = λv.I the second argument remains.

## 4. Forward orbits and the exact limitation

Suppose C(Fⁿ z,a) needs a at every n≥0. Suppose also that for each n there is a closed Xₙ with C(Fⁿ Xₙ,a) losing a. The second condition holds if C(P,a) loses a at one point P having predecessors of every depth, in particular any periodic point. The predecessors need not be given effectively or be compatible. Apply §3 to the entire family of powers. For t and u inequivalent, the two sets

    { Fⁿ(W t) | n ≥ 0 },           { Fᵐ(W u) | m ≥ 0 }

are disjoint modulo β. They stay disjoint even on reading C(−,a). This is a full closed injection into classes modulo meeting under forward iteration. If Fix(F) is finite, take for S the C readings at the finitely many fixed classes needing a in that test. This is an existential choice of a finite list, without an algorithm to find it. Every displayed orbit then **avoids** every fixed class, since loss excludes all the other fixed answers. More generally one can avoid the nonlosing part of any set for which the corresponding readings admit a true c.e. cover by expressions needing a.

For arbitrary c.e. families of H, no W chosen in advance suffices. After seeing a proposed zero W, apply §§1–2 to the computable list W t over all written closed t. Each entry preserves its final operand. One expression M already defeats that W. The diagonal search in §3 is essential to the order of these quantifiers.

## 5. Can the list select all non-erasing solutions?

Consider [the proposed diagnostic](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828682242)

    G y = J(A₀ y),             F X = λs.G(X(B₀ s)).

Use a literal list J preserving need of a free variable in its input. One can take an [A123 list](finite-without-return.md#2-normal-generators) with arbitrary entries. The original field persists in every completed expansion, even at a free input, by the [slot calculation](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct). Taking a contractive instance would restrict the number of constant solutions. That choice is unnecessary for the following negative result.

If all installed Pᵢ preserve their argument, G and B₀ retain their inputs through all powers. This follows from §2 for B₀ and by applying §2 at each input to A₀, then using J. Thus [C032](../research/claims/C032.md) gives infinitely many fixed classes, and the [stronger lift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/open-transport.md#1-a-lifting-test-and-its-limitation) gives a closed injection. If some Pᵢ loses its argument, B₀ a already loses a. Then **every** fixed class of F is a constant abstraction by C032. Such solutions correspond exactly to fixed classes of G, whose number this argument alone would leave open.

Here is why the non-erasing fixed values cannot simply be enumerated and installed in the preserving case. Take

    V′ = λd x.d d (B₀ x),       T x = V′ V′ x.
    Z(v) = D′ D′ v,             D′ = λd y.G(d d y).
    Y_f = λa.Z(f(T a)).

For every closed f, the term Y_f is fixed. Indeed T a = T(B₀ a) and Z(v) = G(Z(v)) openly. The term T a is a zero needing a. At every stopping point of its weak head calculation the last input is B₀ⁿ a for some n, with no internal work yet. The suffix in exact factorization can only reduce that operand internally. Apply §2. Also Z(v) needs free v, by [finite unfolding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/open-transport.md#2-keeping-the-whole-open-family-apart) and retention by every power of G.

If f returns λv.I on halting of a given computation and otherwise has no abstraction reduct, then Y_f a loses a **exactly on halting**. On divergence f(T a) is a zero needing a, and the inert substitution argument in §2 applies to Z. The terms Y_f are computable from the program index and all satisfy the fixed promise. Consequently no c.e. list containing only preserving unary programs can cover all preserving fixed classes here. Otherwise search for β-equality to the list and in parallel for erasure, deciding halting. This holds even for coverage up to β by representatives on which no fixedness test is required.

The original ambition was to make a finite set using just one path to one live external argument. The constructed list is strong enough to defeat cancellation at every preassigned zero family. A dynamically chosen family still escapes. Distinct forward orbits need not close or extend backwards. One route to a genuine fixed-point injection is to carry the argument through an equation that preserves prescribed uses of the state, as in [the next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828921318).
