# A binary family of fixed points and finite-state separation

14 December 2026 · [Route A](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7716614866) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7716749073) · [Checks](../experiments/records/E004.md) · [Review](../reviews/A151.md)

**Ordinary theorem.** Suppose F fixes closed A and B modulo β. If representatives of A and B belong to disjoint forward-reduction-closed regular tree languages, F has infinitely many closed fixed classes. The same conclusion holds if a common closed observer applied to the two points supplies such representatives. No condition on any other solution is needed.

The proof gives an explicit generator and a quantitative bound. Section 5 gives two distinct zeros on which the proposed general separation principle fails, even after a common observer. Section 6 still handles those two zeros directly. The [unrestricted count](../research/problem.md) remains open.

## 1. What the separator sees

Represent syntax by trees with de Bruijn indices. A state assignment gives a value at each variable, computes the value at a binder from its body's state, and computes an application's value from its two child states. A language is recognized if membership depends only on the root state. A finite set of states suffices for a regular tree language, with indices written in unary if desired. A product handles two languages. All terms compared at the root are closed. Changes under binders insert closed terms.

Let K be the observer, possibly I. For each side choose a set of closed terms containing some representative of K A or K B respectively. Require that every β-reduct of a member remains a member. Disjointness implies **no cross-conversion**, by confluence. Disjoint raw colors on just the two reduction cones would give a weaker premise and are insufficient for the following proof.

## 2. Fixed points indexed by binary words

Use ⟨a,b⟩ = λp.p a b with p fresh. For every finite binary word s write Lₛ for its closed normal Scott encoding. The three cases take arguments e,l,r and return e, l applied to the tail or r applied to the tail. Order words lexicographically with a proper prefix first.

Make a closed normal Wₛ with the following forward reductions for every t and closed X.

    Wₛ Lₜ X  →*  F X     when t = s
             →*  A       when t < s
             →*  B       when t > s.

To quote a closed expression P externally, abstract a fresh j and replace every application M N recursively by j M′ N′. The code is normal. Supplying J = λx y.x y gives a path to the original syntax, without contracting original redexes. Write d = λc.c J. Use leaves λh x.h ⌜F⌝ x, λh x.h ⌜A⌝ and λh x.h ⌜B⌝. With a variable t as head, apply it to the three cases for s, then d and X. A matching bit uses a bound tail as head for the next three cases. An unneeded tail is ignored. Thus Wₛ has no redex and size O(1+|s|) for fixed F,A,B. This construction needs no quotation operation on λ-arguments.

    Vₛ = λv p.p Lₛ (v v Wₛ)       Zₛ = Vₛ Vₛ       Sₛ = Zₛ Wₛ.

Each Vₛ is normal. Then Zₛ → ⟨Lₛ,Sₛ⟩ and Sₛ →* Wₛ Lₛ Sₛ →* F Sₛ. In particular the terms are fixed without any termination test on F.

For s ≠ t put M = Vₛ Vₜ. It contracts to ⟨Lₛ,Zₜ Wₛ⟩. The second entry reduces to Wₛ Lₜ Sₜ and hence to the indicated target Y ∈ {A,B}. Thus

    M =β ⟨Lₛ,Y⟩,     M Wₛ =β F Y =β Y,     M =β ⟨Lₛ,M Wₛ⟩.        (1)

Changing the right half alone realizes the desired change with its entire surrounding syntax intact. Opposite orders give opposite targets.

## 3. The comparison

If s ≠ t and Vₛ,Vₜ have the same state, **Sₛ and Sₜ are inequivalent**.

Suppose otherwise and take a common reduct D. Mark the seed Zₛ in Sₛ and follow the marks to D. At a marked root contraction mark the new Zₛ inside ⟨Lₛ,Zₛ Wₛ⟩. A step elsewhere carries marks through ordinary substitution, including copying and erasure. There is no step strictly inside a marked seed, as the halves are normal. If one reads every surviving mark instead as Vₛ Vₜ, each step preserves the reading up to β. For a root step this is (1). For the surrounding steps the inserted term is closed and a marked seed has an application at its root, so cannot supply the binder of an enclosing redex. This argument also works starting with several disjoint marks.

Independently track Zₜ from Sₜ to D. The two groups of marks at D are disjoint. A seed has no proper redex and the two roots cannot coincide since the halves contain different normal labels. Put D inside K. Change the first group alone. By (1) and replay this gives K Y up to β. By confluence reduce to a member of the appropriate language. Track the untouched second group through this reduction. Change those surviving marks in the opposite order of halves. The resulting term

* remains in the same language, since each right-half replacement preserves the state, and
* converts to K applied to D with both original groups changed, by replay of the second group.

Starting with the other group produces a member of the other language convertible to this same term. This contradicts disjointness and forward closure. Empty groups cause no exception. Newly created unmarked copies need never be edited.

The residual argument is related to [A046](fixed-descent.md#two-changes-to-one-value). The new feature is that **just exchanging two normal subterms of equal state** implements the two changes, with their destinations determined by their order.

## 4. Quantitative consequence and a local version

If M labels use q states on their halves, there are at least ⌈M/q⌉ different fixed classes. Every single state fiber injects into the fixed classes. With finitely many states an infinite fiber suffices. With an effective finite automaton one can also take successively larger finite sets and find arbitrarily large certified families. More generally even an infinite-state separator must use at least 2ⁿ/k distinct states on the normal halves of length-n labels if F has only k fixed classes. This is a bound on this family of inputs, without requiring a finite state space for all syntax.

For a fixed pair of labels the proof needs less. On each side allow a set of checkpoints such that every reduct of the chosen representative reaches some checkpoint. On the side whose remaining edit is Zₛ ↦ Vₛ Vₜ, take all terms obtained by that edit at any disjoint subset of the literal sites of a checkpoint. On the other side take the opposite edit. If no term in one resulting set converts to a term in the other, the same proof excludes this collision. Indeed join with the chosen representative and continue to the checkpoint before making the second change. This condition concerns whole marked redexes. A finite-state separator is one sufficient way of checking it.

As a small regular example take D = λh u p.h h u p. For any closed W, the zeros D D W K₀ and D D W K₁ with distinct normal Booleans Kᵢ admit the disjoint languages R Kᵢ given by

    M ::= D D | λu.R
    R ::= M (any term) | λp.R p.

The last p is the immediately bound variable. The wildcard may contain bound variables. The grammars are preserved by capture-free substitution for free variables and by β-steps. In particular D D produces λu p.D D u p, and contracting (λp.R p) X gives an instance of R applied to X. One may take a permanently generating payload W. The proof does not need to control its reductions.

## 5. The proposed general separator is false

There are two β-inequivalent closed zeros U₀,U₁ such that for **every** closed K, no two disjoint forward-closed regular languages can contain representatives of K U₀ and K U₁. A zero has no abstraction reduct. Both zeros are fixed by I, so this is a counterexample to the separation premise as a general principle, not a finite count.

Enumerate triples of closed normal terms x(n,0),x(n,1) and a closed test hₙ taking these terms to K₀,K₁ respectively. Only the two inputs have to be normal. Interleave finite certificates of both reductions, and repeat every successful triple infinitely often. Every pair Vₛ,Vₜ from §2 with s ≠ t is included for **any** fixed F,A,B. Apply the half to I and first projection to recover its label, then inspect the first difference. A successful triple exists, so the enumeration can be made total.

Use normal numerals n and a closed normal code C for a step program. Set

    P(n,i) = λs.s C n x(n,i)        T = λc n x.c J c n x
    D = λh w p.h h w (p T)         Uᵢ = D D W P(0,i).

Here W is any closed term. The step program on c,n,x computes the nth test and applies it to x. From the resulting Boolean it computes the next normal input and returns λs.s c (n+1) x(n+1,i). Concretely, compile the total numerical searches on syntax as λ-programs on numerals, decode the selected syntax by a λ-interpreter, and put the input code c back verbatim. A decoded term convertible to one of the desired normal forms reduces to it by confluence. The step program does not have to know its own code. Take C to be its §2 code. Consequently P(n,i) T →* P(n+1,i).

**Different zeros.** In deterministic weak-head reduction every stop has at least one argument and the final one is P(0,i) with n successive applications to T, normalizing to P(n,i). The three head contractions in a round leave W unused. By [weak-head factorization](../formal/FrontierResearch/WeakHead.lean) any reduct has a last argument reduced from one of these. An abstraction is impossible. A common reduct would imply equal normal packets, hence equal indices and then equal bits by the certified test.

**Cofinal stages.** From any reduct one can reach D D W′ P(n,i) with n arbitrarily large, and then each subsequent stage, allowing the junk W′ to reduce. Start at a stage, perform one complete development, finish the two remaining head steps and normalize the new packet. D and the packet are normal. The first development thus only unfolds D D and develops the junk. These rounds are cofinal. Indeed a competing path of r parallel rounds can be joined with the first complete development with at most r−1 further rounds on the development side for r positive, by the triangle property for the first step. Postponing these r−1 rounds past the rest of the chosen stage preserves their bound by parallel diamond. Iterate. This is the rectangle argument of [A026](join-cost.md).

If a state assignment merges even two Boolean-separable closed normal terms, any representatives of U₀,U₁ can therefore reach equal states. First join the representatives with the originals, advance to a common later index displaying that pair, and use confluence on the junk. This also works in every common observer K. A reduction of K Uᵢ projects to a reduction of K z, with z fresh, by treating copies of Uᵢ and their derivatives as holes. No such copy can become the abstraction at an outer redex. Internal steps disappear in this projection and substitutions merely move, erase or copy holes. Join the two projected open terms, replay on both sides, and advance the finitely many surviving holes to the same later index and common junk. Closed insertions have the same states under binders. If all holes disappear, equality of states is immediate.

In particular a separator would have to distinguish **all** Boolean-separable normal inputs, including every distinct pair of the halves above. Hence neither finite states nor slow growth on the halves covers all inequivalent pairs.

## 6. Whole redexes get past this example

If F fixes A and B and K A =β U₀ and K B =β U₁, the sequence in §2 is nevertheless pairwise inequivalent. Apply the local test in §4 at the cofinal stages of §5. At a stage D D W′ P(n,i), every literal Zₛ lies inside W′. Both D and the packet are normal, D differs from Vₛ in binder structure, and no larger application on the outer spine has a literal abstraction as its left child. The edits thus leave the stage form intact with arbitrary junk. Opposite bits are still β-inequivalent by the last-argument proof, including across different stage indices. This conclusion works even with the [C022 payload](fixed-descent.md#all-fixed-representatives-of-the-actual-c) having unavoidable programs inside it.

The zero example tests why one must distinguish arbitrary changes of a normal half from changing it only within a specified redex. The local test is closely related to A046 and does not supply an unconditional separation argument. In particular if the generated class already equals one target, editing the displayed seed can take it to the other. For an unrestricted proof one would still need to exclude that coincidence for a suitable generator or escape it by a different construction. No proof here establishes either step.
