# Integer offsets in the infinite images of the paired operators

28 December 2026 · [Question](actions-plan.md) · [Single positive answer](actions.md) · [Lean input](RankEnd.md) · [Checks](actions-replay.md) · [Reviews](../../reviews/interior28/actions.md)

**Claim and scope.** In [paired spectrum](../resolution/paired-spectrum.md) the two period tests give the same finite menu when the retained set is finite. Replace a positive period by a coherent backward history of arbitrary length. On the very same operators this admits a family indexed by an arbitrary closed β-class and an integer. It consists of pairwise disjoint nonperiodic orbits, with a single program for each representative working uniformly at every index. This is an ordinary consequence of the given-endpoint and printer arguments of paired spectrum §2. The [Lean test](RankEnd.md) checks the implication from four precise conditions given in §3 below. It does not construct the list program or verify its histories. The proof uses no equality beyond β.

## 1. Terms

Keep f fresh. Write Ω = (λx.x x)(λx.x x). Put

    S t = Ω Ω t,                 tₖ(x) = Sᵏ(Ω x),
    Δ = λd n.f (d d (S n)),      P(t) = Δ Δ t,
    M(d,k,x) = fᵈ(P(tₖ(x))),     Y(d,k,X) = λf.M(d,k,X).

The first formula for S is literal notation, including under the binder. Heights d,k are natural numbers. The payload x can be open during reduction. In Y we use a **closed** X outside the scope of any names. For F any one of the paired operators, with any c.e. selection set, we have

    Y(d,k,X) F = Y(e,l,Y′) F    iff    k + e = l + d  and  X = Y′.        (1)

Here and below equality of terms means β. Applying F adds one to d. Two contractions give P(t) →* f(P(S t)), so we can increase d and k together by any amount. In particular every representative is Fᵖ of the one with k increased by p, coherently as p varies. These facts and the reverse direction of (1) hold for **all** F. The forward direction for the paired tests shows there is no positive period, including at a single coordinate. The integer k−d and the β-class of X completely determine a representative at each test.

### Why change S?

An earlier attempt took S t = λb.b t with b fresh. It gave a valid open height calculation. When replaying reductions with holes, the other filling of a hole strictly inside an arbitrary x might refer to a surrounding b. Thus the same calculation does not justify stripping that binder from an arbitrary second reading. The witness of this gap concerns a permissive replay relation, not the actual list. The replacement Ω Ω has no such binder, differs from every guard Ω τᵢ and differs from the base head Ω. The first calculation remains in the replay.

## 2. Open displays

For a term r with no free names except possibly f, say it has a display if it is β-equal to **some** M(d,k,x), allowing x to use f. Say r is productive if it is β-equal to fⁿ u for some u at every n. A display gives productivity by repeated opening.

Every reduct of M(d,k,x) continues to M(d+j,k+j,x′) for some j and reduct x′ of x. Indeed complete development of one display reduces to the next, with complete development of x as its payload. The remaining step is the second head contraction. Use cofinality of complete developments. Conversely a directed reduction between displays cannot lower d. Strip its old f prefix. Every new f requires the two head contractions by weak head factorization, increasing the height by one. At a stop in the form P(t′), no extra f can have been exposed. Only internal work can have changed t. Rigidity of Ω and the two different tag shapes force equal heights of the remaining tags, with a directed reduction between the payloads. These facts give `toDisplay` and hence the open version of (1) by confluence.

In particular no term with a display can have a positive open f-period. More generally, suppose r = b and s = fᵖ b with p>0. If every **directed** display from r replays from s with the same d,k, even allowing a different final payload, b has no display. For otherwise take a display of r by confluence and cofinality. The replay has the same offset, while applying fᵖ subtracts p. This is `noReturn`.

## 3. Exact interface for the raw argument

Use the guard Z = Ω τᵢ, with τᵢ = λx.xⁱ x and i=j+1 at paired index j. Read a common raw term structurally, except that Z D can be marked. At this mark select the present content x of its **original** pack in D and read the whole term as f applied to the reading of x. A selection is a literal subterm, weakened under each intervening binder. It cannot acquire an intervening binder's name. This is `Part`. It can still depend on names external to the whole mark. They are tracked through the `Read` abstraction rule.

Let P(j,b) record the productive reading b of a print content exposed at level j of this list, including any subsequent reductions. In the formal interface j is a **level**, independent of the paired index. For a print below external binders, copy b by weakening its sole available free letter f to the distinguished name in that context. The following are the exact inputs of `readingRecord`.

1. **Crossing.** If the same D admits two different selected contents x,y, then x has no free name. It has a reading equal to the copy of a b with P(j,b), for j at most the node count of the raw Z D. The assertion is ordered and includes both orientations. No requirement is made when the two contents are literally identical, even if they occur at different positions.
2. **Ready.** Every b in P is productive at free f.
3. **Gates.** Each such b either satisfies b = f b, or for some p>0 there is one raw term of size **strictly below** j with two readings r,s satisfying r = b and s = fᵖ b.
4. **Installs.** If two displays with closed payloads become equal on substituting F, one raw term has two readings which are directed reducts of the two open displays. This last join has no prescribed bound.

Here is the ordinary application of [paired spectrum §2](../resolution/paired-spectrum.md#2-operators-and-readings). Use the actual histories of its literal one-binder lists with an old pack. At a change of position the [stage and tail comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-portfolios.md#positions-in-an-unfinished-list) places the first selected pack on a printed pack on the other side. The two wrappers survive and identify literal contents. Each level increase required descent into a strict child of the given endpoint. The printed pack started closed, even before decoding its program. There is no old argument or enclosing binder name in it. Reduction cannot add a free name. Mark the operator body of this printed application as in §2 there, reading the operator as λu.f u, and continue the marks in its reductions. This supplies Crossing including the bound. The set P need contain only the readings supplied by that procedure at the actual print on either side. It need not include arbitrary unmarked interpretations of its syntax.

Such a reading is β-equal to the default Θ (λu.f u), or to the selected program applied to λu.f u. The former has period one at f by β. For the latter the two certified periods and closed injectivity give productivity by the two-head argument of paired spectrum §2. Its certificate (3) in [§4](../resolution/paired-spectrum.md#4-a-bound-obtained-from-the-two-raw-comparisons) gives exactly the strict raw join in Gates. Use the original level of introduction. No second join (5) or negative test is needed here. Finally M is prepared for closed X and Y′. Install its completed f calls by the literal rule, take any common reduct by confluence, and use the two history lifts. These give Installs. This is the only use of arbitrary closed equality to supply readings of two displays. Claims about the given positions remain ordinary dependencies. A [separate test of this step](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8161951867) uses a comparison of unreduced arguments.

## 4. A first error cannot occur

With a fixed raw size bound q, assume that all print readings at levels below q have no display. Compare any two readings of one term of size less than q, without demanding that its proper subterms be productive. Use the following relation `Clash` on their syntax.

* Ordinary constructors agree recursively. When two marks take the same content, descend on that content and keep the ordinary f application.
* A mark on one side only gives f u versus Z v in one order. No mark fits inside Z, so its reading is literal.
* At different old contents we permit f a versus f v, where a is a copy of a term with only f free and **without** a display. The proof of this condition uses the first selected raw content x. By Crossing it has the print reading b. Reading x cannot introduce any name except f, by `Read.support` and weakening inside `Part`. Thus the left reading of x is a copy of a term a. Compare the two readings on x recursively, bringing the two copies back to the single-letter context. If a has a display, the replay below gives one for b by its productivity. This contradicts the assumed bound. The strict decrease for this recursion is in the actual raw syntax, even under a binder.

The formal `PairTrace` saves this smaller comparison with the level. `Read.compare` builds it without assuming display absence. `PairTrace.protect` subsequently derives `Clash` using absence. This order makes the dependence on earlier print levels explicit.

**Replay.** Any parallel step on the left can be matched on the right, retaining the relation. At a disagreement the term cannot supply a binder. Work inside the left filling can be dropped on the right. In the two-mark case a reduct of a copy remains the copy of a reduct and absence is β-invariant. At a contraction outside the disagreement use substitution with separate related fillings for all variables. This also covers copies, erasure and holes below binders. See `Clash.subst` and `Clash.playRed`.

If the right reading is productive, every display reached on the left gives a display at exactly the same d,k on the right. A prefix f cannot change to Z. A different old content there would make its left argument a display contrary to absence. In each Δ the only f call has argument d d (S n) containing the local binder d. It cannot be the copy in the two-mark case. The one-mark case would change the head to Z. With the left Δ so altered the first required f cannot appear. With only the right Δ so altered the second cannot appear. The rigid tags preserve all remaining structure down to the payload, which is still related by `Clash`. If both payloads are closed, they are literally the same. Every exceptional constructor has an actual free f on at least one side. This final statement only concerns the reached payloads, and requires closure of both.

Now induct on the level j of a putative print with a display. The default fails by period one. In the other case Gates gives a raw comparison strictly smaller than j, to which the previous argument applies using the smaller levels. The right reading is productive. Replay contradicts `noReturn`. This proves absence for every level. The unrestricted Installs comparison therefore gives the same offset for both sides. By cofinality both final payloads are reducts of the original closed inputs. Their literal equality gives X = Y′ by β. This proves (1).

## 5. Effect on the original search

For every closed H and arbitrary times m,n, use the programs above with payloads Hᵐ X and Hⁿ Y′. Equality at a *single* paired operator records both the offset and equality of those payloads. With the same offset this preserves the entire quotient at every time if H is injective, including an [injective singleton](../commands28/finite.md). This works with the same program parameters at every paired operator. The distinction can persist forever without a periodic return of the new values. The test only supplies nonperiodic histories. It creates no fixed point, supplies no bound on all solutions and gives no count for Q001.
