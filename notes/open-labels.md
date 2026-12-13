# Changing a return input inside an open label

13 December 2026 · [issue 95](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/95) · base `6e76275cc1c34f604c39ba736615bbf3103b0d4a`

## Route before formalization

Take [C016](../research/claims/C016.md) at n = 1 in [pure closed untyped β](../research/problem.md).
Test every classifier realizing its kernel. Start with the
[off-image argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8eba123614b8df1ed27293840a8af3d371885c8b/notes/general-return.md#6-a-necessary-condition-for-arbitrary-classifiers).
Give the term waiting for a finite certificate a sequence of reducts
with controlled subterms. Use the parallel diamond to check cofinality.
In a common reduct, track the slot input and the two arguments of the label
from different sources. Test overlap in both directions, including copies
and erasures. Ask for a positive finite witness before choosing the target.
First test a pair of distinct normal forms, then several targets and
arbitrary closed pairs. Check that any open equations follow by actual
replay. Probe whether they are inconsistent with the kernel, including its
diagonal block. Keep the general fixed-point question [Q001](../research/questions/Q001.md)
separate.

## 1. Necessary open equations

Write = for β-conversion, →* for finite β-reduction including zero
steps, and ⟨x,y⟩ for λs.s x y. Bound names are immaterial. Use fresh
variables and capture-free substitution throughout. Set

    I = e₀,     eᵢ = λx.x(x(…x)) with i+1 copies of x,
    W = λu a b z.z (u u b a),      T(a,b) = W W a b,
    c(x,y) = C ⟨x,y⟩,             p* = (v,u) for p = (u,v),
    Z(p) = T(c(p),c(p*)).

Take arbitrary closed C,U. Assume

* On closed pairs c has exactly the kernel E. All diagonal pairs form
  one class, (I,e₁) and (e₁,I) form a second, and every other class
  is a singleton, taking coordinates up to β.
* For all closed p, U Z(p) = c(p).
* For every closed **a,b**, U T(a,b) = c(q) for some closed pair q.

The last assumption only uses part of the range law. It includes slots
without any abstraction reduct. There is no assumption about the list,
head behavior or implementation of C.

**Theorem (ordinary proof).** Fix any positive integer m and **any**
closed pairs p₁,…,pₘ. Repetitions and exceptional classes are allowed.
There is a finite term H with possible free variables x,y and m pairs
of variables (aᵢ,bᵢ). Each occurrence of the latter variables is in a
disjoint block T(aᵢ,bᵢ) or T(bᵢ,aᵢ). Put dᵢ = (c(pᵢ),c(pᵢ*)).
Writing H[r] for replacement of x,y by the components of r, one has

    H(d₁,…,dₘ)                    = c(x,y)       with x,y free,
    H[pᵢ](d₁,…,dᵢ₋₁,(a,b),dᵢ₊₁,…,dₘ) = U T(a,b)   with a,b free, for each i.

The first line is a single equality of open terms. The second changes one
group at a time with all other groups fixed. H may be found by search
from the given syntax, on the stated assumptions. No rule passing from
all closed instances to an open equation is used.

Under both [return laws](../research/claims/C016.md), the same proof
gives a second term for V with c(y,x) on the first line and V T(a,b)
on the second, for the **same** dᵢ and pᵢ. Indeed the range law for U,V
and reversal invariance of E give V Z(p) = c(p*). Apply the theorem
to the reversed classifier with the order of its two slots reversed,
then exchange the variable names. One can also use the same argument
with V in place of U and q* in place of q.

## 2. A waiting term with small reducts

A zero is a term with no abstraction reduct. This property is invariant
under conversion by confluence. Write Kₗ for projection l of a tuple of
length 2m, namely λz₁ … z₂ₘ.zₗ. All Kₗ are distinct closed normal forms.
A tuple of that length is λs.s t₁ … t₂ₘ. If w is zero then w Kₗ is
zero and every reduct has form w′ Kₗ with w →* w′. In particular the
2m selected terms are inequivalent.

We use a computable construction for a search which receives the code of
its own closed waiting term w and may output a closed term.

* If the search succeeds with output t, then w = t.
* If it never succeeds, w is zero. Every reduct of w can be further
  reduced to some Sⱼ below. Each Sⱼ has only one redex, the indicated
  D D, and D differs from W. Each proper closed subterm of Sⱼ reaches
  an abstraction.

Here are details of the construction. Use J = λa b.a b, S = λa b c.a c (b c),
K = λa b.a and I above. For each program index e compile the following
closed λ-program F. Given d,p and the Church numeral for j, test by
bounded simulation whether program e on e has succeeded within j steps.
On success decode its output as a closed term. On failure return
d d ⟨p,j+1⟩, with the last entry the next Church numeral.
Use a total numeral computation and a Boolean branch, leaving the
unchosen branch untouched. On failure this gives **forward reduction**
to that expression on literal numerals. For instance, the bounded predicate
can be computed on the numeral before supplying the branches. Confluence
gives reduction to its normal Boolean and the successor reduces to the
next numeral. Decoding on success may use the syntax tree described next.

    P  = the normal Church tree of the bracket compilation of F
    D  = λd z.z (λp j.p J S K I d p j)
    Sⱼ = D D ⟨P, numeral(j)⟩
    w  = S₀.

The tree has variable leaves for S,K,I and a fourth variable for application.
Thus P J S K I →* F by [forward decoding](../formal/FrontierResearch/Generator.lean).
Use the [recursion theorem](../sources/README.md#simultaneous-labels-and-retraction)
to get e for the program that runs the specified search on the code
of S₀ computed from e. Compiling syntax from e requires no answer from
the search. In particular we need no test for divergence. If the search
succeeds after j steps, take j failed iterations and one successful one,
with step numbering starting at zero.

If there is no success, Sⱼ →* Sⱼ₊₁ starts by contracting D D. A parallel
round from Sⱼ either leaves it alone or performs just that contraction.
To prove cofinality, maintain that the current reduct reaches a state Sⱼ.
For another parallel step, use [the strip lemma](../formal/FrontierResearch.lean)
to push it past this path. Its image at Sⱼ reaches Sⱼ or Sⱼ₊₁, so the
property persists. None of the states is an abstraction, and no abstraction
can reduce to any state. This proves the zero assertion. D D already
reaches an abstraction in one step. All smaller closed subterms of D D
and all closed subterms of its argument are normal, hence abstractions.
In particular every reduct of w Kₗ can reach Sⱼ Kₗ. Its only possible
closed zero subterms **there** are Sⱼ and Sⱼ Kₗ. No Sⱼ Kₗ has W W as a
subterm.

## 3. Two histories

Mark an entire input T(a,b). Follow it as a whole during a reduction.
The [slot shapes](../formal/FrontierResearch/Slots.lean) record the
current slots, allowing pending binders and wrappers λz.z t. They apply
also to open slots. At an internal reduction keep the whole mark. When
an external application consumes a marked abstraction, the abstraction
must be a wrapper. Carry the mark to the inner shape with the order
exchanged. At ordinary outside contractions substitute the marked
argument, including zero or many copies. Thus disjoint marks remain
disjoint within this history.

More explicitly, mark each surviving occurrence with the parity of the
number of such external consumptions in its ancestry. In any endpoint
replace these marked subtrees by raw T(a′,b′) in the indicated order.
The result converts to the source with the original input changed to
T(a′,b′), even for free a′,b′. This follows step by step. Inside a mark
the replacement is unchanged. At the crossing, unroll once to obtain
T(a′,b′) t = t T(b′,a′). Elsewhere use ordinary substitution. With its
original slots each mark converts to its indicated replacement. The
same proof works for marks started part way along a path. For the
underlying wrapper calculation see [marked replay](../formal/FrontierResearch/PairedReturn/Marks.lean).

In particular U varies on slot inputs by the first two assumptions.
Every reduct of U T(a,b) retains a mark, since an empty history at the
endpoint gives one value for all a′,b′. Each shape contains W W, even
under pending binders. It follows that no c(p) has a normal form.

For a different history start at c(u,v) with u,v closed zeros, marking
the two individual arguments. Each surviving mark is a reduct of its
source, still zero. It cannot supply the operator abstraction of a
crossing. An internal reduction disappears on replacing the mark by x
or y. All outside steps replay with the two free variables, so the
endpoint with those replacements is an actual reduct of c(x,y).
This argument needs no claim that u,v stay syntactically unchanged.

## 4. Waiting for a common open term

First take pᵢ = (v K₂ᵢ₋₁,v K₂ᵢ) where v is any waiting term of §2
whose search never succeeds. Each pair is a singleton under E. Use a
new waiting term w, writing

    bₗ = w Kₗ,       Bᵢ = T(b₂ᵢ₋₁,b₂ᵢ).

An instruction to choose pairs rᵢ means to output the tuple with entries
c(rᵢ),c(rᵢ*) in successive positions. On that outcome Bᵢ = Z(rᵢ)
for every i. Dovetail the following finite certificate searches with
any fixed tie rule. They run on the original syntax throughout.

1. If U Bᵢ = c(q) and the first argument of q reaches an abstraction,
   choose (Ω,I) at every position, where Ω = e₁ e₁. For the second
   argument use (I,Ω).
2. If U Bᵢ = c(q) and q is diagonal or in the selected transposition,
   choose (I,e₂) everywhere. Make the same choice if either argument of
   q converts to w or to **any** bₗ.
3. If the finite diagram below is found, choose rᵢ = pᵢ at every position.

Neither 1 nor 2 can win. A win forces q E rᵢ by the data equation
and the exact kernel. All the proposed rᵢ in these tests are singletons.
In 1, Ω never reaches an abstraction. In 2, I and e₂ are distinct
normal forms, neither equal to a label. After this choice every bₗ
is a label. Also w is a tuple with 2m arguments at the bound head.
I has none and e₂ has one. These head arities persist under reduction.
The scheduled choice therefore contradicts the certificate that
triggered it.

The finite diagram in 3 consists of the following syntax and paths.

* There is a reduction c(x,y) →* O in the two free variables. In O there
  are m pairwise disjoint groups of closed slot marks, each occurrence
  with its orientation. Groups may be empty at this test.
* For each i give a closed pair qᵢ = (uᵢ,tᵢ), a proof U Bᵢ = c(qᵢ)
  and a reduction from U Bᵢ, following its initial mark by §3. Its endpoint
  is O with each occurrence of x filled by some reduct of uᵢ and each
  occurrence of y by some reduct of tᵢ. Give these paths too. Different
  occurrences may have different fillings. The surviving marks are
  exactly group i at the displayed sites and orientations together
  with any number wholly within individual fillings, allowing equality
  with a filling. The marked syntax for the other groups is left
  unchanged in this comparison.

This is computably enumerable. One can follow ordinary single steps
and verify all positions. In particular 3 does not ask that any term
be zero or that a future branch stay disabled.

**Existence if no search wins.** Under this supposition w has the
properties of §2. By the range assumption take witnesses qᵢ. Searches
1 and 2 ensure that each argument is a zero inequivalent to w and
to every bₗ. For each i take a common reduct of U Bᵢ and c(qᵢ).
Keep both histories of §3 independently.

Extend the common reduct by finishing every surviving Bᵢ shape to
wrappers around a raw T and reducing its slots to states Sⱼ Kₗ as
in §2. These steps take place wholly within the mark. The only
closed zeros inside such a finished mark are convertible to w
or to one of its two selected terms. Indeed W W, W W a and the
whole raw T reach abstractions, W is normal, and the extra application
under each wrapper has its bound variable free when viewed on its
own. The slots themselves were checked in §2. Thus no residual of
a qᵢ argument lies inside or equals a finished mark. The opposite
containment is possible.

Replace the residuals of qᵢ arguments by x,y. This gives a reduct Oᵢ
of c(x,y) with displayed Bᵢ marks disjoint from those variables.
Keep the other Bᵢ marks within the removed fillings in the closed
history. By finite confluence join all Oᵢ to one open term. Along each
further open reduction, replay it separately on the corresponding
filled term. An open redex has an actual abstraction as operator.
It therefore contracts after every pointwise filling, copying or
erasing whole fillings. Marks inside them remain inside copies.
The displayed marks continue by §3, and remain closed. These facts
also hold when the operator is a displayed wrapper. No step has to
reduce a filling.

At this common open term marks from different histories might overlap.
Choose the outermost displayed marks and finish and clean them again.
Two colors cannot coincide at a root. Slot recovery would equate two
w Kₗ with distinct selectors. While reducing inside an outermost mark
it remains there, and any inner marks of other histories stay within
it or disappear. A surviving inner mark of a different color would
have a closed zero slot equivalent to w Kₖ for a selector of that
color. This is impossible in the clean outer mark. Indeed the possible
zeros just listed include w itself, but **w cannot equal w Kₖ**.
If equal, take a common reduct and extend on the w side to Sⱼ.
The reduct from w Kₖ has final argument Kₖ, while Sⱼ has final
argument a Church pair. The selector has at least two leading binders
and that pair has exactly one. The other possibilities fail by
distinctness of selectors. Consequently the finished histories have
disjoint displayed groups. Replaying these additional open steps
on the filled histories gives exactly the diagram.

This contradicts the assumption that all searches run forever.
The program must succeed, and only 3 can win.

## 5. After the search

When 3 wins, Bᵢ = Z(pᵢ), hence qᵢ E pᵢ. The pᵢ are singleton
pairs of distinct zeros, so their corresponding arguments are
convertible. For each i extend **only the fillings** in its closed
history to states of v followed by the corresponding selector.
This uses confluence with the chosen coordinate of pᵢ and §2 for v.
No such state with selector contains W W. Therefore every mark inside
the fillings has disappeared. This last erasure is essential. Merely
knowing that the other history exposed a free variable would not
justify changing a mark hidden inside its filling.

In O replace each displayed occurrence by T(aᵢ,bᵢ) or T(bᵢ,aᵢ)
according to its orientation. This is H. Restoring every group to dᵢ
gives the first equation by conversion at disjoint sites. For group i
the extended closed history now has only its displayed marks. Replay
with a,b free gives U T(a,b). Convert all other displayed groups to
their defaults and the finished fillings to the corresponding arguments
of pᵢ. These changes are at disjoint positions, proving the second
equation. No group could in fact have been empty, by variation of U.

To obtain **arbitrary** closed pairs r₁,…,rₘ, let v itself wait for
the two families of open equations in §1 at pᵢ = (v K₂ᵢ₋₁,v K₂ᵢ).
This is a positive search for finite syntax H and finitely many β-proofs,
checking also the block condition. On success output the tuple of
the raw coordinates of r₁,…,rₘ, in order. If this search never succeeds
then §§4–5 apply to this very v. They prove the existence of what it
seeks, a contradiction. Thus it succeeds and pᵢ = rᵢ coordinatewise.
Conversion in the certified equations finishes the proof. This second
search avoids any inference of a particular representative from E at
a diagonal or transposed pair.
