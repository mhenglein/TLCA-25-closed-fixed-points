# Infinitely many choice values with no computable transversal

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896488014) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896560625) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/transversals.py)

**Ordinary proof sketch.** Call a closed W a choice if W g = g(W g)
for every closed g. One closed C has infinitely many distinct choice
values W C, yet **no computable infinite sequence of pairwise distinct
members** of these classes. This includes algorithms given C, any
finitely many answers, and all their proofs. They may output arbitrary
representatives without exhibiting W. The same holds for choices
satisfying the equation at a free g. Even trying to give a **finished
finite menu** containing n distinct choice values, allowing arbitrary
wrong guesses, fails for all sufficiently large n at which the
procedure finishes.

This goes beyond requiring [presentation certificates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/rotating-seeds.md#1-precise-statement).
The unrestricted fixed set of this very C **does** have a closed
injection from all closed β-classes. So the result does not answer
the [single operator question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/joint-transversals.md#5-realizing-the-example-by-two-equations)
for all fixed points. In particular even a computable bijection onto
the choice values from the infinite side of [the row test](route-c-orbit-tests.md)
is impossible. A proposed passage back to the original equation may
have to use answers outside all choices.

## A computable label on a larger promise

Use pure β. Let Ω = (λu.u u)(λu.u u), V = Ω Ω. Require just

    W Ω = Ω(W Ω),          W V = V(W V).

Write p(f) = W f, allowing any open expression in f with these tests.
By [Closed choices §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/closed-choices.md#2-why-the-tests-can-be-repeated),
its weak head path reaches f q(f) with q again passing. In fact Ω
cannot supply a binder. A displayed Ω on the first test must come
from f, since a literal Ω in that position would fail the second
test by cancellation. The remaining tests follow by cancellation.
Thus p is productive, exposing arbitrarily many unary f heads.

By [Rewired proofs §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/rewired-proofs.md#1-the-test-and-the-obstruction)
one can decide on this promise whether p(Ω) reduces to Ωʲ(A B)
for some j ≥ 0 with

    A = λd.Ω(d U₁ … Uₖ d),     B = λt₁ … tₖ d.Ω(d V₁ … Vₖ d).

Entries are unrestricted in their scopes. Use the unique k ≥ 0
as label, or ∗ for no such display. We use that ordinary decision
theorem, including its labelled depth bound, as a dependency. Removing
one exposed f does not change the label. One can add a prefix, and
a display at depth zero can always open once more to a ready pair.

Equivalently use the very same displays with f in place of Ω in
p(f). Indeed lift the reduction from p(Ω) keeping substituted copies
of Ω marked. They can only stutter internally and cannot supply a
binder. Each displayed prefix Ω must be marked, since otherwise
productivity fails at that depth. The Ω in A must also be marked
by opening the terminal redex. The Ω in B must be marked by supplying
the k preliminary entries and the last B, then using productivity
one further time. No mark can cover any other required structure.
The halves are abstractions, the d spines have variable head and
the last d is bare. A mark inside a loose entry is harmless. This
proves the lifting. The other direction is substitution.

## A list which keeps the last argument separate

Fix any computably enumerable equivalence D on ℕ and leave ∗ separate.
We realize equality of the tested outputs **exactly** by these labels
modulo D. Use the normal five-argument environment and the two alternating
pairs of prints in [Printed answers §§2–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#2-syntax-and-realization).
Keep the extra generator N and all block arities. With e the five
separate variables and e* the installed normal tuple, write

    C(e) = λx a.f₀ e a 0 (a x) (g₀ e a 0),    C = C(e*),
    C x → L(x).

L has one binder, then perpetual head computation, even when that
binder is supplied any term. The computation passes a x as data.
In particular C on any stack never gives a variable head. We change
only the following menus.

* At odd levels print p(C) against Θ C for every tested expression
  of label ∗, with Θ Turing's choice. It has label ∗ since on Ω
  its pending last operand is Ω until each new layer is exposed.
  Use a decoded closed program applied to the literal C as in the
  cited construction. Even before decoding this is p′(C) with p′
  passing the same tests, by conversion at a free f.
* At even levels link **every** open ready pair of arity k, specialized
  at C, to the standard one of arity k with all entries I. Also link
  standard pairs at arities related by D. These are links between
  inputs of C. There is no fixedness test on the loose entries.

Here is the literal implementation of the even prints. For one
ready pair take codes for programs U, G representing

    λd.d U₁ … Uₖ,            λt₁ … tₖ d.d V₁ … Vₖ

with f supplied as C. Decode the abstracted programs and supply C
if needed. Write m for the computed Church numeral k, h for the
current index and b = h I I. Use these expressions at free e,h,
inlining I = λv.v and expanding b separately at each use.

    Lₑ(T) = λa.f₀ e a 0 (a T) (g₀ e a 0),
    S = λr g t.r (g t),            Z = λg d.Lₑ(g d d),
    B₀ = m S Z G,                  A₀ = λd.Lₑ(U d d),
    raw = b A₀ B₀.

Inline Lₑ literally. Writing b C(e) T instead would leave an
application with last operand T after consuming B₀. That would
invalidate the pending comparison below. Use closed code interpreters
as in the cited normal construction.
Guard applications in the computing terms by h I I and put this
prefix before each U,G,m so that their heads are neutral before
installation. C(e) itself is normal at free e. Thus the entire raw
expression is normal in the templates. At every closed index spelling
convertible to its numeral the guards act as I. No evaluation of
loose entries is needed. Use total bounded trials, a reflexive standard
pair at zero and Θ against itself as respective fillers. All successful
requests eventually occur. No interpreter has to contain C literally
inside its own definition.

After installation B₀ equals B with C replacing Ω. Supplying k
arguments to B₀ reaches λd.L(G u₁ … uₖ d d) on the head path.
To see this, first run m on free s,z. It reveals k successive unary
s heads and then z by confluence at the numeral. With S,Z installed,
each s consumes one argument and appends it to g. The guard b
forwards its next argument on the head path, as seen by testing
b at a fresh name. These arguments work with arbitrary unreduced
index spellings.

A raw print has the form R B₀ with R convertible to a half A
at C. Its first head binder is L(R′ B₀), again with R′ convertible
to such an A at the same k. Initially R′ = U B₀. At later stages
R′ = G u₁ … uₖ B₀ for the arguments just consumed. Indeed U or
the partially supplied G on a fresh d exposes head d with exactly
k entries. Substitute B₀ and use the preceding paragraph. Thus
**every successor** is again an application with the same last
operand until its own first binder. Even portions of the head path
computing an entry list cannot consume that last operand early.
Consuming the final B₀ itself immediately exposes the binder.
In particular these claims concern the literal raw programs, even
though their conversions to ready pairs also hold.

By the list links, C applied to any specialized ready pair equals
C applied to the standard one of that arity. The standard pair
opens back to itself under C in k+1 steps from its first ready
redex, so it is fixed. An arbitrary ready pair opens to C applied
to another ready pair after the preliminary supplies inside the
argument. Hence the pair itself equals the standard fixed value.
Every tested p with numerical label reaches such a pair under finitely
many C layers. For ∗ use p(C) = C(q(C)) and the odd link on q.
This proves the upper bound and fixedness for every tested output.
Every standard label is attained by an open choice using I entries.

## Why the labels cannot merge further

Use three facts on the literal C.

1. If L(P) = L(d T₁ … Tₖ d) with d free then
   P = d T₁ … Tₖ d. The [forest score](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#3-balancing-an-unfinished-comparison)
   with weight one on this open payload class and zero elsewhere
   proves this. No closed print can match its free head. Use the
   same fresh names in the two forests, also allowing other external
   parameters.
2. If H(C) equals d T₁ … Tₖ d then H(f) reduces to d U₁ … Uₖ d.
   Run the open head computation. C at no arity can expose a
   variable head. Thus the open computation must already reach d
   with the stated argument count. Repeat on the last operand
   with count zero. The same reasoning works with other names free.
3. Suppose H(C) equals λx₁ … xᵣ.L(d T₁ … Tₖ d) with d the last
   binder and r ≥ 1. Suppose H(f) applied to r particular operands
   is productive. Then H(f) reduces to

       λx₁ … xᵣ.f(d U₁ … Uₖ d).

   Follow its open head through the binders. A bound head before
   or at r is impossible at C, where the result still exposes a
   binder. Divergence cannot supply it either. Encountering f early
   would require a bare f with exactly one binder missing, since
   applying the r operands must expose f with just one argument.
   But C cannot equal λd.L(d T₁ … Tₖ d). Apply to fresh d and use
   fact 1, which would equate d to a nonempty spine. At r a further
   binder would contradict productivity. Thus f occurs with exactly
   one argument. Apply facts 1 and 2 to that argument.

Give each numerical raw print and all its indicated successors
the colour [k] modulo D. Standard values already occur up to conversion via their
raw prints, so no additional pending form is needed. Include all
p(C) of label ∗ with colour ∗.
These descriptions contain every raw print, including on unreduced
indices, and both prints at each level have the same colour.

Minimize the size of a common reduct over conflicts of colours.
If it is an abstraction, factor both paths at their first binder.
In each case that binder is L of a source of the original colour.
For ∗ use the free head peel. Apply the cited forest comparison
with weight one on descriptions of the first colour and zero on
the rest. All smaller payload comparisons respect the weight by
minimality. Equal scores contradict the two colours.

At an application endpoint at least one source is numerical.
Its children still descend from R and B₀, respectively. For two
numerical sources the final operands force the same k by their
exact k+2 leading binders. Against p(C) of label ∗, factor the
head path of p(f) up to f q, then substitute C. The stop C q(C)
is excluded by C ≠ R, by fact 1. Earlier, take the immediate
operator to its first binder, leaving the final operand untouched.
This is possible since that operator equals R. In detail, exact
head factorization at the application endpoint gives a stop with
the two children reducing separately. The remaining head steps
to a binder in its left child come before the next whole contraction.
They are on the open path, since a stop at f with one operand was
just excluded and a different arity cannot end the open path.

We have therefore found a naked open redex (λd.P) Q on that path
whose halves after specialization equal A and B respectively.
Apply fact 3 to the left half with argument Q. Its body reduces
to f(d U₁ … Uₖ d). Contracting the redex shows that Q applied
to k entries and then itself is productive, by peeling the f.
Apply fact 3 to Q with these k+1 operands. Its body has the
required second shape as well. Hence p(f) reaches an open ready
pair of arity k, contradicting ∗. This finishes the separation.

## A single example and the remaining solutions

Construct an enumerable set J. Let D identify J to one class,
leaving all other numbers single. This construction of J is independent
of the operator and uses no oracle. Enumerate programs e that on input
n may output a finite list of child programs. Each child can try to
return one number. Dovetail all pairs n ≥ 3, e ≤ n and their children.

On a return j, put j into J unless it is among the first n−3
numbers currently outside J. No test for the last return is made.
The ith least number outside J (counting from 1) stabilizes. Only
events with n < i+3 can change that initial segment. There are
finitely many such jobs and each can emit only finitely many numbers.
Thus infinitely many numbers survive. At any single job, every
emitted number that survives is among the first n−3 final survivors,
since its rank can only decrease while it survives. So all its
emissions together have at most n−2 classes modulo D.

Now form the operator C above for this D. The tested outputs, ordinary
choice values and open choice values are the same set of classes by
the upper bound and the standard representatives. Given a proposed
term, a child searches for equality to a standard numerical answer,
returning the first matching label. It need not terminate. Thus any
partial algorithm proposing finite lists on input n can be compiled
into a parent of fixed index e, one child per guess. It can contain
C and arbitrary fixed information. There is no circularity because
the construction covered **all** program indices. For n ≥ max(3,e)
the menu covers at most n−2 numerical classes and at most one ∗.
This includes guesses with unknown status. In particular the initial
segments of a computable transversal are impossible.

For the full fixed set use X(t) = N t e* I from
[Printed answers §§2–4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/printed-answers.md#4-keeping-the-answers-apart).
Its head steps still reach L(X(t)). For clarity here is why the
separate injection argument survives the changed menus. Give all
numerical sources and productive specializations a single colour
and each X(t) the colour of t up to β in a disjoint copy.
Every literal print has the first colour. An application comparison
of X against a numerical source is impossible directly, since the
last operands I and B₀ differ in binder count. Use the cited compressed size
with the five installed normal generators and I as atoms. At a
binder use the same score descent. A pending X after consuming t
has only atoms left to supply. With p operands remaining its head
has p+1 binders and unused penultimate parameter, so cannot be
an atom. N has eight binders, the front and tail generators use
their penultimate parameters and I has one binder. Contracting
at the common endpoint therefore reduces compressed size. At an
initial X stop two X's force equal parameters. Against a productive
specialization, restore the C marks as in the cited argument.
They cannot be in normal constituents, and after either boundary
contraction they are abstractions or permanently head divergent
as appropriate. No mark can cover an application prefix of X,
which reaches a binder. Thus the marks lie inside t alone and
the restored open expression could expose a binder, impossible.
This proves injectivity and exclusion from all choice values.

**Limit.** My initial proposal counted a merger per link between
arbitrary submitted fixed terms. It lacked the control on pending
applications used above. A general fixedness proof need not present
either of the two halves at its next head step. The open question
is whether the whole fixed set of any single operator can be infinite
with no computable transversal. No inference here requires a finite
exhaustion hypothesis.

Run `python3.12 -B -W error experiments/route-c/transversals.py`.
Two reducers check the pending last operand through three openings
using a two-binder test constructor. Finite checks also exercise the
bare f alternative and the enumeration bound. They do not verify the
cited arity decision theorem or the universal comparison proof.
