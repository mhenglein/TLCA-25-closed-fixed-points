# Route C · Passing arguments through a fixed point · 15 December 2026

[Problem](../research/problem.md) · [Issue 151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151).
Ordinary proof in λβ. The unrestricted count remains open.

**One argument.** Suppose F takes constant functions to constant
functions by the open equation F (λz.u) =β λz.G u for fresh u.
If even one fixed X has X z with no z-free reduct, there are infinitely
many closed fixed classes. Otherwise, provided all solutions reach a
lambda, the full count is exactly that of G via V ↦ λz.V.
A solution lacking a lambda reduct also gives infinitude by the
[weak head test](route-c-clocks.md#when-two-fixed-points-have-different-weak-head-trees),
since G has a fixed point and hence F has a constant one.

This covers F y =β λz.G (y (h z)) with arbitrary G and h. It also
covers **any** F having a fixed λz.V where V has no lambda reduct.
Indeed F (λz.V) reduces to λz.V' for some V →* V' by confluence.
Track the displayed V in the argument. It never supplies a lambda,
so every step outside its copies works with fresh u in its place.
Skip steps inside those copies. This gives F (λz.u) →* λz.B(u)
with no free z in B, as every tracked filling was closed and V'
is closed. Take G = λu.B(u).

## General statement

Write z for a list of n ≥ 1 fresh inputs and πz for a fixed proper
sublist of length m, possibly empty. Tuples in argument position mean
successive arguments. Put E(u) = λz.u (πz), omitting the application
when m = 0. Assume for fresh u

    F E(u) =β E(G u).                                            (1)

For m > 0 take G in the form λu.λv.B, with m inputs v. Replacing an
original operator G₀ by λu.λv.G₀ u v preserves (1) by β. The count
below concerns this G, since expansion can change the fixed classes
of G₀. For m = 0 use G as given.

**Dichotomy under (1).** Look for a positive d such that Fᵈ x, for
fresh x, reduces to n initial lambdas whose body uses none of the
omitted names.

* If such d exists, E induces a **bijection** from S(G) to S(F).
* Otherwise S(F) is countably infinite. In particular every finite
  case has a finite open witness. There is no claimed decision bound.

When a solution reaching n lambdas retains an omitted name, the
proof gives a procedure generating infinitely many inequivalent solutions.

## Two facts used below

1. A closed B with finite range on all closed terms is constant modulo β.
   More precisely, given k ≥ 2 distinct values B a₀,…,B aₖ₋₁ one can
   generate another. For an effective enumeration Mᵢ of closed terms
   and Church numerals ī, search all finite β-proofs in parallel for
   B (Mᵢ ī) =β B aⱼ. There is a closed D sending ī to a_{(j+1) mod k}
   **if** this search succeeds. Only numeral computation is needed. Checking
   coded finite proofs and enumerating syntax can use primitive recursion
   on finite trees and lists, represented by Church iteration with an
   accumulator. Unbounded search uses self-application to try the next
   code on failure. A finite selector returns the indicated closed a.
   Take i an index of D. If B (D ī) were on the list, the search would
   succeed and equate two adjacent values. Thus D ī supplies another
   input, without running the search. Repeat with the enlarged list.

2. Put Y f = Δ Δ, Δ = λa.f (a a). If H[Y f] loses a fresh z, then
   for all sufficiently large d, H[fᵈ U] loses z for any U without
   free z, including a fresh variable.
   Here H is a context possibly mentioning z, and f is closed.
   Use complete developments D and [cofinality](route-c-clocks.md#comparing-two-rates).
   Set Mⱼ(x) = Dʲ(f x), Δⱼ = λa.Mⱼ[a a/x], Pⱼ = Δⱼ Δⱼ.
   Filling x with a non-lambda commutes with one development if the
   filling also takes that development. Apply this first to a a under
   the binder and then to Pⱼ, literally an application for every j.
   Thus D Δⱼ = Δⱼ₊₁ and D Pⱼ = Mⱼ₊₁(Pⱼ₊₁).
   Starting with B₀(x)=H[x] and putting
   Bⱼ₊₁(x) = (D Bⱼ)[Mⱼ₊₁(x)/x] gives

       Dʲ(H[Y f]) = Bⱼ(Pⱼ),      Bⱼ(x) =β H[fʲ x].

   By cofinality the z-free reduct reduces forward to the left side
   for all large j. No free names are introduced, so the left side
   literally lacks z. Hence Bⱼ lacks z.
   Substitute U and use confluence to obtain a z-free reduct on the
   right. Likewise, if Y f reaches n lambdas omitting certain names
   in the body, so does fᵈ x for all large d. Indeed take H the identity.
   The prefix and absence now persist literally in Bⱼ(Pⱼ). Since Pⱼ
   is a closed application, all n lambdas must already belong to Bⱼ.
   Replacing the displayed Pⱼ by x preserves both properties, then
   confluence transfers them to fʲ x.

## Factoring the input

Represent a marked call by [t₁,…,tₙ]. Read it on the left as u
applied to the kept arguments, and on the right as y applied to
**all** arguments, recursively translating the arguments each time.
Start with F (λz.[z]). Its left reading is F E(u). By (1) it reduces
to a common reduct with E(G u), necessarily λz.body with no free
omitted name in the body.

Induct on the chosen left path, maintaining a marked term with that
left reading and a reachable right reading. Follow the address of
each contraction. At a marker a redex must lie in a kept argument,
since the free head u cannot supply a lambda. Descend into that
field, repeating at nested markers. Contract at the located redex,
substituting in **all** marker fields, even hidden ones.
For example (λq.[q]) N steps to [N] even if the left reading hides
the only field. For either reading R and a binder q fresh for u,y,
R(M[N/q]) = R(M)[R(N)/q]. Induct on M with capture avoided. At a
marker, substitute in every field and apply induction to each field
used by R. Selection of fields is fixed and the head u or y is
unchanged. At a lambda choose its binder fresh also for N. Variables
and applications follow directly.

This gives a marked λz.R whose right reading is a reduct of
F (λz.y z). In R every omitted name lies inside a hidden field,
perhaps inside another call. All binders are kept distinct.

## Changing how the inputs are passed

For any closed c define

    A_c(z) = λk.c (k z)                 T_c(w) = λz.w (πz) (A_c(z)).

There is a single expression Φ_c, uniform in c, with

    T_c(Φ_c w) =β F (T_c(w)).                                  (2)

To build Φ_c take λw.λ(πz).λa followed by the transformation of R
below. Keep ordinary variables, abstraction and application. For a
marked call with list t, let t* be the full right reading of t with
y replaced by T_c(w). Transform the call to

    w (transformed kept fields of t) (λk.a (λz.k t*)).

Here λz rebinds the original n input names just in t*. Inner binders
surrounding this call remain in scope. The transformed kept fields
are computed by the same rule recursively. Follow an omitted name
from the root of R. Until the first hidden field the transformation
follows ordinary nodes or kept fields. At the marker hiding it, its
copies occur only in full readings t* inside the new λz binders.
The displayed names k,a,w are fresh. For m = 0 the kept list and
its binder disappear.

Indeed when a = A_c(z), the last argument reduces to λk.c (k t*).
By induction the kept fields become the kept part of t*. Thus each
call gives T_c(w) applied to t*. This proves (2) by the right reading
above, since λz.T_c(w) z reduces to T_c(w) under its n binders.

## Using all closed inputs

For every closed c, L c = T_c(Y Φ_c) is fixed by F, by (2).
The expression defines a closed L. If S(F) is finite, fact 1 makes
L constant modulo β. For c = λp.I the omitted names disappear, hence
they also disappear from L I applied to the fresh tuple z.

Let X be any fixed point reaching n initial lambdas. Put
w₀ = λ(πz).λa.a X. Then T_I(w₀) =β X, by contracting the actual
lambda prefix of X. By (2), T_I(Φ_Iᵈ w₀) =β X for every d.
Fact 2 with H[w] = T_I(w) z now shows that X z loses every omitted
name. Conversely if X z retains one, L I and L (λp.I) are already
distinct, so fact 1 applied to L generates the sequence.
Finitely many erasures hold together by confluence.
Thus X =β E(V) for V obtained by abstracting the kept names over
the resulting body. In the finite case all fixed X must share the
n initial lambdas of L I, since a missing lambda is a finite weak
head difference. In particular Y F has them. Applying fact 2
again with f = F gives the claimed d. If there is no d, the count
is infinite and at most countable by finite syntax.

Conversely, given the open witness d, substitute an arbitrary fixed X
for x. Then X =β Fᵈ X reaches such a prefix by confluence, so is E(V)
as above, independently of finiteness. Finally E is injective modulo β
on terms reaching at least m lambdas. Apply E(V) to fresh inputs,
abstract the kept names and contract the first m lambdas of V.
For m = 0 just apply to the inputs. Hence E(V)
fixed implies V =β G V by (1), and the converse follows directly.
This proves the count including all solutions.

## An exact test for composition

For F y =β λz.G (y (h z)) openly, use the first applicable line.
An operator loses its input at depth d if its d-fold iterate applied
to a fresh variable has a reduct without that variable.

| Condition for some positive depth | Exact count for F |
| --- | --- |
| G loses its input | 1 |
| h loses its input | The count for G |
| Neither ever does | ℵ₀ |

Thus if h has two distinct fixed classes, only 1 and ℵ₀ are possible
for F. Indeed losing the input forces a singleton by substituting
each solution for the fresh name. Now Fᵈ x is β-equivalent to

    λz.Gᵈ (x (hᵈ z)).

Erasure by either power suffices. Conversely if Gᵈ v retains v and
hᵈ z retains z, so does the displayed body retain z. Track the copies
of x (hᵈ z) in place of fresh v. No copy can supply a lambda. Every
outer step projects to a step of Gᵈ v by replacing copies by v, so
some copy remains. Each surviving copy still contains z. Confluence
then rules out the specified open witness.

**Boundary.** No input is available to vary when all solutions have
no lambda reduct. Also (1) is an open hypothesis. Merely agreeing on
a list of closed inputs does not give the marked path. Run
`python3 -B experiments/route-c/composition.py` for the tests of (2)
and the exact finite approximation. No Lean checks are used.
