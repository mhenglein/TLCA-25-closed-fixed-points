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

If |S(F)| is finite, E induces a **bijection** from S(G) to S(F).
In particular every F solution then ignores all omitted arguments.
If any solution reaching n lambdas retains one of them, the proof
gives a procedure generating infinitely many inequivalent solutions.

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
   for all sufficiently large d, H[fᵈ U] loses z for any closed U.
   Here H is a context possibly mentioning z, and f is closed.
   Use complete developments D and [cofinality](route-c-clocks.md#comparing-two-rates).
   Set Mⱼ(x) = Dʲ(f x), Δⱼ = λa.Mⱼ[a a/x], Pⱼ = Δⱼ Δⱼ.
   Filling x with a non-lambda commutes with one development if the
   filling also takes that development. Thus D Δⱼ = Δⱼ₊₁ and
   D Pⱼ = Mⱼ₊₁(Pⱼ₊₁). Starting with B₀(x)=H[x] and putting
   Bⱼ₊₁(x) = (D Bⱼ)[Mⱼ₊₁(x)/x] gives

       Dʲ(H[Y f]) = Bⱼ(Pⱼ),      Bⱼ(x) =β H[fʲ x].

   For large j the left side literally lacks z. Hence Bⱼ lacks z.
   Substitute U and use confluence to obtain a z-free reduct on the
   right. This allows arbitrary copying and erasure inside f.

## Factoring the input

Represent a marked call by [t₁,…,tₙ]. Read it on the left as u
applied to the kept arguments, and on the right as y applied to
**all** arguments, recursively translating the arguments each time.
Start with F (λz.[z]). Its left reading is F E(u). By (1) it reduces
to a common reduct with E(G u), necessarily λz.body with no free
omitted name in the body.

Lift that path on the marked syntax. A step inside a kept argument
lifts recursively. No step can use a marked call as a lambda, since
its left head is the free u. All other contractions are ordinary,
with substitution in **all** marker fields, even hidden ones.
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
are computed by the same rule recursively. No omitted variable
escapes, since untransformed fields occur only under the new λz.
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
the resulting body. All fixed X reach n lambdas by the weak head
test applied to X and L I.

Finally E is injective modulo β on terms reaching m lambdas. Apply
E(V) to fresh inputs and abstract the kept names, then contract the
m lambdas of V. For m = 0 just apply to the inputs. Hence E(V)
fixed implies V =β G V by (1), and the converse follows directly.
This proves the count including all solutions.

**Boundary.** No input is available to vary when all solutions have
no lambda reduct. Also (1) is an open hypothesis. Merely agreeing on
a list of closed inputs does not give the marked path. Run
`python3 -B experiments/route-c/composition.py` for the tests of (2)
and the exact finite approximation. No Lean checks are used.
