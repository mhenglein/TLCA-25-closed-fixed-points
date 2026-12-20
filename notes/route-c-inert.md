# Route C · Testing all three history substitutions · 20 December 2026

[Problem](../research/problem.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7884493680)
· [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7884414451).
Ordinary arguments in λβ. The full count remains open.

**Result.** In a single infinite example the two-name product is
already fixed on every pair of open solutions. The operator is injective
and no closed term exchanges the two selected answers. Still, at **every**
entry of one computable history with the two protected assignments,
neither output in (65) ever becomes fixed. Even the intermediate
test using Θ F can give a third fixed answer.

Use the quantifiers of [§§18.2 and 19.1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/universal-dec20.md#191-just-two-equalities).
A history consists of closed texts pᵢ computable from i, with
F pᵢ₊₁ = pᵢ. Write = for β. A point reaches the fixed set if
Fⁿ⁺¹ x = Fⁿ x for some n ≥ 0. A longer period alone does not suffice.

## Choosing the history without assuming a finite count

Suppose F has distinct fixed a,b and a closed t with **no repetition**
among Fⁱ t. One sufficient condition is injectivity and no lambda
reduct for any F output. Take t to be the identity and cancel any
common initial exponent. The remaining equation contradicts confluence.

Fix any computably enumerable list of true finite Boolean conditions
on equations between closed terms. Include the equations and rules of
a lambda theory as instances, a ≠ b, and any desired true inequalities,
for example the different labels of the classifier in (65). There is
a computable history with **no periodic entry**, admitting pᵢ = a
for every i in one extension of the list and pᵢ = b in another.

Use the [finite contradiction search](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/universal-dec20.md#172-two-possible-replies)
with a further possible reply. At stage s check bounded certificates
using only indices i ≤ s and increasing bounds on proof codes, list
enumeration and exponents. Give the first successful test a fixed
priority in a tie.

* A finite propositional contradiction using the list and assignments
  pᵢ = c for one common c in {a,b} gives reply c.
* A β-proof of Fʳ pᵢ = pᵢ for any r > 0 gives reply t.
* If neither succeeds, pₛ returns F applied to the next slot,
  **without evaluating it**.

Only finite syntax is inspected. Explicitly use a computable compiler
e ↦ Rₑ whose stage program uses the texts output by numerical program
e on i as the proposed pᵢ, and uses its own recursion for the continuing
branch. By the numerical recursion theorem take e computing the text of
Rₑ applied to the numeral i. This index computes syntax without running
the stage program. Thus at this index every bounded check terminates.
The program can recur by self-application with the successor numeral.

If a first reply occurs at s then pᵢ = F^(s−i) applied to that reply
for i ≤ s. No history equation at s is needed on this branch. A reply c
makes every assignment used in the contradiction true in β. A reply t
contradicts nonrepetition. Therefore every check continues, giving the
actual history equations. Fairness rules out every period. Propositional
compactness gives each extension separately. The extensions can identify
more terms than β. They need not preserve nonperiodicity of these entries.

## A product that passes the open test

Use [Mixed arguments §§4–7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#4-a-counterexample-with-unbounded-copying).
Our F is its **G**, b is A, a is Z(A) and L abstracts M in both arguments.
Use the following results of that ordinary proof. F is injective, all its
outputs have no lambda reduct, and L_b = F as operators, Lₐ b = a.
For all terms, even open ones,

    M(x,y) is F-fixed  iff  x and y are both F-fixed.

If both inputs differ from b, M(x,y) differs from a and b.
Consequently even the open solutions X,Y carrying two independent
names give F M(X,Y) = M(X,Y), with no delay or period greater than one.

For a closed fixed point combinator Θ and a single nonfixed p let
r = Θ Lₚ. Thus r = M(p,r). Use the **same** p in both tests.

| Expression | Result for this example |
| --- | --- |
| Lₚ a | Never reaches the fixed set, by reflection and injectivity. |
| Lₐ(Θ F) | Fixed. Equals a if Θ F = b. Otherwise differs from both a and b. |
| Lₐ(Θ Lₚ) | Never reaches the fixed set. Fixedness would force r fixed, then p fixed by r = M(p,r). Cancel any initial steps by injectivity. |

The first and third conclusions apply at **all** entries just constructed.
Neither one needs a choice of Θ. Even r itself never reaches the fixed set.
Thus the singleton fibre over a does not supply a finite step reaching a.

**No exchange.** Every binder of b and F is used. This property survives
reduction since no substitution discards an argument. In contrast no
reduct of a has this property. Every reduct can continue to a display
of [§7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/74a2f837c938edfd1f9506a2e58f885ac4c78b4d/notes/mixed-arguments.md#7-an-injection-by-repeated-duplication)
containing a leaf Z(t) with five unused binders in its literal generator.
In a join of E a with b, track the whole copies of a. They cannot supply
a lambda at the boundary, and no copy can remain on the b side.
[Replay the outside steps](route-c.md#a-necessary-condition-for-any-finite-count)
with any closed input. Hence E a = b implies E x = b for all x.
Still C(x) = M(a,x) sends b to a and sends a to a third fixed class.
So even the constant history at a refutes (62) here.

**An actual choice.** Put K = λx y.x, Ω = (λu.u u)(λu.u u),
R = λr t.f (r r t) and Θ f = R R (Ω K). This works for every f by
two contractions. At f = F, replacing Ω K by a free name gives a term
in which every binder is used and the name survives. The filling Ω K
cannot supply a lambda and its only step repeats it. Thus Θ F retains
an unused binder, proving Θ F ≠ b. The middle row really can differ.

## What changes under exhaustion

If the only fixed classes are a,b, a nonfixed p cannot be classified
by that list. The displayed example has infinitely many fixed classes.
It refutes the shortcut using just the open product, absence of an
exchange, the protected assignments and a singleton fibre. It does not
refute the implication with actual exhaustion.

## A finite choice of tests reduces to one universal test

Call a computable history protected when it admits the two assignments
above for the prescribed list, including a ≠ b. Fix finitely many tests
Pⱼ on closed terms, each computably enumerable and β-invariant.
There exists **one protected history p** such that for every j and i,

    Pⱼ(pᵢ)   iff   Pⱼ(y₀) for every computable F-history y.             (1)

No exhaustion or injectivity is needed. For each test failing somewhere
choose one computable witness history yʲ. This is a finite choice of
programs, with no claim of finding the failing indices effectively.
Keep the assignment checks. Instead of the period test, search at stage s
for any success certificate Pⱼ(pᵢ) for a chosen failing j and i ≤ s.
On a first success reply with **yʲ at index s−i**. Such a computed
closed text can be returned up to β by compiling to an SK tree on
codes and folding the tree with S, K and application. Bracket
abstraction gives β-equivalence, and this finite fold can reduce
without evaluating the terms it constructs. Earlier instructions
give pᵢ = F^(s−i) yʲ_{s−i} = yʲ₀. This contradicts the certified success.
All stages therefore continue, proving the forward direction.
For the converse the tail starting at i is a computable history.
The period test can run alongside these checks when t is available.

In particular suppose the fixed list {a,b} is exhaustive, F⁻¹(a) = {a},
and there are finitely many proposed pairs of programs C,D, each taking
b to a. The following are equivalent.

1. Every protected history admits a pair and an entry pᵢ where
   **both** C(pᵢ) and D(pᵢ) eventually reach the fixed set.
2. One pair gives C(y₀) = D(y₀) = a on **every** computable history.

On a protected history an eventual hit must equal a at the hitting time.
Indeed assigning pᵢ = b excludes a hit at b by the protected inequality.
Backwards cancellation now gives a at time zero. Apply (1) to the finite
list of conjunctions of the two equalities. The converse is immediate.
For (65) take C(z) = L_z a and D(z) = Lₐ(Θ L_z). Check D(b) = a
separately. Periodicity of Θ L_b alone does not supply this premise.
The equivalence leaves open a proof for a specially chosen history
or an unbounded choice of programs.

## Why testing for a persistent closed class fails

Use the separate [tree example](route-c.md#stress-test-for-the-restriction)
with b = D D (E L), E = Ω K, F x = H x b and
a = (λr t.F(r r t))(λr t.F(r r t))(E N) for N = λs t.t.
Here H exchanges inputs. Every solution retains **every closed β-class**
on demand, even though a and b cannot be exchanged.

Indeed the tree L evaluates a postfix SK program at a finite address
for any given closed term up to β, by bracket abstraction. No
normalization of the result is needed. The ancestors have bound
variable heads, so every reduct after that address is exposed retains
a subterm of that class. In F X the inert X and E L cannot supply a
lambda. The remaining term with variables for these two fillings uses
every binder. Thus a copy of the chosen address in E L survives.
Confluence transfers this to a suitable reduct of every solution X.

For the stronger test, call E B visible when outside every larger
subterm E B′. The tree argument shows that a reduct of b has only
E L′ visible, with L →* L′. Every reduct of a also has a visible E N.
Suppose Q a = b. Track whole inert a copies to a join with b.
Each surviving copy has its own visible E N, necessarily hidden on
the b side inside some E L′. Hence the whole copy is strictly inside
that E L′, since otherwise E N was already hidden within the copy.
It lies in L′ because Ω K contains no such marker.

Replay with b in place of every tracked copy. Each changed payload
still cannot reach two lambdas. Otherwise project that path through
the inert replacement copies of b and replay it with the earlier
copies of a. Neither lambda can come from b. This would give two
lambdas from L′, impossible. All E B fillings are still inert.
Outside them every binder is used, so no new visible E can arise
there, since K has an unused binder and cannot contain a filling.
Thus this reduct of Q b can never show a visible E N. Confluence
excludes Q b = a. In particular mutual retention of every closed class
does not even supply a swap.

Run `python3.12 -B experiments/route-c/inert.py`. Two reducers replay
the displayed generators and axes. The arithmetic tests include a
2-cycle and failure of backward cancellation. They do not certify the
underlying product theorem or the self-referential construction.
