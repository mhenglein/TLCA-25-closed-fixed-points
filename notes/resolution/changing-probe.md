# A fixed comparison can distinguish every return time

24 December 2026. [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8029586762),
base a86a774. Use finite untyped terms and ordinary beta. The
[previous graph](return-tables.md) can try many common reducts.
Can a search over **all** common reducts and comparison lengths
always certify the period of one observation? First try a difference
hidden in a copy which never has to be opened for that observation.
The proposed route to the exceptional row would first bound the
wait for a short join, then use that bound when tracing the chosen
parameter in a purported merger. This note treats the first step.

## 1. What an edge implies

Use the [readings](return-readers.md#1-the-setting-and-result).
For any input A consider **all** finite readings which reach an
unevaluated output. They can stop at different depths and use
different paths through the exposed tree. Observe the value in
one fixed finite syntax algebra D, after the specified closing
substitutions. Include failure of a reading as a separate outcome.

Two covered inputs with matching tables on a common **exact**
pattern agree on this entire function of the reading. Indeed,
each reduces to the pattern. Success and displayed shape therefore
agree, by weak head factorization and confluence at each descent.
For the actual value apply the [paired cover argument](return-readers.md#2-carrying-finite-information-about-an-expansion)
to the requested reading. It applies also to the table realizations
using extra names in discarded arguments. Equality of the whole
functions is preserved by taking the chosen continuation T,
since a reading there can be made after that descent and closure.
Equivalently, the cover proof transports the tables through any
finite sequence of these operations. In this last version take
sequences of readings with closing substitutions after each.
There is no uniform bound on the number of descents in a test.

Consequently any path of exact table comparisons from the
literal input U gives an equality of **all** these observations
at its current vertex with those at the corresponding return
Tⁿ(U). This follows by induction from the preceding paragraph.
An edge may use any new common reduct, and can even account for
any positive number of returns at once. A reachable cycle implies
that two different return times have identical observation
functions. The conclusion still holds for a finite set of
auxiliary exact patterns with arbitrary starting descriptions,
provided the comparisons really are by matching the full tables.

## 2. A two-step reader and a one-round join in each direction

Write I = λx.x and [a,b] = λh.h a b, with h fresh. Use literal
templates. Define

    B = λd.[I,d d]            Q = B B
    P₀ = Q                    Pₙ₊₁ = [I I,Pₙ]
    C = λd p.[p,d d [I I,p]]  Uₙ = C C Pₙ.

Use the first and second fields for E and T. At every n the
deterministic head steps are exactly

    Uₙ → (λp.[p,C C [I I,p]]) Pₙ → [Pₙ,Uₙ₊₁].

The two consecutive inputs have a join with **one** contraction
on each side. At depth n inside the last argument expand Q by
B B → [I,Q] on the earlier side, and use I I → I on the later.
In particular U₀ =β T(U₀). This distance bound also holds for
consecutive E outputs. Every term in the example is closed.

Use D = {0,1}, application constantly 0 and binder constantly 1.
For the test indexed by k, take E, descend to the second field k
times and take the first field unevaluated. All intervening
pair binders are unused in the selected fields. The only other
head work is Q → [I,Q] as many times as needed. Thus the raw
result at Uₙ is

    I I     if k < n,
    I       if k ≥ n.

For m < n take k = m. The two values are 1 and 0. No two
observation functions agree. Section 1 rules out a cycle even
after any finite initial segment and any choices of joins or
positive strides. The obstruction is invisible in beta classes,
including the beta classes of all displayed results.

## 3. What to discard

Each fixed test k is nevertheless constant from k+1 onwards.
For E itself and **any** D, ordinary iteration of the single
operation v ↦ value([I I,v]) gives its values, starting at the
value of Q. Here this notation uses the constant table of the
closed inserted term under the fresh binder. One may prune the
whole last argument in C C Pₙ when computing E and T, retaining
its root value. This is precisely where exact match at every
descendant demanded too much. A proof using several requested
tests can prune below their maximal depth.

### All added applications can be needed on every later reading

Keep Q and define

    H = λa b.[I I,[a,b]]
    x₀ = Q                 xₙ₊₁ = xₙ H
    D₀ = [I,Q]             Dₙ₊₁ = [I I,Dₙ]
    G = λd p.p (λa b.[[a,b],d d (p H)])
    Vₙ = G G xₙ.

Now xₙ reaches exactly Dₙ in 1+3n weak head steps. At zero use
Q → [I,Q]. At each successor first expose the old pair, then
supply H to the binder and supply the two fields to H. Thus
Vₙ reaches [Dₙ,Vₙ₊₁] in 6+3n head steps. The initial comparison
holds. Q reduces to [I,[I,Q]] and Q H reaches [I I,[I,Q]],
which reduces to that same pair. Lifting through the applications
to H and the surrounding G G gives all successive comparisons.
The same tests as in §2 distinguish all times. Every application
to H added since time zero is consumed in the next reading,
then again in every subsequent reading using the retained copy.

For the requested two fields a single pruned pattern suffices,
G G [?,?] with independent wildcards. The initial last argument
reaches this pair. One reading on the pattern exposes its
pair, with last argument [?,?] H in the continuation. This
reduces to [I I,[?,?]], which can be pruned back to [?,?].
Apply [Return readers §2](return-readers.md#2-carrying-finite-information-about-an-expansion).
This uses the tables at the uninspected fields. Pruning the
whole argument as before would block the reading. The retained
disagreement is pushed to increasing depth even though the
computation opening the top pair grows without bound.

## 4. Check and scope

From formal/ at draft a86a774, Lean 4.33.1 on external
ProbeRows.lean, SHA-256
d9e4eaed3e6338828a1841d4e46ec7ca491761d30098e29453db7b58efd7d0db,
with `lake env lean --stdin`. PASS. ProbeRows.uStep, loop and
separate check the two-step reading, adjacent beta equality
through actual parallel reductions, and the distinguishing
syntax test for arbitrary m < n. The printed dependencies are
subsets of propext and Quot.sound. The reasoning about the
graph uses the ordinary arguments of the two preceding notes.

This kills a search relying on exact full tables, including
an unrestricted choice of common reduct. It does **not** refute
periodicity of any single fixed reading, a computable bound on
its first short join, or the possibility of recognizing the old
list position. Can the disagreements that
prevent a lift always be put in subtrees with no future demand
below their roots, or can one be forced to go deeper indefinitely?

**Follow-up.** [Return machines §§1–5](return-machines.md) settles the
two general questions left here. Even one fixed reading can fail
periodicity, and the proposed computable bound fails in general.
