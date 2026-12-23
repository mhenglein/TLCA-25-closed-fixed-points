# A fixed point at its own parameter

23 December 2026. #149 and #150. Base 64b2ab6. Test the proposal to
recognize all fixed points by computable choices on nearby parameters.
Can a single jointly injective binary program force every such choice
at one row, even if a single computable family separates all tags in
every other row? Try allowing names, partial procedures and arbitrary
proper c.e. exceptions. The separation test must include divergent tags
and reductions below binders. Check the key projection to a smaller
comparison on Lean stdin. If the diagonal only determines computable
choices, do not infer an upper bound on the other solutions at that row.

## The construction

Use pure β on all finite closed terms, modulo renaming of bound letters.
Write ⟨x,v⟩ for λk.k x v and L(M) for the *literal* result of inserting
M into the list abstraction of [C021](../../research/claims/C021.md).
Take

    F(v,x) = L(⟨x,v⟩),           D(v) = F(v,v),           p = point(D).

Here point(D) is (λr.D(r r))(λr.D(r r)), with D abstracted as a unary
term. Use the actual installed syntax in these expressions. A trial
consists of two closed words v,w and finite β proofs

    D(v) = v,                    D(w) = w.

On success the print pair is ⟨v,v⟩ and ⟨w,w⟩. On failure it is two
copies of ⟨p,p⟩. Use all trials. As in the
[installation by numerical self-reference](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/fixed-endpoint.md#literal-dispatch-and-sparse-addresses),
a program can build the syntax of its list from its own index before
checking proofs. No evaluation of the resulting term is used for this
check. More explicitly, fix the index-to-syntax template first. Use a
universal evaluator on a numeral for that index and a trial number,
returning a closed term from the computed syntax by an interpreter.
Use successor by two for the C021 level, successor by one for the back,
and zero as the start. Give this template the index of the total
procedure checking the proposed trials for that very template, by
the recursion theorem on program indices. The raw terms at each index
need only **convert** to the indicated packets. At an invalid trial the
fallback is computed as syntax too.

First D has exactly one fixed class. It fixes p. For any two of its
fixed points the two corresponding packets are linked, hence D(v)=D(w)
by realization, hence v=w. It follows that **every end** of the
list equals ⟨p,p⟩. By the kernel theorem the classifier is injective
on closed classes. Pair cancellation makes F jointly injective. In
particular each row x ↦ F(v,x) is injective, and two rows at unequal
parameters have disjoint images.

## What any effective choice has to do

The argument here applies to **any** closed binary F for which
v ↦ F(v,v) has unique fixed class p. Even joint injectivity is optional.
Let E be any proper c.e. set of closed classes, meaning its saturated
set of names is c.e. Let h be a partial algorithm on syntax. Require
only that on every name v outside E it halt with a closed x satisfying
F(v,x)=x. No respect for change of spelling is needed. There is a name
v of p on which h halts with a name of p.

Choose q outside E. On input v race two searches.

1. When h(v) returns x and a proof F(v,x)=x is found, return x.
2. When v enters E, return q.

This is a total algorithm. It has a fixed name up to β. Indeed a
closed term can wait for the output syntax of a partial computation
and then interpret it. On a program index i form the computable name
b(i) of such a term waiting for program i run on i. Take a program
with index e which on i applies our total algorithm to b(i). The name
b(e) then agrees up to β with the output at b(e). The second search
cannot win there. Thus x=v and F(v,v)=v, proving the assertion. This
proof does not use a fixed-point combinator for a map on syntax.

In particular this holds with E the single class p. Every
class-respecting choice defined and correct off p is also defined
at p on at least one spelling and there its value is p. For a closed
term giving the choices, *all* spellings at p therefore give p. Another
consequence is that any c.e. saturated binary test admitting at least
one fixed answer in each row outside E admits (p,p). Just search for a
passing answer and a proof of its fixedness in parallel over all names.

## The other rows

A single closed program gives fixed points at every row, with the
following exact kernel. Use capture-free literal insertion, writing

    U(v) = λr t.L(⟨r r t,v⟩),       T(v,t) = U(v) U(v) t.

Two head contractions give F(v,T(v,t)). At p every closed t gives p
by the preceding argument, since the choice with that t is a closed
program in v. But for any v ≠ p,

    T(v,t) = T(w,u)    implies    v = w and t = u.                   (1)

The first conclusion follows from joint injectivity. For the second,
suppose t ≠ u and minimize the size of an actual common reduct R.
By [exact head factorization](../../research/claims/C019.md) a stop
before the two head steps is an application whose last operand is a
reduct of the input tag. This allows arbitrary reduction in the pending
binder and in the tag. A later stop is an abstraction. So both sides
have passed those steps and R is a common reduct of the literal F
outputs at their corresponding inputs.

[C021](../../formal/FrontierResearch/Links.lean#L188) gives a finite
chain between their old packets, using only the two old packets and
raw ends. Every join edge has a common reduct strictly smaller than R.
A printed end cannot be equal even to the first old packet because
its parameter is p. The old packets are literally different by t ≠ u.
Thus a join edge connects the two old packets directly, in one order
or the other. The first coordinates then have an even smaller common
reduct by pair projection at this very endpoint. This contradicts
minimality. In particular every other row has exactly countably
infinitely many closed fixed classes. The same proof applies to any
list whose ends all have parameter p, independently of how the
first coordinates were selected.

## A check on what the choices do not measure

At p the same term with open tag z t, where z is fresh and t closed,
gives an injection of closed classes into **open** fixed classes for
the row. Every reduct has exactly one z, applied to a reduct of t.
Here is the position argument. The literal C021 template around its
original input retains that input exactly once, protected as an
argument of a variable, even in pending stages. See the
[slot calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct).
Inside the pair the first component is likewise protected. Thus any
reduct of U(p) is still a double binder around a reduct of the outer
template with the one subterm r r t at this protected position. While
r is bound this subterm cannot change. For two independently reduced
copies applied to the open tag, the first contraction creates a pending
binder with a protected copy of the same kind of computation at the
bound letter. The second substitutes the tag there. This is a grammar
closed under reduction. Inside a pending binder use the same grammar
with its formal argument in place of the tag. Outside it, the supplied
tag can only reduce internally before substitution. In an already
exposed template no reduction crosses the protected slot. Equivalently
this is the one-occurrence argument for
[the constant-list control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/open-fixed-equations.md#one-closed-class-need-not-suffice)
with an extra closed parameter in the pair. A common reduct therefore
equates the arguments after z. Yet **every closing substitution** for
z gives p. Closed injectivity of the row and this simultaneous
agreement do not allow replacing the tag by a free letter in a proof
of agreement.

One can also force the entire periodic set at p to be the singleton p.
In a second installation add trials with any finite proof that a
closed x is periodic for the actual row at p, linking ⟨x,p⟩ to ⟨p,p⟩.
Keep all the diagonal trials. These still prove uniqueness of the
diagonal. The new links give F(p,x)=p, so periodicity forces x=p.
All ends are again ⟨p,p⟩ up to β and every conclusion above still
holds. In particular even this variant separates all the open tags.
No assertion about a further closed point at p in the first
installation follows from the second one.

## Evidence and boundary

Lean 4.33.1 on 64b2ab6, from formal/ with
lake build FrontierResearch.Links FrontierResearch.TwoClasses.Return
and lake env lean --stdin, external OwnRow.lean, SHA-256
6335caa0f71799a5f6dea02edc3493d7d1347f1c16634b9fac6a3e1c6d36e983.
In namespace FrontierResearch.OwnRow, Prints assumes validity and
coverage of the diagonal trials up to β for the given list data.
Under that assumption one, jointly and off check diagonal agreement,
joint injectivity and (1). fixedSample checks the literal tagged
unfolding. faithful requires only the exclusion of other keys at
printed packets. The axiom reports contain at most propext,
Classical.choice and Quot.sound. The dispatcher, the algorithm
argument, the open-tag grammar and the second installation are
ordinary arguments.

The fixed count at p of the first program is **not determined here**.
An extra fixed point would evade all the class-respecting search
procedures above. Agreement at this row cannot be used to replace
exhaustion of arbitrary fixed equations. The direction needed for
[the exceptional-parameter reduction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/exceptional-row.md)
would require a searchable cover of *every* solution in the other
rows excluding one fixed class at the key. Even proving an extra
point at p would leave this additional requirement.
