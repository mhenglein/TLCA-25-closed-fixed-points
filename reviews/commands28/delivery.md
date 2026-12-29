[Back to the price review](price.md) · [Formal decoder](../../notes/commands28/Moving.md) · [Replays](../../notes/commands28/price-replay.md)

**Read this correction first.** The original plan tried a wrapped numeral. The independent report below switched to a simpler successor. Its §3 used π ambiguously for zero and the translated zero. Use t₀ = tr(π) = λe c.e π π, exactly as in the actual Python run and Lean. The symbols equating an address to a numeral in §§3–4 mean reduction by a free path, never literal equality before reduction. In particular S t must first expose its operand for the next e. At §4 the worker argument for the left value is the even address 2i. Apply the same rule to the odd address 2i+1. The tested normal successor body has already inlined the small reduction that Lean performs in advance. The extra application handler A_R is optional. The ordinary delay control named delay_cost is archived as DelayRaw. Its mixed analogue is Slow.spent in Moving.

The first objection at the abstraction handler was withdrawn after reading brUse. We retain the suggestion for comparison. It proposed inserting an extra box around λx.Q(M) in Q and using λf y.((f π π) π π) box(y). This suggestion has no role in the proof. The code used and replayed is the direct version in [the proof](../../notes/commands28/price.md#3-generating-actual-syntax).

# Fast-delivery audit for the C025 indexed addresses

28 December 2026. Private scratch for issue #150 comment 8152301504.

## Question

Can the `heights.md` two-binder delivery be specialized to the actual C025
raw addresses `e index(i)` and `e (d (index(i)))` so that arbitrary closed syntax is
printed **literally**, with zero mixed cost for only contractions whose
operand starts with two lambdas (regardless of the operator), while the
deliberate `I` supplies in the C025 delay still cost one round?

## Assumptions and exact target

- `pi = lambda x y. x` and `box(u) = lambda a b. u`.
- `tr` is the first syntax translation from `heights.md` §3.
- `code(v)` is the normal two-constructor syntax code for an arbitrary
  closed finite term `v`.
- `G_j` is the second translation, with `G_E(v)` reducing to the literal
  term `v` without contracting the restored application itself.
- C025 uses `t = pi`, `d = lambda u. lambda e c. c pi pi box(u)`, and
  `s = lambda u. d (d u)`, so `index(i) = tr(2*i)` and
  `d(index(i)) = tr(2*i+1)`.
- Raw delivery must work for the actual `index(i)`, for both `e(index(i))`
  and `e(d(index(i)))`, and for arbitrary finite computations of the syntax
  program.

## Mixed cost

Mark a selected contraction free iff its operand starts with at least two
leading lambdas. The operator is irrelevant. A literal `I` has only one
lambda and is therefore **charged** here. Every other selected contraction
costs one. This audit must not silently revert to the old
operator-or-operand convention.

## First falsifiers

1. A variable, abstraction, application, and nested open term under a
   binder: verify `tr(M)` simulates each beta step with only two-binder
   operands and preserves literal binders/environments.
2. The direct `d` and `s` path: verify that `d` and the inner/outer `d`
   contractions are free and produce exactly the next translated numerals,
   with no accidental double/successor collision.
3. `tr(code(v)) box(A_j) box(D_0)`: check application, binder, and variable
   cases, including arbitrary normal and nonnormal closed `v`, and show the
   result is the literal `G_j(v)` rather than merely beta-equivalent.
4. `e(index(i))` and `e(d(index(i)))`: check the `C` computation and handlers
   do not charge a hidden `I` supply and that `G_R(v)` is reached without
   opening the bottom application.
5. Duplicate/successor addresses: prove the normal `t_i` are pairwise
   distinct and that an `E t_i`/`E(d t_j)` collision cannot make the
   dispatch ambiguous; if collision is possible, record the exact weaker
   statement needed by C025.

## Stop rule

Stop on a complete ordinary proof, a concrete counterexample to literal
delivery or address uniqueness, or five failed variants at one obstruction.
Use the existing formal Lean declarations where they match the premise;
do not modify the repository. Archive exact stdin inputs and diagnostics in
this directory.

---

# Literal C025 delivery under the mixed cost

28 December 2026. Independent proof sketch for issue #150 comment 8152301504.

## Cost convention

For this audit a selected beta contraction is free only when its operand has
two leading lambdas. The operator is unrestricted. In particular a literal
`I = lambda x.x` is *not* free: every deliberate `I` supply in a C025 delay
costs one round. The terms used below are `pi = lambda x y.x` and
`box(u) = lambda a b.u`; both are two-binder operands.

This is the only cost convention used below. It is weaker than the older
operator-or-operand convention, so no free `I` step is being smuggled into
the C025 delay.

## 1. Boxed translation simulates arbitrary syntax literally

For a term with variables, define

```
tr(x)       = x pi pi
tr(lambda x.M) = lambda x.tr(M)
tr(M N)     = tr(M) box(tr(N)).
```

The binder names are chosen fresh in `box`. The key local calculation is

```
tr((lambda x.M) N)
  = (lambda x.tr(M)) box(tr(N))
  -> tr(M)[x := box(tr(N))]
  ->* tr(M[x := N]).
```

The second arrow contracts only occurrences
`box(tr(N)) pi pi`. Each of its two contractions has operand `pi`, hence is
free under the mixed convention. This remains true for copies under a
binder: capture-avoiding substitution and the fresh binders in `box` give
the same calculation at every occurrence. Lifting the calculation through
application and abstraction proves the following useful form:

> For every finite beta path `M ->* N`, `tr(M)` reaches `tr(N)` by a path
> whose selected contractions all have a two-binder operand.

The conclusion is literal syntax, not merely beta equality. In particular,
it applies when `M` or `N` is a nonnormal closed term. The path never needs
to reduce the translated copy of `N` before installing it.

## 2. Literal code and the second translation

Use the normal syntax code:

```
code(v) = lambda a b.Q(v)
Q(x)     = x
Q(M N)   = a Q(M) Q(N)
Q(lambda x.M) = b (lambda x.Q(M)).
```

The code is a normal finite tree for every closed `v`; `v` itself need not
be normal. A suitable total syntax program can compute this tree from a numerical
index by ordinary recursion on the first-order syntax. Its output is the
literal normal `code(v)`, not a term merely convertible to it.

Define

```
G_j(x)       = x
G_j(lambda x.M) = lambda x.G_j(M)
G_j(M N)     = j box(G_j(M)) box(G_j(N)).
```

With `A_j = lambda f g.j f g` and
`D0 = lambda f x.(f pi pi) box(x)`, the structural induction on `code(v)`
gives

```
tr(code(v)) box(A_j) box(D0)  ->*  G_j(v)
```

using only two-binder operands:

- at an application constructor, the two translated children are already
  boxed, and `A_j` leaves them boxed;
- at a binder constructor, `D0` removes the application box supplied by the
  translation and installs `box(x)` for the new bound variable;
- at a variable, the two `pi` projections remove the box.

Correction after checking `FrontierResearch.Meter28.Deliver.brUse`: my first
audit incorrectly treated the `D0` argument as a bare one-binder abstraction.
In `tr(Q(lambda x.M))`, the constructor application itself supplies the
outer `box(tr(lambda x.Q(M)))`; that is the operand of the `D0` redex and it
already starts with two lambdas. `brUse` proves the complete binder step,
including substitution under the recovered abstraction, at zero mixed cost.
Therefore the actual compiler needs no extra `wrap` shell; the unmodified
code and `D0` above are the sharper construction.

The induction is under binders, so it handles arbitrary closed syntax,
including nested binders and divergent payloads. For the closed handler

```
E = lambda f g.(f pi pi) (g pi pi),
```

`G_E(v)` reaches the *literal* `v`: recurse through the syntax tree,
contract the two box projections at every application, and stop before
contracting the restored application itself. Thus the delivery endpoint is
not just an arbitrary reduct of `v`.

## 3. The actual C025 index sequence

Use the C025 fields directly, with no extra projection shell. Let `pi` be
the untranslated zero, and define the translated successor and its double by

```
t_0 = tr(pi)
d = lambda u. lambda e c. c pi pi box(u)
s = lambda u. d (d u)
```

For every translated Scott numeral `n`, the following paths are free:

```
d (tr(n)) ->* tr(succ n)
s (tr(n)) ->* tr(succ (succ n)).
```

The first root contraction has operand `tr(n)`, which starts with two
binders; after substitution the body is already the translated successor.
For `s (tr(n)) = d (d tr(n))`, reduce the inner `d tr(n)` first. It becomes a
two-binder translated numeral, so the outer `d` contraction is free as well.
Thus the C025 `index` with `t=t_0` and these `s,d` has free paths

```
index(k) ->* tr(2*k),       d(index(k)) ->* tr(2*k+1).
```

All these terms are normal after the displayed free delivery path, and
`tr` is structurally injective on the normal Scott numerals. Hence the even
and odd addresses are pairwise distinct; there is no accidental
double/successor collision. This is the actual `Stages.index` sequence,
not an auxiliary wrapper sequence.

The deliberate `I` supplies in the separate C025 delayed witness are not
covered by this argument. They have one leading binder, so the existing
`Directed.Delay.spent` theorem correctly charges all `h` of them.

## 4. Raw delivery at C025 addresses

For a syntax program `C` whose table at index `i` returns the literal
`code(v)`, use the C025 `e` field itself as

```
R = lambda f g.(f pi pi) (g pi pi)
e = lambda t. tr(C) box(t) box(A_R) box(D0).
```

After `index(i) ->* t=tr(2*i)`, the root of `e t` is free because the operand is a
two-binder translated numeral. The translated computation `tr(C)` then
simulates `C` on that numeral with only boxed operands. If the program
returns `code(v)`, the body reaches `tr(code(v)) box(A_R) box(D0)`, hence
reaches `G_R(v)` and then the literal `v` by §2. At the other address, first
take the free path `d(index(i)) ->* tr(2*i+1)` and use the same argument.
No `G` shell or `t pi`/`t sigma` projections are needed. Arbitrarily long
computation by `C` does not change the mixed cost.

For the two C025 raw address families, the actual terms are therefore

```
entry_i = e (index(i)),
twice_i = e (d (index(i))).
```

The same delivery proof applies to both print routes. The syntax table can
quote the intended literal endpoint directly; no decoder is asked to decide
whether the raw `d(index(i))` spelling is beta-equal to another index.

## 5. Collision boundary (must not be overstated)

The sequence `index(i)` is injective, and the only equality between a
successor spelling and an index is the intended `s(index(i)) =beta index(i+1)`.
No general injectivity of `e(index(i))` versus `e(d(index(j)))` follows for
arbitrary closed C025 parameters `e,d`; `d` or `e` may erase or duplicate
their inputs. This
does not invalidate the pointwise delivery lemma: C025 only needs one
literal answer for each actual closed address, and a syntax dispatch can
choose a deterministic representative when the same literal input is
listed twice.

If an installation requires *different* answers for two beta-equal address
occurrences, it is inconsistent and this delivery lemma cannot repair it.
That stronger noncollision claim would require an extra side tag (for
example, dispatch on `(entry,i)` versus `(twice,i)`) before applying `E`.
The present result deliberately claims only literal delivery for each
selected address, not global address injectivity.

## 6. Formal check and status

`delay_cost.lean` compiles from `formal/` with:

```
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 \
  delay_cost.lean
```

It instantiates the actual `FrontierResearch.Directed.Delay.spent` theorem,
showing that the C025-style `I` delay remains charged in the ordinary
parallel-round premise. The boxed translation and literal-code delivery
are recorded here as ordinary structural lemmas; the mixed projection itself appears in Moving. `simple_sequence.py` independently checks the
actual direct C025 stream through seven even/odd levels and records three
PASS lines in `simple_sequence.log`. The earlier apparent one-binder `D0`
issue is closed by `Deliver.brUse`; no wrapper repair is part of the final
construction.
