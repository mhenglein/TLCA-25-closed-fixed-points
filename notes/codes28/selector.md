> Archived first attempt. The letters T and F here denote Boolean selectors. See [the review](../../reviews/codes28/README.md) for the limits of this control.

# E28 make — a no-pack root chooser still has infinitely many fixed points

28 December 2026 · Q001 / C021 · exploratory handoff

## Question and scope

Can an encoder avoid the packed-list barrier by making the operation choose
one of two outputs directly from the root behavior of its argument?  The
closest current result is the C021 list action from [#150 comment
8142400688](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8142400688): it realizes the desired two-class action on a code image, but an implementation has infinitely many fixed classes outside that image.  E28 asks for a different encoder or a direct obstruction to those extra classes.

This note tests the simplest genuinely different route: no pack, no literal
list, and no decoder.  The input is used as a two-way root selector.  The
result is a decisive obstruction for this route, not a result about all
closed combinators and not a solution of Q001.

All terms below are finite closed pure lambda terms.  Every equality is
ordinary beta-conversion; no eta, extensional equality, quotation, or
observational quotient is used.

## Candidate: direct Boolean selection

Let

```
T = λa b. a
F = λa b. b
G = λx. x T F.
```

The intended two answers really are fixed:

```
G T →β T T F →β T,
G F →β F T F →β F.
```

The apparent advantage over a packed classifier is that `G` has no
intermediate code or output list: the supplied term is immediately asked to
choose `T` or `F`.

## A closed infinite family missed by the chooser

For a term `z` define the finite terms `qₙ(a,b,z)` by

```
q₀(a,b,z)     = z
qₙ₊₁(a,b,z)   = a (qₙ(a,b,z)) b.
```

Thus each layer is a complete Boolean call, not a left-associated chain.
For every `n ≥ 1`, put

```
Hₙ = λz a b. qₙ(a,b,z),
Xₙ = Y Hₙ,
```

where `Y = λh.(λu.h (u u))(λu.h (u u))` is Curry's closed fixed-point
combinator.  Each `Xₙ` is closed.  The defining reduction is

```
Xₙ =β Hₙ Xₙ =β λa b. qₙ(a,b,Xₙ).
```

Since `T q F →β q`, induction on `n` gives

```
qₙ(T,F,Xₙ) →*β Xₙ,
```

and therefore

```
G Xₙ =β Xₙ T F =β qₙ(T,F,Xₙ) =β Xₙ.
```

So `G` has at least the two intended classes and the entire family
`[X₁],[X₂],…`.  This is a coverage failure for the candidate, not merely a
failure to find a third small term.

## Separation of the family

The family is pairwise beta-inequivalent.  An ordinary head-normal-form
argument is enough.  From the defining equation, the head normal form of
`Xₙ` is

```
λa b. qₙ(a,b,Xₙ).
```

Inside its body, follow the first argument of the displayed head variable
`a`.  For `Xₙ` this path encounters

```
qₙ, qₙ₋₁, ..., q₁, Xₙ
```

and hence reaches a lambda abstraction after exactly `n` first-argument
descent steps.  If `m > n`, the corresponding path in `Xₘ` is still at
`qₘ₋ₙ`, whose head is the free variable `a`, not a lambda.  Thus the finite
Boehm-tree prefixes of `Xₙ` and `Xₘ` differ.  Beta-convertible terms with
head normal forms have the same finite Böhm-tree prefixes, so
`Xₙ ≠β Xₘ` whenever `n ≠ m`.

The same observation also separates every `Xₙ` from `T` and `F`: `T` and
`F` have finite normal forms, while `Xₙ` unfolds to the displayed recursive
head normal form and is not beta-normalizable.

This proves directly, without any classifier or list assumption, that the
no-pack candidate `G` has infinitely many closed fixed classes.

## Attempted repair: delayed or repeated root probes

A natural repair is to make the machine inspect the chosen output again,
for example

```
G₂ = λx. (x T F) T F,
```

or, more generally, to append any finite number of repeated `T,F` probes.
This does not remove the family.  The already proved equation
`Xₙ T F =β Xₙ` can be used after every repeated pair, so for every `r ≥ 1`

```
Gᵣ = λx. x T F T F ... T F       (r pairs)
Gᵣ Xₙ =β Xₙ.
```

The obstruction is therefore not caused by stopping after the first probe;
it is caused by the ability of a closed input to contain an arbitrary finite
number of self-referential Boolean calls while returning itself on the
tested pair.

This also gives a targeted falsifier for a proposed postprocessor: if the
postprocessor leaves the equation `z T F =β z` invariant, the same `Xₙ`
family survives unchanged.  A postprocessor that does not leave it
invariant needs a new proof that it maps *every* possible fixed input to one
of the two intended output classes; checking only the displayed reader
family is insufficient.

## Why this differs from the packed-list result

The prior C021 construction stores links in a literal list and proves a
kernel on packed inputs.  The present test removes that entire mechanism:
there is no code wrapper, no list equality, no decoder, and no off-image
argument.  The extra solutions arise before any representation issue: they
are direct closed fixed points of the root selector itself.

The result changes the next test.  A successful no-pack encoder cannot merely
probe one or finitely many fixed Boolean arguments and return the probed
term.  It must either (i) force a canonical finite output after the probe,
with a proof covering arbitrary terminating and nonterminating inputs, or
(ii) use a root behavior for which the self-referential `qₙ` construction is
not preserved.  A changing machine or larger equivalence must be checked
against this family at its first root transition.

## Assumptions, review limits, and status

* The proof uses only the displayed beta reductions and the standard
  invariance of finite Böhm-tree prefixes under beta-conversion.
* A bounded structural sanity check of the only repeated reduction was run
  with Python 3 (the input and complete output are retained below).  It is
  not a proof of beta-convertibility or separation.
* No Lean replay was run in this private investigation; the coordinator can
  formalize the finite reductions and the head-separation lemma in the
  existing formal tree.
* The candidate is refuted as a finite-two construction: `G` has countably
  many separated closed fixed classes.  The repeated-probe family has the
  same status.
* This is not a universal obstruction to every possible encoder and does not
  classify the finite spectrum.  In particular, it does not discharge Q001.

**Next question.** Can a root-changing machine apply a genuinely finite
postprocessor to the probe while excluding all terms satisfying
`z T F =β z`, without introducing a packed image whose complement again
contains fixed classes?  The first check should be the `Xₙ` family above,
then the same construction with the machine's actual selector arguments.

## Retained bounded sanity check

Input (Python 3; only the root redex `(T u) F → u` is represented):

```python
T = ('lam','a',('lam','b',('var','a')))
F = ('lam','a',('lam','b',('var','b')))
def q(n,a,b,z):
    if n == 0:
        return z
    return ('app', ('app', a, q(n-1,a,b,z)), b)
def beta_once(t):
    if t[0] == 'app' and t[1][0] == 'app' and t[1][1] == T and t[2] == F:
        return t[1][2], True
    return t, False
for n in range(1,6):
    t = q(n,T,F,('z',))
    steps = 0
    while True:
        t2, changed = beta_once(t)
        if not changed: break
        t, steps = t2, steps + 1
    print(n, 'steps=', steps, 'result=', t)
```

Complete output:

```text
1 steps= 1 result= ('z',)
2 steps= 2 result= ('z',)
3 steps= 3 result= ('z',)
4 steps= 4 result= ('z',)
5 steps= 5 result= ('z',)
```
