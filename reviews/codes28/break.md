> Preliminary agent report preserved for review. **Section 5 does not establish that C varies. The last proposed lemma fails in general.** See the [corrections](README.md) before using this report.

# E28 blind break: syntax-independent tests for an encoder/action

28 December 2026. This is a read-only, ordinary-`lambda beta` attack on the
following proposed interface. Let

    T u = lambda f. f (u (lambda v. f v)).

Assume closed `A` (Curry) and closed `B` are distinct `T`-fixed classes. Let
`D` be all `T`-fixed classes except `A`, and let a closed encoder `C` satisfy

    C x =beta C y  iff  x =beta y or (x in D and y in D).

Finally assume a closed `H` satisfies `H (C x) =beta C (T x)` for every closed
`x`. This is the abstract part of the E28 proposal; no packed-list shape is
used below. The intended two code fixed points are

    qA = C A,       qD = C B.

They are distinct by the kernel assumption and are `H`-fixed by the two
fixed-point equations. (If Curry is not `T`-fixed, then `qA` is not an
intended fixed code and the two-target premise already fails.)

## Verdict

I did not find a syntax-independent proof that every such `C,H` has an
off-image fixed point, let alone infinitely many. Five attacks below either
give a reusable obstruction or expose the exact missing implication. The
strongest generic result is that every finite candidate must hide the two
target classes from **all finite observations**, and must collapse the whole
family of reader-generated fixed points described in §2 to its finite target
set. These conclusions are independent of the C021 packed-list syntax.

## 1. Finite-observation break (decisive under a weak extra premise)

Use the established finite-view theorem [C004](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/main/research/claims/C004.md): two inequivalent closed fixed points that differ on one finite lambda-tree view force countably infinitely many closed fixed classes.

Therefore, if `qA` and `qD` have even one finite-view difference, `H` already
has infinitely many fixed classes. This catches any encoder that exposes a
finite head, visible binder, or finite application distinction between the
two target outputs. It does not inspect how `C` stores a value or how `H`
dispatches it.

Consequently a putative finite example must satisfy

    qA and qD have exactly the same finite views.

It also cannot have either target in beta-normal form: the normal-point
corollary of C004 gives infinitude as soon as an inequivalent second fixed
point exists. This is a substantial restriction, but it deliberately does
not identify beta-equivalence; beta-inequivalent terms can agree on all
finite views.

## 2. A generic family from every `T`-fixed reader

For any closed `T`-fixed `d`, set

    etaH = lambda v. H v,
    p_d  = d etaH.

Then `p_d` is a closed `H`-fixed point, with no eta rule being assumed. The
calculation is finite beta-conversion:

    d etaH
      =beta etaH (d (lambda v. etaH v))       (because T d =beta d)
      =beta etaH (d etaH)                      (reduce under lambda)
      =beta H (d etaH).

Thus the map

    d  |->  d (lambda v. H v)

from all `T`-fixed readers into `Fix(H)` is an encoder-independent test. In
the exact two-class case, finiteness would force

    p_d =beta qA or p_d =beta qD

for every `T`-fixed `d`. If one `p_d` is beta-inequivalent to both targets,
it is automatically an extra fixed point. If infinitely many `p_d` classes
are distinct, they give the required infinite family. If two `p_d` classes
differ on a finite view, §1 upgrades that pair to infinitude.

The remaining gap is precise: a special `H` might make all these reader
applications collapse to one or two beta classes, even while the target
classes themselves are beta-inequivalent. Existing canonical examples show
that fixed-point-combinator choices can collapse for a specially engineered
operator, so no cancellation of `d etaH` is valid without a new lemma.

## 3. Any other fixed point in the code image is impossible

There is a useful exact image test. If a closed `r` is in the image of `C`,
say `r =beta C x`, and is `H`-fixed, then

    C (T x) =beta H (C x) =beta H r =beta r =beta C x.

Kernel reflection gives either `T x =beta x`, or both `x` and `T x` lie in
`D`. In the first case `C x` is `qA` when `x` is Curry and `qD` otherwise;
in the second case it is `qD`. Hence

    r in image(C) and H r =beta r  ==>  r =beta qA or r =beta qD.

This makes §2 genuinely adversarial: every `p_d` outside the two targets is
not merely a third fixed class, but a fixed class **outside the entire code
image**. It also shows why the old “two fixed codes only” count says nothing
about arbitrary closed inputs.

## 4. Factorization, retractions, and precomplete sets do not close the gap

The range of `C` is `H`-invariant by the action equation. The kernel relation
is c.e. if the proposed `D` is enumerated by finite beta certificates, and
the usual beta numbering is precomplete. Neither fact forces an `H`-fixed
class outside the range: precompleteness supplies totalizers and fixed
points **in a represented range**, not a fixed point in its complement.

The purely set-theoretic obstruction is explicit. Take classes

    {a,b} union {d_i : i >= 0} union {o_i : i >= 0},

put `D = {b,d_i}`, define `T a=a`, `T b=b`, `T d_i=d_i`, `T o_i=a`, and

    C a=a,       C b=b,       C d_i=b,       C o_i=o_i,
    H a=a,       H b=b,       H d_i=a,       H o_i=a.

Then `C x=C y` exactly when `x=y` or both are in `D`, and
`H(C x)=C(T x)` everywhere, but `H` has exactly the two fixed classes `a,b`.
This is not a lambda-term counterexample; it proves only that kernel,
factorization, and range invariance alone cannot force an off-image fixed
point. A missing lambda-specific hypothesis is essential.

## 5. Finiteness plus a universal-generator consequence

There is one further syntax-independent necessary condition. If `H` had a
finite fixed set with more than one class, the established finite-iterate
result [C014](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/main/research/claims/C014.md) applies with the observation `C`: it varies at every iterate because `qA` and `qD` are distinct and fixed by `H`. Hence for all sufficiently large `n`, every term

    C (H^n Omega)

would generate every closed term as a literal subtree in some reduct.

This is a strong stress test for a proposed finite encoder, but it is not a
contradiction. The generated term need not be `H`-fixed, and no given
factorization relates that universal generator back to an off-image fixed
point. Treating generation as a retraction would silently add an invalid
extensional or choice principle.

## Result, limits, and next decisive test

Result: the two target equations and the exact exceptional-fiber kernel do
not by themselves yield a general off-image construction. The robust
generic break is the finite-view dichotomy plus the reader family `p_d` and
the image lemma above. A finite two-class candidate must therefore satisfy
all of the following:

1. `C A` and `C B` are beta-inequivalent but have identical finite views;
2. neither target has a beta-normal form;
3. every `d` with `T d =beta d` gives `d (lambda v.H v)` equal to one of the
   two targets; and
4. no additional fixed point of `H` occurs in the image of `C`.

The first decisive next test is the missing ordinary lemma: either prove
that `d |-> d (lambda v.H v)` has infinitely many beta classes whenever
`H` has two fixed classes, or construct an `H` for which it has only the
target classes. The latter would expose exactly why a syntax-independent
attack cannot finish. If the lemma is proved, §3 immediately converts it
into off-image fixed points for every exact encoder, without any packed-list
assumption.

No Lean experiment was run: all claims above are ordinary beta calculations
or applications of the established C004/C014 results. No repository files,
branches, issues, or publication artifacts were changed.
