# Independent review of `notes/codes28/wait.md`

28 December 2026. Ordinary, read-only audit of the proposed all-input
installation. No experiment or repository edit was used.

## Verdict

The coverage half is plausible conditional on a fully instantiated A019 wait
compiler, but the construction does not yet prove two distinct fixed codes (or
even that `C A !=beta C B`). It therefore does not give a finite fixed-point
count. The gap is exactly the recursive separation problem acknowledged in
§§4--5 of the note, not a cosmetic missing case.

## What survives

If the C021 list really emits the three displayed families as literal closed
rows, its kernel theorem applies to the tagged inputs: the Church-pair tags
reflect equality and the `a`/`b` tags are disjoint. The rows then give

    H (C x) =beta C (T x),
    H z       =beta C (W_z).

The second equation is enough to conclude that every `H`-fixed closed term is
in the `C` image: `H z =beta z` implies `z =beta C(W_z)`. This does not require
separation or a selector from the image.

The self-reference is also the right kind of mechanism in principle: the C021
enumerator can compile the literal `W_z` texts from a proposed machine index,
and the recursion theorem can fix that index. But the A019 guard must be
instantiated for this exact predicate and for a certificate-dependent return
of the syntax `T x`; citing a generic totalizer is not by itself the proof that
the wait is zero on every non-code and returns on every code (with multiple
witnesses and beta-equivalent input texts).

## Separation failure

The displayed kernel formula

    K = EqClosure((D x D) union U union {(T x,T y) | x K y})

is a closure condition, not a well-founded definition: `K` occurs on its own
right-hand side. It may be a necessary description of the actual C021 kernel,
but it does not exclude the coinductive solution containing `A K B`. A finite
C021 path can use a `T`-lift whose witness `x K y` is a different (possibly
longer) path; no descent or cancellation measure is supplied to show that a
path from `a(A)` to `a(B)` would produce a shorter one. The depth saturation in
§4 only shows that fixed code representatives have arbitrarily deep `T`
preimages; it does not separate the two resulting complete orbits.

The `U` edges do not repair this: they connect zero waits for off-image input
classes, while the possible `A`/`B` collapse can keep using the recursive
`(T x,T y)` clause. Indeed the note explicitly says that both `C A =beta C B`
and its negation are consistent with the displayed equation. A finite-path
exclusion (or a proved eventual-preimage/separation lemma for `C A`) is still
needed before claiming two code classes. Until then additional collapsed
orbits may also yield further fixed codes, so “all fixed terms are codes” is
not “exactly two fixed classes.”

The safe result is therefore: conditional image coverage for `H`, with the
fixed-code census and the required distinction `C A !=beta C B` open.
