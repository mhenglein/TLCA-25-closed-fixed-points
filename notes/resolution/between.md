# Which input was used between two calls?

25 December 2026. Finite control and ordinary lemma on
[#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8064256429),
using a construction from the parallel study of walk geometry.
The [earliest use](earliest-call.md) and the [first different label](first-choice.md)
need not give the same witness. This distinction matters even
for two **stops** preserved on both reductions.

## 1. Two actual calls to the copying redex

In the following untyped terms let a = B in T abbreviate
(λa.T) B. Use fresh binders and free names f,r. Write

    F      = λk.f k
    E(v)   = λz.v z
    S₀(t)  = λa b.a t
    S₁(t)  = λa b.b t
    L(s,w) = s (λz.w z) (λz.w z)
    D(s,q) = let e = q in s (λz.e (S₀(z))) (λz.e (S₁(z)))
    N(q)   = λs.D(s,q)
    A(v)   = λs.let w = E(v) in L(s,w)
    A₀     = λs.let w = F in L(s,w)
    M      = λs.let v = F in D(s,A(v))
    C(q)   = q (S₀(q (S₁(r))))
    X      = let m = M in let n = N(m) in C(n)
    Y      = let m = N(A₀) in C(m).

Reduce X to Y in two ways.

* In N(m) contract the e redex. Eliminate n. In each call
  on Sᵢ(t), reduce the abstraction, the two selector binders
  and the selected arm to get m (Sᵢ(t)). Do the outer call
  first. In M eliminate v and contract F z inside E(F).
  This is twelve steps.
* Eliminate m instead. In the copy of M in N(M) keep v and
  eliminate the inner e in D(s,A(v)). In each arm reduce
  A(v) (Sᵢ(z)) to v z. These are six steps per arm from s, w,
  the two selector binders, the selected abstraction and E(v).
  The result of reducing M there is A₀ up to renaming. This
  is fourteen steps.

At the first f application take its operand, then stop at
the next f application. The two f applications have one raw
address in X and one in Y. Here are the first differing histories,
with times from zero.

| Binding | Push | First selected use | Second selected use |
| --- | ---: | ---: | ---: |
| m in X | 0 | 19 | 73 |
| n in X | 2 | 5 | 59 |
| Remaining binding in Y | 0 | 3 | 36 |

In Y the two uses are at different positions. They lift through
the first path to m and through the second to n. In X the m
positions agree and the n positions differ. All four uses have
positive height. At the **first** step of the first path the
m positions separate. The e uses at 18 and 72 take the two
different copies, but the pushes supplying them are **7 and 61**.
They are executions of the same piece of code.

The [script](../../experiments/resolution/between.py) checks both
paths on syntax trees with de Bruijn indices. It lifts the walk
backwards one contraction at a time, checking all 107 source
visits against the two readings of the 65 target visits. Only
the two stops have identical lifts. They move from times 52
and 106 to 31 and 64. The witness comes from the actual first
difference of the marked histories in Y. No claim is made that
a fixed finite term has an entire infinite comparison with
these properties.

The minimum in [the other argument](earliest-call.md#2-a-finite-comparison-at-two-cuts)
starts instead at n. The step removing n has two different uses
of a **single** allocation. One can have both phenomena in one
example.

## 2. A test using one saved argument

Consider any ordinary walk with the same machine conventions,
even without a matching. Fix bindings b and a with b popped
before the push of a. Number their lookups **separately in
each segment**. Take pairs x,y consisting of a use of a and
a use of b at the same ordinal in that segment, with x before y.
Call a lookup of any frame pending at x a demand on the input
of x. The following alternative holds simultaneously for
all these pairs, even in different segments.

1. Every pair makes such a demand strictly between x and y.
2. None does. Every interval from entry at x up to and including
   y has the same raw actions and addresses, excluding the label
   at x itself. A fixed number of initial arguments are consumed
   and a fixed number of new ones are pending at y.
   In particular the y variables all have the same label.

If there are no pairs, take either assertion vacuously.
For corresponding uses with disjoint stacks and equal height
the second case also fixes the height across **all** such pairs.
No normalization assumption on either saved argument is needed.

**Proof.** Suppose some pair reaches b without asking for an
input. Enter the fixed closure of a. Stop at the first b, treat
each initial stack slot as an opaque name, and allow as many
such slots as needed. This calculation has a fixed finite prefix
up to that first b. It cannot reach a itself. Its saved environment
predates a, local arguments can only inherit it and the opaque
names, and no input has been entered. The same prefix runs
at every call of a until a possible segment end. Running out
of inputs before a required pop ends the segment. An earlier
inspection also ends it. No choice inside the segment can
substitute a different prefix.

Now fix an ordered pair of ordinal j, counting from one.
Each of the j−1 earlier a uses in the segment must reach a b
before the next a. Otherwise it would ask for an input before
the deterministic first b, repeat a without an input or end
the segment. Thus at least j−1 b uses precede x, in disjoint
intervals. There cannot be j since x precedes y. Therefore
the first b after x is precisely y. This proves the alternative.
When the stacks are disjoint the prefix consumes all inputs.
When their heights are also equal that number is the common
height.

**Projection test.** Use a [projection preserving the segment
stops and their child choices](walk-words.md#2-two-comparisons-with-the-same-property).
If the two owners survive, the interval test for a demand is
unchanged. All frames at a retained lookup survive, together
with all their uses.
The two ordinals still correspond and no intervening stop
can be introduced. Thus if two y labels ever differ while
both owners survive, the first case holds already on the source.

The stop condition is essential. Take I = λi.i and

    let b = I in let a = b in b (I (a r)).

Inspect I (a r) at empty stack and choose its operand. The
owner sequence, with the segment boundary indicated, is
b | a b. The last two calls have ordinal one. Contract the
inspected application and run again. Both bindings survive
but the new sequence is b a b in one segment. The last two
ordinals are now one and two. The second execution is not
the required projection. When that same application is
an ordinary push, its removal preserves the segment.

## 3. Returning to the earlier reference

Suppose also that x is selected for the reference at y.
This occurs for the nested pairs of a first-choice chain,
including §1 above. In the first case of §2 take a demand z
before y. Its owner was pending at x, so z cannot be selected
for y. By the [pending equation](binding-choices.md#1-keeping-the-positions-of-variables)
some argument pending at z has a selected lookup w for y.
It was not pending at x, since x is selected for y. It must
have been pushed strictly between x and z. Thus, writing p
for push time and l for pop time of the owner c of w,

    x < p(c) < z < l(c) < w < y.

There is an actual path of two reads from the owner of x
through that of z to c. It persists on any path retaining a.
For the first demand in each reading of §1 the times are

    x      z       p(c)     w      y
    5     11        10     15     19
   59     65        63     69     73

On the first path the m labels separate while n still survives,
so a demand on both readings was necessary. The two visits to
the selected e positions at 18 and 72 are **later** than the
respective w. The argument does not identify the two-read
recipient with the separating redex.

## 4. Independent checks and limit

Run `python3.12 -IB experiments/resolution/between.py` from the
root. With Python 3.12.5 it reconstructs the saved environments
by lexical parents and checks the calculation with opaque inputs
against actual intervening lookups. The script tests every
ordered pair of owners with the specified age relation.

* Across the stages of both paths in §1, counting the two endpoints
  on each path, 576 pairs reached the older binding first and
  78 demanded input first. In 32 of the latter the later reference
  was selected through the earlier use.
* On the sources of twelve [forwarding controls](earliest-call.md#7-controls-and-scope)
  all 1,960 pairs reached the older binding first. In 980 cases
  the two stacks were disjoint and had equal positive height.
* At depth six and seed 251225 the 7,062 completed walks from
  18,000 trials gave 1,543 pairs reaching the older binding first
  and 35 demanding an input first. The other 10,938 trials are
  unknown, including the 400-visit cutoff and unsupported displays.

The [two external inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065156824)
check the ordinal count and both explicit reductions. The
[independent review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065465161)
adds the example of the deleted inspection, checks the
recipient inequalities and repeats the trace with named
substitution. The companion script also checks the inspection
example. The following SHA-256 values identify the inputs.

* Ordinal argument
  `db0552ebb238712a4d8c252fdd5a5fc17b6ac26bfe46ea834015121a3083fb24`
* Explicit reductions
  `7c9f8ca997e3ef6a0dc8f6662cb85f4316ff03e49af2e22511c1d8d080c635db`
* Separate ordinal and recipient checks
  `fdb78584b4a153065fcb4f13ae945147d4df7a7433485d5adccb61b26af47f84`

From `formal/` at b841593 run `lake build FrontierResearch` for
the reduction input, then
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
for each input. A first run of the reduction check lacked the
compiled import. All three pass with it, using at most propext,
Classical.choice and Quot.sound in Lean 4.33.1. The raw visit
calculation is separate from checking the reductions.

The finite example rules out inferring a shared activation
at the first label split even with both marks preserved.
Both kinds of behaviour in §2 occur. The unrestricted cover
question remains open.
