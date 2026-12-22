# Do the two uses of a numeral constrain a residual pulse?

22 December 2026, #150, base 6058642. Test the literal machine in
[checked index](checked-index.md) using the numeral inspected by D and
the copy retained as a complete operand. The earlier test there looked
at the head trace of an open subprogram. Here allow a finite intersection
with a different reduction, including a cut in a different place at
each pulse.

For a contraction e of (λd.A) Z write C(e) for all integers i≥0 for
which one simultaneous substitution for outside free names can make
the operator beta equal to λd.d d (s ī) W d, with W independent of d.
No condition on Z. A residual can only lose indices. In the actual
machine the pulse at block i has exactly index i.

First question. In a rectangle out of X, with a : X →* M(0,w) and
q : X →* Y, can q/a pay a pulse of positive index while its source
step on q has more than one possible index? Check a single contraction
a first. The target has a Scott numeral it must inspect in full, and
a second copy which it retains. Simple sensitivity to free variables
would not suffice, since one can hide the final argument of a pulse
under an unperformed substitution.

The global use would require control of the same indices through a
sequence of comparisons with different origins, and a way to include
all other fixed solutions. The earlier guard argument shows why a rule
merely forbidding open redexes on the supplied path would be inadequate.
Stop if neither index nor the fact of having inspected the same numeral
is carried over the changes of input.

## A single parallel development

**Positive** for rigidity when a is any one parallel development. This
includes nested redexes. Whenever the projected path traverses a whole
block up to and including its pulse, the actual source contraction for
the pulse has just the one index. It suffices that the block starts at
M(i,w) at some point in the projection. Earlier and later blocks may be
unbounded in number, and the argument allows the source step to be
under binders. Here is an ordinary proof.

### Keeping the same root application

Write selected redexes as let x = u in v. Their erasure [ ] is complete
development, defined by [v][x:=[u]] at a let, homomorphically elsewhere.
The other applications are ordinary nodes, even when redexes. This
notation also allows steps in the body and operand of a selected redex.
A step in the unmarked calculus is still available. It either discharges
a let, leaving the erasure unchanged, or projects to the development of
its copies in the erasure, as follows directly by substitution. A copy
under a discarded operand contributes nothing. Erasure commutes with
simultaneous substitution, using fresh binders.

For a marked t with [t] an application, form a set U(t) of terms by
the following rules. They expose the root application while optionally
leaving some pending arguments as free names. All these terms have
[t] as a simultaneous instance.

* At an ordinary application take just [t].
* At a let x = u in v with [v] = x take U(u).
* At a let with [v] an application take U(v) and its instances obtained
  by supplying [u] for x. Use distinct fresh names at different cuts.
  These alternatives exhaust the cases.

If t contracts to t' and the projection does not contract the root
application of [t], then

    every W' in U(t') is a reduct of some W in U(t).                    (1)

Here and below identify terms up to renaming fresh cut parameters. To
check the step discharging a let, use the following substitution facts.
When [v] is an application, U(v[x:=u]) is U(v) with [u] supplied for
x. When [v]=x the result is U(u) if [u] is an application. Induct on
v simultaneously. The ordinary application case is erasure substitution.
At a nested let y = r in s, [s]=y recurses on r. If [s]=x and y differs
from x, recurse on s. After substitution the optional y supply has
no effect on the resulting alternatives from u, by freshness. If [s]
is an application, the optional y supply commutes with substitution
by the ordinary substitution formula. The variable case is immediate.

A step below an ordinary application projects inside it. At a let with
[v]=x a body step still gives that variable on erasure, and an operand
step uses induction. At a let with [v] an application, an operand step
may be made in all the supplied copies, or omitted at a free cut.
A body step cannot have contracted the root of [v] on erasure, since
that contraction would persist at the outer root after substitution for
x. Thus induction and substitution give (1).

In particular, at a step whose projection *does* contract the root,
the source redex e occurs at the end of the above descent through lets.
Indeed at [v]=x the step must come from u, at an application [v] from
v, and at an ordinary root it has to be that very redex. The internally
developed redex [e], still open in **all** enclosing names, belongs
to U(t), choosing every optional cut free. At a jump to u the discarded
let binder is not in its scope. The operator of [e] is a reduct of the
actual operator of e, with no outside substitution made.

### Reading a pulse with holes

From the start of block i to its pulse, the root application is the
same node. Since the erased clock admits just the displayed sequence
of head steps outside its payload, a projected parallel step can take
only one of these, allowing snapshots at the block boundaries. Use
(1) until just before the pulse. There is a generalization Z of
M(i,w) reducing to [e] with its own outside names free. Here
generalization means literally that some simultaneous substitution
gives M(i,w). This is much stronger than having such an instance up to
beta. The term Z has an application at the root.

The only way its operator can reach a binder is by the same head
calculation as at the actual block. A free name standing in place of
any head inspected in this calculation stops it. To see the precise
consequence for the retained numeral, note the following.

1. The leftmost D is used on its dummy argument, then on the numeral.
   Both binders, the bound head n and the four applications of
   n B S L n must be present. None of those bound uses can be filled
   by a substitution of outside names. In particular it uses the
   *same* numeral twice.
2. The first use consumes every successive Scott constructor through
   the final zero. A generalization of such a numeral which permits
   this has the entire numeral. At a successor the only possible
   proper remaining hole is the predecessor, and that is tested next.
   In particular the uninspected copy is exactly ī.
3. At each positive check the two binders and body of S, then L, are
   forced up to the two program arguments of L. The latter must again
   pass the needed checks. At the final zero the selected B must supply
   its first three binders and then expose the fourth. In the body of
   B the head d, applications to d, s n and the last d, and both
   binders and the application in s n use these bound variables. A
   substitution of outside names cannot supply any of them. The third
   operand N(w) is independent of d and may contain holes.

Thus at the first exposed operator binder the body is
d d (s ī) W d with W independent of d, openly. This statement remains
true of reducts, and by confluence the operator of [e] has that beta
class, allowing further reductions in W. Since the operator of e reduces
to this class openly, all its instances which can give a pulse have
index i. Distinct normal Scott numerals cannot join in that operand
under the rigid d. The projection itself witnesses i.

Consequently, if a single development makes an initial clock out of
X, the distinct pulses covered by q/a require at least that many
different singleton-index contractions on q, even if their operators
were all open. The argument does not say that the same property is
preserved on going further back through another development.

## Two rounds can already change a reading

Write D_p = λd n.n B S L (p n) and take a fresh p. Use

    X = (λp.D D 0̄ w D_p) I.

Supply I, then reduce I n under the two binders of D_I. These are
two steps a reaching M(0,w). They cannot be one parallel step since
the second redex does not yet exist at p. As the other path q, with
p still free, first execute block zero and the pulse, reaching

    D_p D_p 1̄ N(w) D_p.

The second copy in D_p of the input 1̄ is sent through p. It is the
first copy which is inspected, so there is no obstruction to going
all the way to

    (λd.d d (s (p 1̄)) (N(N(w))) d) D_p

under that waiting binder. Contract this redex too. Its source operator
allows **every** index, by giving p the constant function returning
that numeral. In projection over the supply of I the three D_p's
become D_I and p 1̄ becomes I 1̄. Over the internal normalization of
D_I the extra I applications disappear, including the one with argument
1̄. The other steps at both blocks are untouched. Thus the redex in
question pays the pulse at index 1. One cannot iterate the one-round
conclusion as if the intermediate arm had the same literal clock.

Lean 4.33.1 on stdin in formal/ at 6058642, external Loose.lean,
SHA-256 937e70278fd9f8093ed1aa113ae6bdfeef486d17aabe4489ceda91f0dd0c4d82.
Pulses.inst checks the two parallel steps. Pulses.first and
Pulses.second give the reduction through the first pulse and thirteen
head steps to the second for arbitrary p and w. Pulses.other checks
the index after choosing any constant p. All four report propext and
Quot.sound. The projection square and the one-round result above
are ordinary arguments. No general separation follows.

This example stops at the next inspection if p is kept free. The next
question is whether there can be ambiguous payments arbitrarily far
along the same projected root computation, including when a still
earlier comparison is responsible for a step.

## Limit of the inference

One must distinguish the left end of the clock from the left end of
the copy of a path paying for it. In a long iteration of a proof with
right restriction b one has a concatenation of projections of b. A
bound excluding ambiguity only after two or more completed blocks
on one and the same projected copy of b would not suffice. The gap
between pulses eventually exceeds the entire parallel length of b.
Moreover a and the steps over which subsequent copies are projected
can use multiple rounds. The intersection with a single parallel
development was essential in (1). When two serial steps are marked
one must allow new redexes created by supplying a free argument. A
let erasure of the simple form used here does not express such a
choice. In the example the first exposed form with the cut free retains
p n where the target has n under its binder. This is not a literal
generalization of D. Stop extrapolating (1) to an iteration. A new
route would need an invariant across *different* pieces of a block.
