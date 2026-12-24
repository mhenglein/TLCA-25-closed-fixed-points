# How many redexes have to wait?

24 December 2026, [issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8028112436),
base 5cc9dc8. In [Short joins](late-reductions.md) replacing a
partial development by a full development may lose the exact
endpoint. Here is what can be done **keeping** that endpoint.
The issue for a repeated comparison is how many sites one can
afford to leave untreated. Check copies of one redex with
different futures.

If M ⇒ʳ Z in ordinary parallel beta, there is such a path on
which **each round contracts every redex present at its start
except at most the number of redex occurrences in Z**. A round
develops its chosen set inside first. Moreover each exception
has at least one residual in Z on the new path.

### Proof

Decorate a redex by marking its application node. A decoration
can bear a number. Ordinary parallel reduction on a decorated term
keeps the numbers on applications that stay, copies and erases
them with the syntax, and loses the number at a contracted root.
A marked node still present is a redex, since its operator was
already a binder. Do not mark any new redexes.

For a set C of numbers let D_C develop exactly the decorated
redexes with numbers in C. For every decorated step X ⇒ Y,

    D_C(X) ⇒ D_C(Y).                                                   (1)

Here both outputs are plain terms. This holds for **all** C with
one and the same decoration of Y. Reduction of a bare term lifts
to a decorated step by using the indicated positions. To see (1),
D_C commutes with substitution, by induction using renaming under
binders and the substitution law at a marked redex. At an
unselected application use the parallel application or contraction
rule according to the given step. At a selected redex use parallel
substitution of the two inductive steps for body and operand,
whether the given step leaves this redex or contracts it. The
variable and binder cases are immediate.

Take the first step M ⇒ N of the given path. Give each **skipped**
redex of M its own number. Carry these marks along the entire
path. At most k different numbers survive if Z has k redexes,
even when some of the numbers occur repeatedly. Choose C to be
the numbers not surviving. In the first step contract the old
chosen redexes and also the redexes in C. This gives exactly
D_C(N), by induction on the original first step, again using
commutation with substitution when it contracts a root.
By (1) the remaining r−1 steps now go from D_C(N) to the same
Z. Thus the first step can leave at most k redexes. Repeat on
the suffix. This also covers zero rounds.

For the additional residual assertion carry along all earlier
surviving marks during the argument. Each such mark has a
chosen surviving copy, so the first-step redex at that copy's
ancestor is never among the extra sites contracted. In (1)
retain those other decorations through D_C as well. This works
by the same induction, developing only marks from C. At the end
the decorated target is unchanged. Induction therefore preserves
a surviving copy of each earlier exception.

For example with I = λx.x consider (λx.x x)(I I) and the literal
two-round target (I I) I. The first round must leave the argument
redex alone if it contracts the outside application. In the second
round leave the left copy and contract the right
copy. The target (I I) I has **one** redex, since its operator is
an application. There are exactly two redexes at the start of
round two, in the two copies. This illustrates both the need to
leave a site and the danger of requiring all copies to behave
alike.

### What follows and what does not

For a fixed Z, parallel reachability in r rounds can be searched
by listing all subsets of at most k exceptions at each stage.
The local branching is polynomial in the current size for fixed
k. The sizes of successive terms need not be polynomial in the
initial size. A bound on the number of choices does not give a
finite automaton on arbitrary repeated inputs. Different copies
of a single source position may need different treatment. In
particular this is not an exact first-hit result for arbitrary
Z in [Short joins](late-reductions.md). The accompanying
[return argument](return-readers.md) uses the cheaper common
reduct test instead.

Lean 4.33.1 from formal/ on external SkipSites.lean at 5cc9dc8,
`lake env lean --stdin`, SHA-256
`f94df6dcb92487649fabe275ff8ccff0c755c2f43cbf8d283ac97b7889f07853`.
PASS. SkipSites.transport checks the lift and (1) simultaneously
for all number selections, including substitution with duplication
and erasure. It reports propext and Quot.sound. Counting, iteration
and the version retaining extra marks are ordinary arguments only.
