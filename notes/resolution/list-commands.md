# Two list lengths force infinitely many solutions at a waiting input

26 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104046025) · [Review](../../reviews/list-commands.md) · [Finite controls](../../experiments/resolution/list_commands.py).
Use [finite pure terms modulo β](../../research/problem.md). Terms
are closed unless open variables are indicated. An equation is up to
β, with literal syntax specified where needed. A zero is a term
with no abstraction reduct.

## 1. The conclusion

For example, suppose Q fixes two different classes. A closed r takes
a command n and an input x. At one command it supplies a one-item
list, at another a two-item list. The corresponding operators

    G(n) = λx z.Q(z (r n x))

have exactly N(Q) and N(Q)² fixed classes when the lists are those
below. Can every other command give a finite count? **No.** There is
a single closed zero T, chosen before r, such that G(T) has countably
infinitely many fixed classes for every such decoder. This applies
even if Q itself has only finitely many fixed classes. Their possible
total counts in [Q001](../../research/questions/Q001.md) remain open.

Fix any Q. Assume only that for some closed M the map
y ↦ Q(M y) has at least two fixed classes. In particular Q itself
may have two fixed classes, or Q ∘ R may have two periodic classes
for some R (take M = R ∘ (Q ∘ R)^(k−1) for a common period k).
For each i let π_i = λv.v K′ ... K′ K with i copies of K′. Here K,K′
are the first and second choices. Use right-nested Church pairs
ending in I as lists, with [] = I. Write

    P_m(x) = [x π_0, ..., x π_(m−1)].

There is one closed zero T for Q and the witnesses to its hypothesis
such that for **any** r,A,C and m>i≥0 satisfying

    r A x = P_m(x),        r C x = P_i(x),

at x = Ω and x = Ω Ω, G(T) has infinitely many fixed classes.
Here Ω = (λx.x x)(λx.x x). The [list inverse](finite-bounds.md)
gives the exact counts N(Q)^m and N(Q)^i at A,C. We may prescribe
one proper computably enumerable β-saturated set to avoid when
choosing T.

We will see why just two closed tests force the open equations.
The next step turns those equations into a finite computation that
returns to its starting form after consulting the command. Then
we follow one comparison round that computation. The main risks
are work in an argument while a call is waiting and a copy of
a late call occupying the whole earlier term.

## 2. Two tests suffice

For each of the two list commands it suffices to check equality
with its proposed list at x=Ω and x=Ω Ω. These are distinct closed
rigid zeros, meaning all their reducts are literal identities of the
starting terms. Their applications to the fixed normal selectors
are also rigid, as are both filled lists. By confluence the program at
either test reduces to the proposed literal list. Lift the reduction
at the original argument to a free variable x, skipping steps inside
its descendants. Each final marked copy is identical to the test.
Hence the resulting open term, refilled by that test, gives the
literal filled list. By open confluence the two results have a
common reduct. Its two fillings still give the two prescribed lists,
since reductions instantiate and the lists are rigid. Two terms
that give identical syntax at both fillings by two distinct closed
terms agree literally. At a first different node an occurrence of
x would have to be matched by an expression having both different
fillers as its values. If that expression contains x properly its
size is already too large, and otherwise it is constant. Renaming
under binders preserves the argument. This proves the claimed open
list laws. No omega rule for arbitrary right sides is used.


[DoubleProbe.lean](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8104071572)
checks the implication for any rigid open target.

## 3. Returning to the same selector

Suppose S(n,w) is a finite template with only the command n and a
finite tuple w free. With a fresh x we are given a symbolic script

    S(n,w) (r n x)    ~>    x S(n,w'(n,w,x))                       (1)

of ordinary weak head contractions and replacements of a **head**
n by a fixed closed A, demanding n at least once. The replacement
keeps all suspended n's unchanged. The new tuple can consist of
any expressions in n,w,x. The script has d ordinary contractions.
One such script already suffices for the infinitude conclusion, without
any list assumptions. First derive one for the list commands.

Replace only the head occurrence. With n set to A this is
ordinary weak head evaluation with occasional identity instructions.
When ordinary evaluation reaches a given neutral head, the corresponding
symbolic script exists. Indeed follow the same head steps until a head
n is needed, then expose A. Between beta steps a closed A cannot have
another free n at the head. All scripts here are finite by head
standardization applied to the displayed normal forms. They can be used
after arbitrary capture-free substitution for the other free variables
and with extra arguments stacked on the right, stopping exactly at the
specified endpoint. In particular a command step then reads the entire
extended stack. Do not substitute A for inactive occurrences.

Run the following scripts with x and all h_j fresh and distinct.

    (r n x) h_0   ~>  h_0 U_0 V_0
    V_(j−1) h_j   ~>  h_j U_j V_j       (1 ≤ j ≤ i)
    U_i           ~>  x S.

Each displayed output defines the literal expressions used next.
At n=A these are forced spine lengths by confluence with the normal
list. In particular S(A,x,h_0,...,h_i) →* π_i, with all remaining
variables free. At least one n instruction occurs in the first i+1
lines (through h_i). Otherwise replay with C. At i the tail is I,
so its application must reduce to bare h_i, impossible with two
operands at a fresh variable. This includes i=0.

Form a second script with p,w and all z_j fresh,

    S(n,w,z_0,...,z_i) p  ~>  p c_0 ... c_i.

At n=A each c_j reduces to K' for j<i and to K for j=i, even
with p,w,z free. For each c_j use a script with fresh α,γ,

    c_j α γ  ~>  γ  (j<i),      c_i α γ  ~>  α.

The endpoints are literal with no surplus argument. These facts give
a **single** finite script

    S(n,w,z) (r n x)  ~>  x S(n,x,c'_0,...,c'_i).                 (1a)

Here c'_j is c_j with p replaced by r n x. First use the second
script with this p. Now run the first list line with h_0 := c'_0 and
the remaining c's stacked behind. Use the script for c'_0 with U_0,V_0
as arguments. If i>0 this leaves the next tail on the remaining
stack. Continue, substituting all h's already supplied. The last
choice leaves U_i, with no stack, to run the last line. This proves
(1a) and exhibits a demand for n even when S itself demanded none.
Nothing in the substituted data needs evaluation. The number d of
ordinary steps in (1a) is independent of every substitution for w,z,x.

This is (1) with the old x included among the auxiliary data w. The
x supplying the next call comes only from the current r n x.

## 4. The first demand

Before the first demand, the left expression reduces to

    n U_1 ... U_k                                                   (2)

in ≤d steps, for a fixed k≥1. If k were zero the remaining script
could never reach free x from A. Further, after n:=A and **any** closed
substitution for w, the head result is x with one argument. This is
a fact about reduction with x free.

Take T to be W from [Waiting switches §2](waiting-switches.md)
for H=Q and the chosen M. In particular T has cofinal stages with
no proper closed zero subterm. There is a closed a0 with

    Q a0 ≠ Q(T v_1 ... v_k)    for all k≥1 and closed v_j.          (3)

At every positive arity, any common reduct of Q applied to two
T-headed spines of that arity has coinciding descendants of those
operators, with all the operands still present.

Call S(T,w) at closed w a selector. A residual selector s is any
reduct thereof. Two facts hold for every such s.

* With x still free, s (r T x) has a reduct of the form
  T' V_1 ... V_k with T →* T'. Join the reduction through s
  and the specialization of (2) by open confluence. The whole
  application spine to k operands persists since T is a zero.
* No reduct of s (r T x) is closed. Otherwise replay from
  S(T,w) (r T x) with A replacing the original occurrences of T
  just at command positions. This replay is possible since these
  occurrences are closed zeros, so reductions inside their descendants
  can be omitted and all other steps can be repeated. A closed
  result stays closed. But (1) filled by A has head x, impossible
  by confluence. Occurrences of T inside w or r are left alone.

For a closed Y the term s (r T Y) is a zero by the first fact.
This is by confluence, since no reduct of T has a lambda reduct.

## 5. Work before filling the recursive argument

Write a comparison U ≤_p V for U ⇒^p J ←* V at some J, with p
inside-first parallel beta rounds, including idles, and arbitrary
steps on the right. It is closed under moving the left term ahead
by any reduction (parallel diamond), chaining with addition, and
application at the maximum cost. See [Budget](../../formal/FrontierResearch/Directed/Budget.lean).

An important case, by §4, is

    Q(T u_1 ... u_k) ≤_p Q(T v_1 ... v_k),     k ≥ 1.             (R)

Read out the comparisons u_j ≤_p v_j at all the immediate operands
of the coinciding marks. A parallel step induces at most one step on
the selected operand along any surviving copy, even when a redex
copies the enclosing application. The operands are originally
closed and a binder outside them cannot change them. The identical
reading without Q is immediate by the zero head.

We need an open version. For templates U,V with at most a fresh x
free, and fixed closed X,Y, write

    U ≼_p V   iff   U →* U' OPEN in x and U'[x:=X] ≤_p V[x:=Y]

for some U'. At a command node (R) with ≼ in place of ≤ and u_j,v_j
open in x, we still obtain u_j ≼_p v_j. Carry the marks from the
original term including the uncharged open prefix. No redex created
by substituting X has to be contracted in this prefix. Along the
ancestry of the common mark the selected operand first undergoes
open reductions, then at most p rounds after instantiation. It has
no free variables other than x before the substitution, hence no
surrounding binder can change it. This proves the assertion. This
version gives no free work inside the inserted X.

The relation ≼ composes by application at maximum cost. If U → U1
and V → V1 each by a single beta contraction while open, then
U ≼_p V implies U1 ≼_(p+1) V1. Join the free open prefix and U1
by open confluence. Instantiate and advance the left for free,
then advance the right by composing with a comparison of cost one.

Now take (1) at n=T with two arbitrary closed assignments to w,
keeping x free on both sides. Start with a comparison ≼_p of the
two initial expressions each supplied to Q. Advance through the
ordinary steps as above. At the first command instruction, read all
operands by (R), drop the enclosing Q and reassemble the new expression
with A as head by application at maximum cost. At later instructions
use the same argument without Q. The empty stack also permits this,
since A compares to itself at cost zero. At the end we have

    x S(T,w'_L)  ≼_(p+d)  x S(T,w'_R).

In an open reduct the neutral head x and its one application
persist. Filling it now gives

    X s ≤_(p+d) Y S(T,e_R),      S(T,e_L) →* s,                   (S)

for some closed tuples e_L,e_R. This distinguishes the x coming from
r from any old value in the selector, even if they are ultimately
filled by the same term.

## 6. Delay and a uniform bound

Use normal codes C0 I →* Q and D0 I →* r T by
abstracting a fresh identity variable inserted on the left of every
application, recursively. For instance encode a b by the application
of the fresh variable to the two recursively encoded children.
The I argument removes these extra occurrences. Set

    U = λs c f t z.(c I) (z (f I (s I^g s c f t))),
    N = λa_1 ... a_g.U,
    X(t) = N I^g N C0 D0 t.

For normal t all the components before the final selector are
normal. X(t) is fixed by G(T), since after the g guards
and the four supplied arguments it gives

    λz.(C0 I) (z (D0 I X(t))).

With the extra argument s supplied it therefore reaches

    (C0 I) (s (D0 I X(t)))                                         (4)

by head contractions. Write c for 5 plus the sum of the two code
decoding costs. Thus after the g guards it takes ≤c further
rounds to Q(s (r T X(t))) with no work in s. Put h=d+c, and
choose g>3h. These bounds are independent of g and of the closed
data. We shall charge only g−h guards, leaving h in reserve.

For each residual selector s and arbitrary X(t), mark the **whole**
argument Z = s (D0 I X(t)) in (4). It is a zero. At any reduct
of Z, in ≤h further parallel rounds one can reach a reduct of
T U_1 ... U_k with (2)'s specialized operands. Indeed the original
expression S(T,w) (D0 I X(t)) has a path of length ≤h to this
spine by decoding and (2). Push it past the arbitrary path through s
by the parallel diamond rectangle. The far side still has length
≤h. Thus after this work a surviving copy of Z has form

    T' V_1 ... V_k,  T →* T',                                      (5)

with closed operands. We call such a copy marked even after these
steps. Every later reduct has the same k-operand form.

## 7. A late term cannot give an early term

Take two distinct closed normal tags t,u and residual selectors s,v.
Suppose a common reduct J of X(t) s and X(u) v leaves fewer than
g−h initial guards consumed on one path. Call this path early,
with tag t. Then literally

    J = N_j I^j N C0 D0 t s',         j > h,

where N_j has j unused binders and body U, and s →* s'. All
proper left prefixes of this spine have a lambda reduct. All the
subterms of the normal components are normal.

On the other path a different penultimate tag rules out stopping
before supplying it, and having only one remaining argument rules
out stopping just after supplying it. Thus J is a reduct of (4)
with tag u and selector v. To justify that precise claim, factor
a reduction to the same endpoint at each head step in turn. Either
the head lambda still has the pending stack with separate reducts of
its body and arguments, or J is a reduct of the term obtained by
the specified head contraction. In the latter case the earlier
reductions in that body and its argument can also be performed
after contracting it, by substitution. The surrounding spine uses
only applications until this head lambda is consumed. In particular
the next pending binder cannot have disappeared through work under
the head lambda. The same proof applies to parallel steps by expansion
into ordinary steps here, as only the exact endpoint matters.

Mark (4)'s Z as in §6. Every copy at J is a closed zero. No copy
is the whole J. If it were, the ≤h rounds to (5) would leave at
least one initial guard, since each such round can remove at most
one, regardless of parallel work in s'. This is impossible because
(5) has a proper zero operator and such an early term has an operator
with a lambda reduct. No proper left prefix of J can be marked
either, and its normal components cannot contain such a copy.
Therefore all marks lie inside s'. Advance each to form (5) by §6.
This gives a further residual selector s'' and, by changing these
marks to a fresh y, a template s_y with

    Q y = X(t) s_y = Q(s_y (r T X(t)))                              (6)

at free y. Indeed the marked path from (4) replays with y as the
original argument and the unchanged components of the early prefix
can be restored by beta. This also covers zero surviving copies.

Now reduce s'' (r T x) with x **free**, as in §4, to T' V_1 ... V_k,
tracking all marks from s'' separately. Every surviving mark is still
a closed term of form (5). Advance the head T' to a cofinal stage
T0 having no proper closed zero subterm. A mark at the whole root
would leave a closed term, contrary to §4. A mark at a proper
prefix T0 V_1 ... V_j, j<k, is impossible, since (5) would then
make T0 an applied zero with a proper closed zero subterm. A mark
inside T0 is impossible for the same stage property. Equivalently,
when making the advance, the same arity argument excludes any mark
strictly containing T' but not the whole term, since an applied zero
cannot reduce to a clean stage. No mark of form (5) can equal T'
either. Hence the work to reach T0 can be done without breaking a
mark. All surviving marks now occur in V_j's. Replay with y at the
marks and substitute x:=X(t) to get

    s_y (r T X(t)) = T0 V_1(y) ... V_k(y).

Apply (6) at y=a0. This contradicts (3). The reversal of t,u has
the same proof. This rules out early endpoints on both paths.

## 8. Descent on the number of rounds

Fix distinct normal closed t,u. Suppose X=X(t) and Y=X(u) are
β-equal. Minimize p among comparisons

    Q(s (r T X)) ≤_p Q(v (r T Y)),

where s is any residual selector and v any literal selector.
There is one by using identical auxiliary data. This gives the
initial ≼ comparison in §5 at cost p, since one may reduce just
the left selector before filling the fresh x.

By (S) we have X s' ≤_(p+d) Y v' for another residual and literal
pair. By §7 both arms have consumed at least g−h guards. Peel those.
On the left, while unconsumed guards remain the only work possible
is one guard per round and arbitrary work in the selector. Keep the
resulting selector as a further residual. There are at most
p+d−(g−h) rounds left, allowing idle padding. On the right keep
the literal selector and replay its reductions later for free.

There are h guards left. Advance to Q(s'' (r T X)) on the left
for free and to Q(v' (r T Y)) on the right at cost ≤h+c. The
result has the form of the minimizing comparison at cost

    p+d−(g−h)+h+c = p+3h−g < p.

This contradiction proves separation. Taking infinitely many
distinct closed normal tags gives infinitely many fixed classes.
Selector work during the guard rounds was essential to account for.
Admitting all work inside the recursive input for free would instead
make p=0 vacuous.

## 9. Where a numerical interface could differ

Here is a sharper version of the short-command test from the
independent review. Define Hit_i(P) by a reduction π_i (P x) →* x U
at free x with one operand U. This is a c.e. β-saturated test on
closed P by confluence, since further work on x U retains its
head and its arity. It holds for a list of length >i and fails on
a list of length i. The theorem still works if we keep the long
command A but merely require failure of Hit_i(r T). Indeed if
the derivation of the h_j lines and U_i in §3 uses no n instruction
at all, it replays unchanged at T. Supplying the ordinary choices
K′ through the tails and K at the last step then proves Hit_i.
So a demand occurs and (1) follows.

For comparison suppose an external total computable operation maps
an index e to closed R_e. Its only promise is R_e x = P_l(x)
at free x if e returns one of two allowed lengths l=i,m with i<m.
There is an e that never returns and fails Hit_i(R_e). Indeed make
e search on its own index for Hit_i(R_e) and on success return i.
Such a hit contradicts the promise at i.

For this e an infinite row follows if just one closed decoder r
has r T x = R_e x and r A x = P_m(x) at free x for some A. One
can take T to be the waiting signal of e itself. More precisely,
choose any effective signals A_l for the successful lengths. In
the construction of §4 also simulate e, returning A_l on a permitted
answer. The prohibited replies remain impossible by the same
argument. Thus there is a uniform syntax operation e ↦ T_e which
supplies a suitable zero on every divergent e and A_l up to β
on success at l. For the special divergent e, agreement with R on
just T_e and one long successful signal therefore suffices. The
promise on external indices does not give such a lambda decoder
on these two signals. In particular a program receiving a numeral
for an index can compare numerals even when the signal itself has
no abstraction reduct.

This difference persists even when the external operation supplies
the **whole** operator. Suppose Q fixes two different classes a,b.
Let σ(e) be a computable closed output equal on all closed inputs
to λx z.Q(z P_l(x)) whenever e answers l. Put

    x0 = K K′,          z_i = λv.(π_i v) a b.

If Hit_i(P), then π_i (P x0) = K′. Thus the whole operator using
P in place of r n, applied to x0 and z_i, gives Q b = b. At length i
it gives Q a = a, since π_i applied to the list now returns I K = K.
Make e answer i on finding σ(e) x0 z_i = b. This is impossible, so
e diverges. Suppose there is one r with

* σ(e) X = G(T_e) X for every closed X, and
* σ(f) X = G(T_f) X at both probes, for one f answering m>i.

The second condition gives the long-command test by cancellation of
D from [Finite bounds §2](finite-bounds.md). The first condition
at x0 rules out Hit_i(r T_e). Hence G(T_e) has infinitely many fixed
classes. The first condition applied to each actual solution gives
infinitely many for σ(e) too. There is no inference of an open law
from agreement with σ(e) on all closed inputs.

## 10. A single recovery test for other programs

The same W of [Waiting switches §2](waiting-switches.md), here denoted
by T as before, yields a different test in which no selector is carried.
Let F be any closed operator. Suppose L,B,A,C are closed with

    L(F x) = Q(B T x),       B A x = x,       B C x ≠ x

at free x. Then F has infinitely many fixed classes. The middle
test again only needs Ω and Ω Ω by §2.

Indeed from F X ≤_p F Y, apply L. The single open conversion to
Q(B T x) gives a bounded cost e for the two changes of spelling,
by instantiating the two directions of one finite join. Follow
the symbolic weak head script for B n x ending at x by activating
A. A command demand must occur, since otherwise the script works
at C as well. As in §5 read the operands at that first demand
under Q, drop Q and continue. At the end x has no stack. If d
counts the ordinary contractions, we get for **all** X,Y

    F X ≤_p F Y   implies   X ≤_(p+e+d) Y.

This implies injectivity. If F fixes everything we are done.
Otherwise it is genuine in [the join cost estimate](../join-cost.md).
If there were finitely many fixed classes, some distinct delays
would agree with the left delay h arbitrarily large. On those
matches applying F saves at least h minus a fixed constant on
the least left cost. The displayed implication bounds that saving
by e+d, a contradiction.

For example, one recovery R(r A x) = x suffices for G(T), with R
closed. If R(r I x) ≠ x use L = λv.v R, B n x = R(r n x) and C=I.
Otherwise take L = λv.v (λw.T(R w)) and B n x = n(R(r n x)), with
successful command I and failed command Ω. This includes decoders
which ignore the command. Finite lists in general do not recover
the arbitrary original x from the supplied data. In fact
λs.s and λs v.s v agree at every π_i, since π_i is a lambda,
but their normal forms differ. This is where the selector in §5 matters.

## 11. Limits

[Verification](../../reviews/list-commands.md) distinguishes the
checked descent and the ordinary arguments. The open question for
this route is whether an external operation with only the numerical
promise can have exclusively finite failure rows, under the
hypothesis of a finite count greater than one.
