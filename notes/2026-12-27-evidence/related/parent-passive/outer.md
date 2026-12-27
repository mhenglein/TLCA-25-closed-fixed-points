# Removing the outer pair and allowing two closed tests

26 December 2026. Private, #149 comment 8103015341. Companion to
products.md 5e0d92995f9a72e65df4ed035fd3d1017f6d8f12f1d34380d44b3573eb9bfb57.
No eta, no constants, full beta. Base 779e976.

## 1. Statement

Fix any Q. Assume only that for some closed M the map
y ↦ Q(M y) has at least two fixed classes. In particular Q itself
may have two fixed classes, or Q ∘ R may have two periodic classes
for some R (take M = R ∘ (Q ∘ R)^(k−1) for a common period k).
Use

    G(n) = λx z.Q(z (r n x)).

There is a single closed zero T depending on Q,M and a separating
witness, independent of all commands and decoders below, such that
G(T) has infinitely many fixed classes whenever there is a returning
script as in §2. In particular the two list equations in products.md
suffice, even if they are given just at x = Ω and x = Ω Ω (§6).
There is no change in the outer program, and no leading lambda on
Q applied to an argument is required.

## 2. One script

Suppose S(n,w) is a finite template with only the command n and a
finite tuple w free. With a fresh x we are given a symbolic script

    S(n,w) (r n x)    ~>    x S(n,w'(n,w,x))                       (1)

of ordinary weak head contractions and replacements of a **head**
n by a fixed closed A, demanding n at least once. The replacement
keeps all suspended n's unchanged. The new tuple can consist of
any expressions in n,w,x. The script has d ordinary contractions.
The list script is precisely (1) with the old x included in w.
Indeed the x producing the return is independent of the old x.

Before the first demand, the left expression reduces to

    n U_1 ... U_k                                                   (2)

in ≤d steps, for a fixed k≥1. If k were zero the remaining script
could never reach free x from A. Further, after n:=A and ANY closed
substitution for w, the head result is x with one argument. This is
a fact about reduction with x free.

Use products.md §2 with the same simultaneous search for a and P
now defined using Q ∘ M. In the V reply return D_k(M b), where
b = point(λs.V (D_k(M a)) (D_k(M s))). Include a second reply
returning D_k(M P) on finding Q(T v_1 ... v_k) = a at any k≥1
for any closed operands. It too would give a=P. Thus the same
conclusions hold for B(U) = Q U, with the extra gap

    Q a0 ≠ Q(T v_1 ... v_k)    for all k≥1 and closed v_j,          (3)

where a0=M a. We can still exclude one additional proper c.e.
saturated set by the usual third reply.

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

## 3. Delay and a uniform bound

Use normal codes C0 I →* Q and D0 I →* r T as before. Set

    U = λs c f t z.(c I) (z (f I (s I^g s c f t))),
    N = λa_1 ... a_g.U,
    X(t) = N I^g N C0 D0 t.

For normal t all the components before the final selector are
normal. This is a fixed point of G(T), since after the g guards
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

## 4. A late term cannot give an early term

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

Mark (4)'s Z as in §3. Every copy at J is a closed zero. No copy
is the whole J. If it were, the ≤h rounds to (5) would leave at
least one initial guard, since each such round can remove at most
one, regardless of parallel work in s'. This is impossible because
(5) has a proper zero operator and such an early term has an operator
with a lambda reduct. No proper left prefix of J can be marked
either, and its normal components cannot contain such a copy.
Therefore all marks lie inside s'. Advance each to form (5) by §3.
This gives a further residual selector s'' and, by changing these
marks to a fresh y, a template s_y with

    Q y = X(t) s_y = Q(s_y (r T X(t)))                              (6)

at free y. Indeed the marked path from (4) replays with y as the
original argument and the unchanged components of the early prefix
can be restored by beta. This also covers zero surviving copies.

Now reduce s'' (r T x) with x **free**, as in §2, to T' V_1 ... V_k,
tracking all marks from s'' separately. Every surviving mark is still
a closed term of form (5). Advance the head T' to a cofinal stage
T0 having no proper closed zero subterm. A mark at the whole root
would leave a closed term, contrary to §2. A mark at a proper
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

## 5. Descent

Use (6) from **products.md §4** with B(V)=Q V, using literal X(t)
and X(u) at the active slot and an arbitrary residual selector
on the left. Existence of an initial comparison follows from beta
equality of these X's by taking identical auxiliary data. The open
prefix and script arguments there give X(t) s ≤_(p+d) X(u) v with
a residual selector on the left and literal selector on the right.
By §4 both arms have consumed at least g−h guards. Peel those,
keeping all selector work on the left in its residual selector.
Restore the right selector literally by replaying its reductions
later. There are h guards left. Advance to Q(s' (r T X(t))) on
the left for free and to Q(v (r T X(u))) on the right at cost
≤h+c. This gives another comparison of the required form with cost

    p+d−(g−h)+h+c = p+3h−g < p.

Minimizing p gives the contradiction. In particular taking all
closed normal tags gives infinitely many fixed classes at T.

## 6. Two tests

For each of the two list commands it suffices to check equality
with its proposed list at x=Ω and x=Ω Ω. These are distinct closed
rigid zeros, meaning all their reducts are literal identities of the
starting terms. So are their applications to the fixed normal selectors,
and the two filled lists are rigid. By confluence the program at
either test reduces to the proposed literal list. Lift the reduction
at the original argument to a free variable x, skipping steps inside
its descendants. Each final marked copy is identical to the test.
Hence the resulting open term, refilled by that test, gives the
literal filled list. By open confluence the two resulting open terms have a
common reduct. Its two fillings still give the two prescribed lists,
since reductions instantiate and the lists are rigid. Two terms
that give identical syntax at both fillings by two distinct closed
terms agree literally. At a first different node an occurrence of
x would have to be matched by an expression having both different
fillers as its values. If that expression contains x properly its
size is already too large, and otherwise it is constant. Renaming
under binders preserves the argument. This proves the claimed open
list laws. No omega rule for arbitrary right sides is used.
