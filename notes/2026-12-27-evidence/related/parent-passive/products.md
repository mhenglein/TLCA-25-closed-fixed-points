# Two list lengths force infinitely many solutions at a single bad input

26 December 2026. Working argument under #149 comment 8103015341.
Base 779e976. Finite pure untyped lambda terms, beta alone.
All objects closed except displayed free variables and the templates.
Each fixed point below is a closed beta class.

## 1. Statement

Let F have at least two fixed classes. Write I for identity,
K,K' for first and second choice, <u,v> = λp.p u v, and

    Q = λw p.p (F(w K)) I,         B(U) = λp.p (F(U K)) I.

So B(U) is the contracted spelling of Q U, a literal template. The
fixed classes of Q correspond exactly to those of F by taking first
coordinate and pairing with I. No finiteness is assumed. Let

    G(n) = λx z.B(z (r n x)).

Use nested pairs ending in I as lists and π_i = λv.v K' ... K' K,
with i copies of K'. Suppose that for two commands A,C and m > i ≥ 0,

    r A x = [x π_0,...,x π_(m−1)],       r C x = [x π_0,...,x π_(i−1)]

at **free** x. Empty list means I. Then there is a SINGLE closed
zero T, chosen using just Q, for which G(T) has infinitely many fixed
classes. The same T works for every r,A,C,i,m. In particular a
decoder that implements these two lists on numerals cannot impose
a finite bound at every other closed command. The two successful
counts themselves are N(F)^m and N(F)^i, by the list retraction
in Trays §1. We do not presume any equation on a third command.

## 2. Simultaneous reading of all operands

Write a comparison U ≤_p V for U ⇒^p J ←* V at some J, with p
inside-first parallel beta rounds, including idles, and arbitrary
steps on the right. It is closed under moving the left term ahead
by any reduction (parallel diamond), chaining with addition, and
application at the maximum cost. See FrontierResearch.Directed.Budget.

Take a fixed a of Q different from P = point(λw.Q w), where
point(H) = (λx.H(x x))(λx.H(x x)). For k ≥ 1 write D_k(b) for b
with k unused leading binders. Use the waiting construction of
Single intervening program §2 with the following simultaneous search.
On finding a k, two k-tuples of closed terms u,v and a closed V with

    V y T = Q(y u_1 ... u_k),       V T z = Q(z v_1 ... v_k)

at free y,z, return D_k(b), where

    b = point(λs.V (D_k(a)) (D_k(s))).

Unfold once and use the first law to get b = Q a = a. Replacing the
first argument inside the defining binder by T gives b = P by the
second law. Thus no reply occurs. T is a zero, with cofinal stages
having no proper closed zero subterm. This construction may also avoid
one specified proper c.e. saturated set, by returning a missed element
on a membership proof. Everything in this paragraph holds for every
spelling of T, since the forbidden laws are equational.

For any k ≥ 1, any comparison

    B(T u_1 ... u_k) ≤_p B(T v_1 ... v_k)                         (1)

reads all k operand comparisons u_j ≤_p v_j. Indeed some two
descendants of the displayed operator marks T must coincide in the
original endpoint. Otherwise advance the outermost marks to cofinal
stages. Strictly nested marks travel with their immediate application,
so cannot rise to a containing root, and cannot survive at a stage.
Restoring two independent variables at disjoint surviving marks gives
the forbidden V as in Single intervening program §2. Replacing the
marks on one path replays that path with the variable in place of
the original T, using the other marks' convertibility to T. In (1)
the applications down to all k operands survive wherever that mark
survives. Each such path gives at most one parallel step of an operand
per round, even when a surrounding redex copies the spine. All original
operands are closed, so outside substitutions act trivially on them.
The identical reading without B is immediate by the zero head.

We need an open version. For templates U,V with at most a fresh x
free, and fixed closed X,Y, write

    U ≼_p V   iff   U →* U' OPEN in x and U'[x:=X] ≤_p V[x:=Y]

for some U'. At a command node (1) with ≼ in place of ≤ and u_j,v_j
open in x, we still obtain u_j ≼_p v_j. Carry the marks from the
original term including the uncharged open prefix. No redex created
by substituting X has to be contracted in this prefix. Along the
ancestry of the common mark the selected operand first undergoes
open reductions, then at most p rounds after instantiation. It has
no free variables other than x before the substitution, hence no
surrounding binder can change it. This proves the assertion. This
version does NOT give free work inside the inserted X.

The relation ≼ composes by application at maximum cost. If U → U1
and V → V1 each by a single beta contraction while open, then
U ≼_p V implies U1 ≼_(p+1) V1. Join the free open prefix and U1
by open confluence. Instantiate and advance the left for free,
then advance the right by composing with a comparison of cost one.

## 3. A finite script that creates its next selector

Use ordinary weak head contractions, admitting one further instruction.
At a head n replace **just that head occurrence** of the command
variable by A. Operands keep their n's. With n set to A this is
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

    S(n,w,z) (r n x)  ~>  x S(n,x,c'_0,...,c'_i).                 (2)

Here c'_j is c_j with p replaced by r n x. First use the second
script with this p. Now run the first list line with h_0 := c'_0 and
the remaining c's stacked behind. Use the script for c'_0 with U_0,V_0
as arguments. If i>0 this leaves the next tail on the remaining
stack. Continue, substituting all h's already supplied. The last
choice leaves U_i, with no stack, to run the last line. This proves
(2) and exhibits a demand for n even when S itself demanded none.
Nothing in the substituted data needs evaluation. The number d of
ordinary steps in (2) is independent of every substitution for w,z,x.

Here and below the tuple in an S expression has exactly i+1 entries.
Fix arbitrary closed w_L,z_L and w_R,z_R. Specialize n=T on both
sides of (2) and keep x free for ≼. Start with a comparison ≼_p of
the two initial expressions enclosed in B. Advance through the
ordinary steps by §2. At the first command instruction, read all
operands by (1), drop B and reassemble the new expression with A
as head by application at maximum cost. At later instructions use
the same argument without B. The empty stack also permits this,
since A compares to itself at cost zero. At the end we have

    x S(n,x,c'_L)[n:=T]  ≼_(p+d)  x S(n,x,c'_R)[n:=T].

In a reduct open in x the neutral head x and its one application
persist. Consequently at closed instantiation we obtain

    X s ≤_(p+d) Y S(T,Y,e_R),      S(T,X,e_L) →* s,               (3)

for some closed tuples e_L,e_R. This is the reason for distinguishing
the x coming from r from w inside the old selector, even if they are
ultimately filled by the same term.

## 4. Spending more rounds than the script costs

Choose closed normal codes C0,D0 with C0 I →* F, D0 I →* r T.
For example abstract a fresh variable inserted as an identity operator
in front of the left child of every application, recursively.
Define normal terms (superscript g denotes that many I arguments)

    U = λs c f t z p.p ((c I) ((z (f I (s I^g s c f t))) K)) I,
    N = λa_1 ... a_g.U,
    X(t) = N I^g N C0 D0 t.

Take g≥1. For a closed normal tag t this unfolds to

    λz p.p ((C0 I) ((z (D0 I X(t))) K)) I,

so is a fixed point of G(T). After g initial head steps, the term
X(t) s becomes U N C0 D0 t s. In c more steps it reduces to

    B(s (r T X(t)))                                                (4)

by supplying the five arguments and decoding C0 I and D0 I. Here c
is independent of g, t, s, and no work inside s is required.

Suppose t and u are distinct closed normal forms. In any comparison

    X(t) s ≤_b X(u) v

both arms have consumed all g initial head steps. Before the last
of those steps the term still has a normal head lambda, at least
six arguments and an unchanged penultimate tag. The only other
possible work is inside the last argument. On the other path, until
the tag itself is supplied, that path still has its own different
penultimate tag, including during work under remaining binders. After
supplying the tag but before applying the last argument it has just
one argument on a head lambda. After applying that argument it
has a permanent lambda root. Thus no early endpoint can be shared.
Inside-first parallel rounds cannot consume more than one of the
initial steps per round, since only the head redex and work inside
the last argument are available. It follows b≥g and

    U N C0 D0 t s' ≤_(b−g) U N C0 D0 u v,       s →* s'.          (5)

Take s' as it stands when the last guard is consumed, padding idle
rounds as needed. On the right keep v literal and replay any earlier
work in it after passing the guards. Such work is free on the right.

Choose g > d+c. Assume X=X(t) and Y=X(u) are beta equal. Minimize p
for comparisons

    B(s (r T X)) ≤_p B(S(T,Y,e_R) (r T Y)),    S(T,X,e_L) →* s    (6)

over closed tuples and reducts s. There is one by beta equality,
using identical initial tuples. This gives the initial ≼ comparison
of §3 with w_L=X and w_R=Y, by reducing just the selector before
filling the fresh x. Obtain (3) and apply (5). Advance on the left
to (4) for free and on the right at cost c. The result is (6) at
p+d−g+c < p with new tuples and a further reduct of their left
selector. Contradiction. Distinct normal tags give countably many
fixed classes. This proves §1.

The two permissions in (6) are essential to this proof. Allowing
arbitrary uncharged work on the whole closed expression would make
cost zero vacuous. Forbidding the left selector's reductions would
incorrectly neglect work done during the g guard rounds.
