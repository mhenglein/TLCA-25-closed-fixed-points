# Cutting at a finite depth on an Ω spine

21 December 2026 · [Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7920999230) · [Controls](../experiments/route-c/truncate.py) · [Problem](../research/problem.md)

A single observation can force infinitely many actual β-fixed points
even when **every** distinguishing β-output retains every closed term.
The example below defeats the missing-term premise of the
[closed cut](route-c-closed-cuts.md#a-uniform-implication).
This is an informal proof. The last example shows why the test alone cannot settle the count.

## One family for all depths

Put δ = λx.x x and Ω = δ δ. For each h ≥ 0 let →ₕ allow β and

    Ω A₁ … Aₕ B → Ω A₁ … Aₕ

anywhere, including under binders. Match the literal prefix. Write =ₕ
for conversion. W misses M at h if every h-reduct of W can continue
to a term containing **no h-reduct** of M as a subterm. Take W,M closed.

For closed F there is one closed S with F(S t) =β S t. Either S is
injective on closed β-classes or there is p ≥ 1 such that, for all h
and every X in Fᵖ(⋂ₙ im Fⁿ), the following holds for closed H.

    H X =ₕ W and W misses M at h  imply  H(Fⁿ z) =ₕ W
    with z free, for all sufficiently large n.                         (1)

The images use pure β. They cover all fixed points and all points on
complete backward histories. The threshold may depend on the test.
At X = S t implication (1) holds without a collision hypothesis.

Thus if H separates two β-fixed points even at one depth h and one
answer misses a term there, S is injective. Just fill z by the other
point. No inference from =ₕ back to β is used.

## Why the open test survives

In one parallel round reduce the children and optionally contract a
pre-existing root redex. The full development Δ takes every option
to contract, working inside out. Parallel substitution holds by
induction since the truncation pattern has closed head and unrestricted
operands. If U ⇒ V then V ⇒ ΔU. For a β root use substitution if
contracted, otherwise develop the children and contract. At a truncation
the Ω can only repeat itself and no shorter prefix can truncate. Thus
develop the retained arguments and drop the last if still present.
The other cases use congruence, even if a new redex appeared. This gives
confluence and preservation of ⇒ by Δ by applying the triangle twice.
Ordinary and parallel paths have the same closure. After m rounds
the result reaches ΔᵐU by induction. Hence repeatedly taking a full
development and then extra steps gives a cofinal sequence.

Suppose T(a,y) =ₕ W =ₕ T(x,b) with x,y fresh, a,b closed. Then
T(x,y) =ₕ W openly. Lift the first path to a closed reduct, leaving
the supplied a marked by an x-headed spine in the lift. Ignore steps
inside a mark. When a marked function consumes an argument, mark the
whole result and append the lifted operand to the spine. Replay exterior
β steps, also substituting into stored operands with binders fresh.
A truncation with untouched Ω replays, discarding the last operand.

If a mark covers Ω or a longer prefix, the lifted application already
has head x. If marks damage parts of Ω, the lifted head reaches x
in at most **three** β steps. Each half is δ, x-headed, λr.X or
λr.r X with X headed by x. A damaged left half applied to any such
right half exposes x in at most two steps. An intact left half first
duplicates the damaged right half. Indeed δ(λr.r x) needs all three.
See also [the masked Ω argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/rewired-proofs.md#2-testing-the-next-call-without-deciding-divergence).
In these cases mark the whole actual result with the resulting lifted
spine. This covers a truncation first enabled by a substitution.

At the lifted endpoint every y lies under an x head since the actual
endpoint is closed. This property persists under both rules. Such
spines may be copied, extended or discarded but cannot occur inside
literal Ω. The opposite lift puts every x under a y head. At a common
reduct an outermost such head is impossible. The reduct is closed,
and substituting a identifies its class with W.

## A tag that the new rule cannot shorten

Adapt [Delayed names §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/delayed-names.md#1-a-fixed-point-outside-all-classes-missing-a-payload).
Use J = λx.x x x and R = J J. Its only reducts Rᵢ are R followed by
i copies of J. It never supplies a binder or an Ω prefix. With Scott
o = λa b.a and s(n) = λa b.b n, take the normal open enumerator E(n)
there. It prints each closed text literally by β at arbitrarily late
numerals. As there, guard applications by n I (λw.I) with I = λx.x.

    Gᵢ = λg n.Rᵢ E(n) (g g s(n))       T(t) = R (G₀ G₀ o) t
    L(b) ::= Gᵢ Gⱼ b | Rᵢ U L(s(b)) | (λn.Rᵢ U L(s(n))) b.

Here b is o or a variable under finitely many constructors. U is
arbitrary. This grammar is stable under both rules. The G bodies
only advance their R, and supplying a pending binder substitutes b
in the continuation. From L(o) consume pending binders down the right
until the next G pair, then run to a late print of M. Every further
reduct keeps some h-reduct of M in that field.

Use closed normal A,Q with A x Q →* F x by β at free x as in
[Open stacks §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0daa4e073276a6cf443b102d9da8e6663eb57b/notes/open-stacks.md#1-the-terms).
Write D for five unused binders and ā for a,I,I,I,I.

    V(a) = λv D f.f (v v ā A Q)       N(a,b) = V(a) V(b)
    P(x) = λD f.f x                   U(a) = N(a,a) ā A Q
    S t = U(T(t)).

N(a,b) contracts to P(N(b,b) ā A Q), equal by β to P(U(b))
because the next call ignores those five operands. Thus U(a) is
F-fixed even openly. Allow tags Rᵢ L(o) t with arbitrary t. Replacing
a whole N inside such a tag by anything preserves the grammar. Outside
the old U fields and t, redex operators have at most two leading binders,
whereas V has seven. In pure β a join of tags from T(t),T(u) forces
a join of t,u by the last operand.

## Cutting and transferring a collision

Test equality to W at depth h in any context, allowing external free
names. At disjoint marked N(a,b) with admissible tags free of local
names, first secure M in both streams. If the test passes, join to W
and continue to an endpoint avoiding all h-reducts of M. Track whole
seeds. Internal reductions affect only tags. At a seed contraction
raise the generation j from its current value by one on the successor
N(b,b), starting at zero. Exterior steps transport marks. Truncation
can meet a whole seed only in an unrestricted operand, since a seed
cannot be in δ δ or equal a prefix starting at Ω. Every survivor
would retain M up to reduction, so none survive.

Read generation j as P(F^(k−j) z) for fresh z and k above all generations.
The successor reading applied to ā A Q gives F^(k−j) z by β.
Exterior steps preserve the reading up to =ₕ, including truncations.
Hence the test passes openly with P(Fᵏ z) at the initial sites for
all large k. Applied to S t this proves (1) directly. In any test a
mixed seed is interchangeable with P(S I). Cut and fill z by S I.
Conversely use the literal seed for P(S I), cut and fill by U(b).

Now take a **pure β** collision S t =β S u =β Y for inequivalent t,u.
Follow the initial seed on each path to a common reduct. Opposite
marks cannot coincide by the last operand test. Proper nesting can
only occur inside tags. Choose p larger than all generations. Replace
only the outermost marks in the union by P(F^(p−1−j) x) on the first
side and the same with y on the second, obtaining B(x,y).

In every test B(x,Y) passes exactly when Fᵖ x passes. Restore outer
second marks by β using Y. Compared with reading all first marks,
the only edits left are in tags of those restored seeds. The mixed
seed interchange applies on both versions by the grammar, even with
x free. The first reading gives Fᵖ x by the generation calculation.
Likewise B(Y,y) tests as Fᵖ y.

Let X =β Fᵖ q with q in every image. Given H X =ₕ W, both H B(q,Y)
and H B(Y,q) pass. Cut Y =β S t in each at the same large k.
Write q =β Fᵏ v. Now H B(Fᵏ x,Fᵏ y) passes when either variable alone
is filled by v. The two lifts prove it passes openly. Fill y by Y
and use the first axis to get H(F^(p+k) x) =ₕ W. This proves (1).

The [closed diagonal test](route-c-closed-cuts.md#a-graph-test-at-one-point)
also works here without extra parameters. For n above threshold,
K(t,…,t) =ₕ Fⁿ t at t = R M suffices. In H(K(t,…,t)) mark these
inputs on a path to a clean endpoint. None can survive, supply a
binder or participate in an Ω head. Replay with independent variables.
This gives H(K(x₁,…,xᵣ)) =ₕ W openly. Arbitrary zero parameters need
care since Ω x =₀ Ω fails with a free head replacing Ω.

## A strict example

Fix h. Put C₀ = Ω I … I with h operands, C = C₀ (G₀ G₀ o), and

    D = λr x k.r r x k       B(t) = D D t C        F = λx.B(x)
    A = λv.B(v v)            X = A A.

X is β-fixed. For pure β, B(t) has no abstraction reduct. A full
development of D D gives λx k.D D x k, so two further steps restore
the layer with developed arguments. These stops are cofinal and still
applications. The same calculation with fresh c for C shows that no
reduct loses c. Otherwise a later stop could not contain it.

Suppose H distinguishes two points in the β-image of F. For **every**
closed t,M first expose M in the stream of B(t). From this point every
reduct of H(B(t)) contains a reduct of M. Indeed a whole marked B(t)
cannot supply a binder. If all copies disappear, replay with a fresh
input makes H constant on the image. Inside a surviving copy replace
the exposed C by c. It cannot supply a binder either, so exterior
steps replay and some copy of c remains by the layer calculation.
Each corresponding C still contains the secured field. This rules
out the old missing-term premise on the whole image.

At depth h replace C by C₀ throughout, writing primes. Then X =ₕ X′.
Full development of X′ followed by restoring the D D calls, including
inside both copies of the developed half, gives B′(X′). Repeating
gives cofinal stops B′ⁿ(X′). No truncation is present at these stops.
All binders there are used, so the normal K = λx y.x is absent.
Thus X misses K at h by confluence. Yet Fⁿ z =ₕ B′ⁿ(z) still requires
z for every n. A development followed by restoration returns exactly
B′ⁿ(z), so no reduct can lose z. With H the identity, (1) forces a
closed injection into the actual β-fixed points.

## Where every depth fails

Put L = G₀ G₀ o and now take F = λx.R L x. For any h, if H(F t)
misses M at h, first secure M in L. Mark all of R L t with the stream
so advanced. In a continuation to a clean endpoint the mark cannot
supply a binder or an Ω prefix. Its stream retains a reduct of M,
so every copy disappears. Replaying with a free input gives H z =ₕ
H(F t) openly. Thus (1) holds everywhere on the image at every depth.

Yet this F has a closed injection of β-fixed points. Put
A = λv w.R L (v v w) and take A A t. For arbitrary t, all pure reducts
belong to the following finite-tree grammar. A′, A″ are independently
reduced copies of A and L′ a reduct of L.

    P(t) ::= A′ A″ t′ | (λw.Rᵢ L′ P(w)) t′ | Rᵢ L′ P(t)
    where t →* t′.

In A only R and L reduce. Inside a pending binder use the grammar at
the variable w, renaming binders fresh. Supplying t′ replaces that
variable by t′, which gives a legal P(t). This proves stability by
induction. The three spine heads have respectively two binders, one
binder with application head J in its body, and J itself with variable
head in its body. Thus in a join the first two cases recover a common
reduct of the tags at the last operand. In the third case descend to
the strictly smaller last operand. This proves injectivity directly.

The [script](../experiments/route-c/truncate.py) checks 168 damaged
heads, 3,822 parallel triangle instances and four opening waves at
each h from 0 to 3. The two β reducers agree on the sampled steps.
The remaining obstacle is to force an injection or rule out a finite
list when universal streams survive inside less rigid operators.
