# Stationary points and two-cycles of a recurrence

14 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7702951756) · [Problem](../research/problem.md)

## Route before implementation

Write a point as a Church pair. Shift (a,b) to (b,C a b). Count fixed
classes using the diagonal, then count returns at time two by the equations
at both orders of the pair. Check arbitrary inputs and arbitrary periods.
Start with a free variable before changing to closed tests. Try to realize
one stationary class and a proper two-cycle using a classifier identifying
the diagonal. Test both separation and exhaustion. Compare the literal
comparison bounds in [C021](../research/claims/C021.md) with the two
arguments at a diagonal entry. Check whether the same obstruction also
affects cyclic recurrences with more entries. A finite example would need
a bound for every closed point, including those outside any proposed list.

### Extension to changing controls

[Updated plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7703353685).
Generalize the shift by letting its control depend on every position.
Use one list for all closed F. Recognize an edge on a closed path with
stationary projection by a positive test on a finite word of controls.
Check the claim on arbitrary inputs before considering any trajectories
built with a fixed point combinator. Extend the tagged streams of
[A116](../research/approaches/A116.md) to supply different controls
without losing syntactic separation. Use the same list in both proofs.
Compare the resulting family with the special case of constant controls.

## 1. A two-cycle would be enough for three classes if it were unique

All equalities of terms are β-conversions. All inputs are closed finite
terms except where free variables are stated. Write ⟨x,y⟩ for λs.s x y
with fresh s and L,R for its projections. For any closed binary C put

    S X = ⟨R X, C (L X) (R X)⟩.

If C is the first projection, S swaps pairs. All diagonal pairs are fixed
and all other pairs have period two. In general the complete tests are

    S X = X       iff  X = ⟨a,a⟩ and C a a = a for some a,
    S² X = X      iff  X = ⟨a,b⟩ and C a b = a, C b a = b for some a,b.

Indeed X is then equal to a pair because the last application outputs a
pair. A pair is recovered from its projections. Applying S to the pair
once and twice gives the tests, including their converses. This argument
never expands an arbitrary input into its projections.
[Shift](../formal/FrontierResearch/TwoCoordinate/Shift.lean) checks the
arbitrary-input step and the equations. One fixed class and just one
unordered solution with a ≠ b would give exactly three fixed classes of S².

Here is the result for a family containing a copy of **every attainable
fixed count**. Given any closed F we construct a binary U as C. Fixed
classes of S are in bijection with those of F. If F has no proper
two-cycle, S has none. If F has a proper two-cycle, S has infinitely many
disjoint proper two-cycles. Thus squaring S cannot turn one fixed class
into three. In fact every length has the same test for a nonfixed return
of F, and every system of controls in §2 gives the same count.

The question about arbitrary C remains open. For example C a b = F b
already gives back the original dynamics. The conclusion about squaring
uses the specific U below.

For a boundary check take a = λu v.u and b = λu v.v. Put Ω =
(λz.z z)(λz.z z) and C x y = x (y Ω a) (y b Ω). This C has C a b = a,
C b a = b and C a a = C b b = Ω. It cannot give a finite fixed count.
The pair ⟨a,b⟩ is normal and has a proper cycle, so
[C013](../research/claims/C013.md) gives infinitely many fixed classes
of S. Checking just the two displayed diagonal inputs would miss them.

## 2. A control at every position

Write S(F) for the set of closed fixed classes of F. There are closed W
and k independent of F. Put U = W F and j(A) = ⟨A,k⟩. A control is any
closed term t, with no normalization condition. The operation U t X uses
t as its first argument and the state X as its second.

* L(U t X) = F(L X). Every U t has fixed set exactly j(S(F)).
* U t X = U u Y iff X = Y and either t = u or X belongs to j(S(F)).
  In particular different controls have images meeting exactly at the
  common fixed classes. Also X ↦ U (T X) X is injective and has that
  same fixed set for every closed T.
* Choose m ≥ 1 and m arbitrary closed control programs Tᵢ. Index states
  modulo m. Solve simultaneously

      Xᵢ = U (Tᵢ [Xᵢ₋₁,Xᵢ₋₂,…,Xᵢ]) Xᵢ₋₁.                              (1)

  Brackets denote an m-entry list of nested pairs ending at I. Every
  control can read **every state**, even the one it helps to define.
  Reordering the list or using the states as separate arguments makes
  no difference, by the m closed projections. The number of solution
  tuples, modulo coordinatewise β, is

      |S(F)|   if Fᵐ A = A implies F A = A for all closed A,
      ℵ₀       otherwise.

  In the first case the solutions are exactly the constant tuples j(A)
  with F A = A. In the second case for each A with Fᵐ A = A and F A ≠ A
  we get a family Xᵢ(z) with L X₀(z) = A. Each phase is a closed function
  of the arbitrary closed parameter z. For fixed F,m,A, even comparing
  two choices T,T′ of the entire control table,

      Xᵢ(T,z) = Xⱼ(T′,z′)   implies   i = j mod m and z = z′.             (2)

  There is no converse across different tables. With one table the
  converse is congruence. In particular each constructed tuple has m
  distinct entries, even if the period of A is a proper divisor of m.

[The uniform result](../formal/FrontierResearch/TwoCoordinate/Rings.lean#L81)
uses n = m−1. The temporal order is fixed by the last argument of U.
Only the controls are unrestricted. The upper bound ℵ₀ holds for every
finite tuple by [finite syntax](../research/claims/C001.md).

## 3. Reading a closed path

For arbitrary closed h,t,x use r(h,t,x) = ⟨⟨h,t⟩,x⟩. On an arbitrary
raw input read h,t,x by the same projections. Write y = h t x.
Accept the input if

    L y = L x   and   h uᵣ (…(h u₁ y)…) = x for some r ≥ 0 and u₁,…,uᵣ.

The empty continuation means y = x. This is a positive test, stable
under β. Guess a finite list of closed terms and two conversions. In
[Paths](../formal/FrontierResearch/TwoCoordinate/Paths.lean#L93) the
list is the right spine of a finite binary tree. Its left children code
application trees for the controls, with the outermost control first.
The empty tree is the zero-step path. Every closed control has a name
by Interpret.covers. No single program choosing a control from the
current state is required. The input r(λt.I,I,I) is accepted.

Use [A105](../research/approaches/A105.md)'s list with one block.
The literal classifier J identifies all accepted inputs and otherwise
compares by β. Every printed endpoint is accepted. Write k for the
answer at the first endpoint. By self-application construct

    U t X = ⟨F(L X), J(r(U,t,X))⟩.                                      (3)

Abstracting over F gives W. The search is chosen **before** F, with U
itself passed in the raw input. U need not quote itself, a state or a
control. See [Switch](../formal/FrontierResearch/TwoCoordinate/Switch.lean).

Consider an edge X → U t X with F(L X) = L X and a return path to X.
Every step of the resulting loop has the same first projection and can
return along the remaining edges. Thus every edge is accepted and each
output equals j(L X). This includes the last edge into X and hence X
itself. Conversely an edge from X to X has stationary projection and an
empty return path. It follows that all fixed classes have the stated
form.

For existence, fix t and A with F A = A. First solve

    b = J(r(U,t,⟨A,b⟩))

by the fixed point theorem. Then ⟨A,b⟩ is fixed by U t, so b = k. This
proves U t j(A) = j(A) for every t without assuming acceptance of the
desired point. Now if U t X = U u Y, either the raw inputs coincide,
which gives t = u and X = Y, or both are accepted. In the latter case
each input state equals the common output. This proves both directions
of the cancellation criterion in §2.

Projecting any solution of (1) gives Fᵐ(L X₀) = L X₀. If this projection
is fixed, the closed-path calculation forces every entry to be j(L X₀).
All such constant tuples work with arbitrary controls.
[Count](../formal/FrontierResearch/TwoCoordinate/Count.lean) proves
these facts even for controls chosen after the tuple.

## 4. Moving projections and arbitrary controls

Fix Fᵐ A = A with F A ≠ A. Write Aᵢ = Fⁱ A, indices modulo m. No
Aᵢ is fixed, since iterating up to the next multiple of m would make A
fixed. Write e₀ = I, e₁ = λx.x x. With a free parameter z form m
closed-after-substitution streams

    sᵢ(z) = ⟨⟨Aᵢ,markᵢ(z)⟩,sᵢ₋₁(z)⟩,
    mark₀(z) = ⟨e₁,z⟩,        markᵢ(z) = ⟨e₀,I⟩ for 0 < i < m.

These equations have finite programs. Substitute m−1 right sides into
the zeroth and take a fixed point under λz. This is the
[A116 packet construction](../formal/FrontierResearch/PeriodAmplification/Packets.lean)
with starting argument F A, so the value at phase zero is Fᵐ A = A.
Equality of two streams implies equal phases and equal parameters.
Strip tails until one mark is at zero. The other must be at zero by
the two inequivalent normal tags. Project the second entries.

### Giving the control its arguments

Let B be a variable for a builder taking a stream to a state. Write
a(s) = L(L s). Construct one closed P for the entire control table.
On arguments B,sᵢ it reads the position i, then returns

    Tᵢ [B(R sᵢ), B(R² sᵢ), …, B(Rᵐ sᵢ)].

Indeed L(R(L s)) reads the bit e. The term e (λx.K) I u v, where
K = λx y.x, returns u at e₀ and v at e₁. Check for a mark at the
current packet, then on successive tails. The first mark is i tail
steps away. Stop after m−1 tests with the last remaining program.
The computation needs no decision about equality of states or labels.
[Control.call](../formal/FrontierResearch/TwoCoordinate/Control.lean#L108)
proves this for every B, including any behavior of B on the selected
streams.

Write J̄(v) for the literal abstraction after substituting v into the
classifier body. Use the finite terms

    D = λd s.⟨a(s), J̄(r(U,P (d d) s,d d (R s)))⟩,
    B = D D,       Xᵢ(T,z) = B sᵢ(z).

The occurrence d d in P's argument is deliberate. Two head contractions
give the displayed output with B as builder. The first coordinate is
Aᵢ = F(L Xᵢ₋₁). The last argument of r equals Xᵢ₋₁ and the control
is now Tᵢ applied to the whole list in (1). Equation (3) proves (1).
[The phase programs](../formal/FrontierResearch/TwoCoordinate/Rings.lean#L43)
are closed functions of z. Only the first m entries of the mathematical
table are used in the finite syntax.

### Separation despite the extra occurrences

Use the actual [C021](../research/claims/C021.md) list. In a comparison
of J̄(r(U,t,x)) and J̄(r(U,u,y)) with x,y literally distinct and the
first raw input unaccepted, any common reduct contains a strictly smaller
common reduct of x,y. Indeed the first nontrivial edge out of the first
raw input cannot go to a listed endpoint. Every endpoint is accepted
and acceptance is stable. Thus the first join compares the two raw
inputs directly. The second projection of their literal Church pairs
gives the smaller join. This is
[Switch.smaller](../formal/FrontierResearch/TwoCoordinate/Switch.lean#L105).
No bound is needed on either control expression.

Suppose (2) fails. Take a least-size common reduct among conflicting
comparisons B s and B′ s′, allowing the stream arguments to be any
convertible representatives of the indicated streams. A pending head
calculation, before one or both contractions, retains a reduct of its
stream as the last argument. Two pending terms at the same reduct would
give equal streams. A pending application cannot coincide with a reduct
of the exposed pair, which has a binder. Thus both exposed pairs reduce
to this same common reduct. These alternatives follow by weak head
factorization, including reductions under the pending binders.

Read the second components of the pairs. The earlier states B(R s)
and B′(R s′) are literally distinct since R s and R s′ are inequivalent.
The first earlier state's projection is not fixed by F, so the first raw
input cannot be accepted. Apply the preceding smaller-join result.
The tails still have conflicting phases or parameters, giving a smaller
comparison of the original kind. This contradicts minimality.
[Cells.disjoint](../formal/FrontierResearch/TwoCoordinate/Cells.lean#L86)
performs the descent. Reading one protected occurrence suffices even if
the control computes with many copies of the builder.

The normal tags of [C001](../research/claims/C001.md) as parameters now
give countably many solutions. The tests at i = j recover the parameter.
Those with i ≠ j show that the sets of states in two different solutions
from this family are disjoint. This finishes the count.

## 5. Shifts, words and finite systems

For the shift of §1 with C = U, an m-return has successive states
⟨Xᵢ₋₁,Xᵢ⟩ with Xᵢ = U Xᵢ₋₂ Xᵢ₋₁. Conversely any such cyclic list
gives an m-return by starting at ⟨Xₘ₋₁,X₀⟩. For m ≥ 2 take **the same** control T = λl.L(R l) at every phase
in (1). Then T applied to the cyclic list returns Xᵢ₋₂. One application
of the fixed unary shift sends ⟨Xᵢ₋₂,Xᵢ₋₁⟩ to ⟨Xᵢ₋₁,Xᵢ⟩ by (1).
There is no phase argument to the shift. For m = 1 read the only entry. Consequently the shift has a cycle of least length m > 1 iff F
has a nonfixed point returning in m steps. If so, the disjoint sets of
states in §4 give disjoint proper cycles of this full length. Otherwise
its mth power fixes exactly its fixed classes. The
[two-cycle theorem](../formal/FrontierResearch/TwoCoordinate/Shift.lean#L112)
and the example with F swapping the components of a pair are in Lean.
The general shift deduction here is ordinary.

In particular every attainable count occurs for a shift whose every
positive power either has the same fixed set or has infinitely many
fixed classes. The constant case gives one fixed class and no proper
cycle. The identity gives infinitely many fixed classes and no proper
cycle. Swapping a pair gives all even proper lengths and no odd proper
length, since every periodic input to the swap is a pair.

One can also prescribe a finite word of controls by using constant
programs. Or use the same program on the previous input at every step.
In either case §2 counts fixed points of the composition, by taking the
initial state and recovering the other entries in order. The first map
applied corresponds to the update of X₁, with the final step giving X₀.
If there are no moving projected returns at the length of the word, all
the controls give exactly the same fixed set.

### A finite graph with arbitrary extra arguments

There is an ordinary extension of the [A010 count](../research/approaches/A010.md).
Take n ≥ 1 states, choose one index σ(i) per state and impose

    Xᵢ = U (Pᵢ X₁ … Xₙ) X_{σ(i)}.                                     (4)

Each Pᵢ is closed and can use the whole vector in any way. Write c for the number of directed cycles of
i ↦ σ(i), including loops. The count is

* |S(F)|ᶜ if for each length m occurring among the cycles of σ and
  every closed A, Fᵐ A = A implies F A = A,
* ℵ₀ otherwise.

In the first case project each cycle separately. Every state on it is
the same fixed copy. Going back along the arrows, every other state
has to equal the copy reached along its path. Indeed U t fixes every
such copy for **all** t. Independent choices of one fixed class per
cycle always satisfy every equation and can be recovered on that cycle.

In the second case pick one cycle admitting a moving return and order
it as in (1). Choose a fixed A of F by self-application, as in
[C001](../research/claims/C001.md). Put j(A) on every component
missing that cycle.
For a tuple v of proposed values on the chosen cycle, take a simultaneous
fixed point of the other equations in its component with v as parameters.
Concretely use one Church tuple of the other unknowns, build a tuple of
their right sides from the projections and v, then apply a fixed point
combinator under the abstractions over v. If there are no other unknowns
there is nothing to supply. Substitute the resulting closed functions of v
in each control on the chosen cycle. This gives legitimate control
programs for (1) since its cyclic list is just a reordering of v. Each
solution extends by construction and distinct cycle tuples give distinct
full tuples. This proves the second case without assuming uniqueness of
any of the auxiliary choices. A single closed map outputting the n-tuple
of right sides on projected inputs has precisely these fixed classes.

### Normal inputs at every fixed point, with no list of those points

There is another ordinary application of cancellation. In
[C011](../research/claims/C011.md) a finite list specifies where one
extra normal input should go. Here the number of incoming classes will
be infinite at **every** fixed point. The operation is uniform in F.
It also has the same test for moving returns as §2.

Take the closed evaluator E from
[Anchors](../formal/FrontierResearch/Anchors.lean#L11). For each closed
b a closed normal code Q satisfies E Q = b. Use fresh d and put

    r(X) = (L X) E,       s(b) = ⟨λd.b,I⟩,
    H X = s(U X (r(X))).

Thus r(s(b)) = b. The fixed classes of H are exactly s(j(A)) with F A = A.
Indeed a fixed X must equal s(b) with b = r(X) and U X b = b. Conversely
U t fixes j(A) at every control t. By cancellation, for X ≠ Y,

    H X = H Y    iff    r(X) = r(Y) = j(A) for some F-fixed A.

In particular the only outputs with multiple incoming classes are fixed.
The whole inverse image of s(j(A)) is the fiber r(X) = j(A), since
U X j(A) = j(A) and U X is injective. In this fiber choose Q for j(A).
Every ⟨λd.d Q,eᵢ⟩ with i ≥ 1 and eᵢ the ith normal tag of C001 is a
normal input. These classes differ by the second projection, and all
are outside the image of H since eᵢ ≠ I. In fact the only point of
this fiber in the image of H is the fixed point itself, by r(s(b)) = b.

An m-return of H runs entirely on points s(b). On them the transitions
are b ↦ U (s(b)) b. This is (1) with a control using only the previous
entry. Hence a moving m-return of F gives infinitely many disjoint
cycles of exact length m for H. In its absence Hᵐ fixes only the
original fixed classes. This conclusion concerns the constructed H.
It makes no claim of a bijection on proper cycles with F.

## 6. Two tests outside this family

These are ordinary arguments. Write D x = C x x for a general closed C.
They concern the opening question of §1, independently of the lift.

### Erasing one free variable

Suppose Dᵈ x = W for a **free** x and a closed W. Then the shift has
exactly one periodic class. Use the map on two entries

    (a,b) ↦ (C a b,C b a).

After d steps on two free names, identifying the names gives Dᵈ x in
each position. Take a common reduct R of Dᵈ x and W. It is closed
because W is closed. The reduction from Dᵈ x to R lifts along the identification of free names. Renaming cannot
turn a variable into a binder or create a redex, and it commutes with
substitution at every contraction. A closed target has no occurrence to
rename, so the same target works before identification. This proves the
claim for two-returns.

For the full assertion take any m-return of the shift. Its entries satisfy
Xᵢ = C Xᵢ₋₂ Xᵢ₋₁. Update all m entries by these right sides at once.
The tuple is fixed by the update. Iterating d times from m fresh variables
and identifying all of them gives Dᵈ x in every position. Lift the same
reduction, then substitute the tuple. Every entry equals R up to β. Take a fixed point q of D by
self-application. Then q = Dᵈ q = R by substitution, so D R = R.
The unique periodic class is that of ⟨R,R⟩.

### A diagonal list and a weaker choice test

Use instead the literal [C021](../research/claims/C021.md) classifier
J listing the pairs ⟨z,z⟩ for all closed z, up to β, and linking them
to ⟨I,I⟩ up to β. Here are explicit parameters, using the same data
programs as [Block.menu](../formal/FrontierResearch/JointImages/Block.lean).
Start with the encoded empty word. Use a realizer of nextWord for s.
Let V first apply a realizer of decode and then Interpret.read. At
the kth index this gives the interpretation of decode(word k), by
induction using the two realizers and
[readSound](../formal/FrontierResearch/Interpret.lean#L89).
Every closed term is reached up to β by
[EnumData.covers](../formal/FrontierResearch/EnumData.lean#L202) and
[Interpret.covers](../formal/FrontierResearch/Interpret.lean#L69).
Take E = λt.⟨V t,V t⟩ and take d constantly an index at which V
returns I. Thus both ends of every printed link are diagonal and
every diagonal is linked to the specified one. Set C a b = J ⟨a,b⟩
and k = C I I. Then C a b = k iff a = b.
Off the diagonal the two inputs are recovered **as classes** by the
kernel statement, with no claim of a closed inverse. The shift has
exactly one stationary class ⟨k,k⟩. This time the diagonal equation
is only known on closed inputs.

One proposed way to get a proper two-cycle cannot work. Suppose a closed
V satisfies V x = C (V x) x for every closed x. Any fixed point y of V
satisfies y = C y y = k. By existence V k = k. This uses only the
constant diagonal law. In particular the desired test V k ≠ k is
incompatible with choosing a solution in every row.

Here is a weaker test. For the literal diagonal list assume just

    V k ≠ k,    and    x = C x (V x)  implies  V x = C (V x) x           (5)

for all closed x. Then the shift has **infinitely many** disjoint
proper two-cycles. Indeed no solution of x = C x (V x) has x = V x,
since then x = k. Use the tagged self-applications of
[Shorten](../formal/FrontierResearch/Shorten.lean) for the literal
template x ↦ J̄(⟨x,V x⟩). Each solution xᵢ so constructed is unlisted
in the precise sense that ⟨xᵢ,V xᵢ⟩ cannot meet a printed endpoint.
Here are the bounds for the conditional conclusion. Write
pᵢ = ⟨xᵢ,V xᵢ⟩. For i ≠ j choose a least-node common reduct M of xᵢ
and xⱼ, if one exists. The two pending states in Shorten.casesState
end in the rigid tags, and every exposed output has an outer binder.
By Shorten.both, J̄(pᵢ) and J̄(pⱼ) both reduce to this very M. The raw
pᵢ and pⱼ are syntactically distinct because the literal xᵢ and xⱼ
have different last arguments. Neither pᵢ nor any of its equivalents
is a link endpoint. On the C021 path, the first edge away from pᵢ
therefore gives a common reduct N of pᵢ and pⱼ with |N| < |M|.

Every reduct of λs.s xᵢ (V xᵢ) has the same outer binder and the same
two applications headed by the variable s. Thus N = λs.s r t with
xᵢ →* r and xⱼ →* r, up to lifting closed terms through the binder.
The lift does not change the node count. Hence |r| < |N| < |M|,
contradicting minimality. This is exactly the projection used by
[boxSmaller](../formal/FrontierResearch/TwoClasses/Return.lean#L120)
and the restricted test of [C019](../research/claims/C019.md).
Now (5) gives solutions in both orders. Each unordered pair contains
at most two of the distinct xᵢ, proving infinitude.

Separately, drop (5) and take V constantly y with y ≠ k. Every
solution of the forward equation x = C x y has x ≠ y, since x = y
would force y = k. The same descent on the tagged solutions now gives
infinitely many distinct solutions to that forward equation alone.
At most one of them can satisfy y = C y x by the kernel off the
diagonal. Thus this constant V cannot meet (5).

This does not establish (5). In a direct attempt to distinguish two
mutually recursive solutions a,b, a first comparison of their pair
with a printed diagonal can give two different reducts of the same z.
Joining those two paths need not respect the original size bound. See
[the size test in A027](../research/approaches/A027.md#4-what-happens-at-an-upward-turn).
The argument of §4 works precisely because a moving projection excludes
the printed endpoint before any such join is required. Can the literal
diagonal list admit a proper two-cycle while evading (5)? No finite
count above one, or exclusion for all closed operators, follows here.
