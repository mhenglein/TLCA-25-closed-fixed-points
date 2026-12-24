# When two advances are charged to the same contraction

24 December 2026. #150. Pure finite untyped beta, base 77091bf. Continue
the [horizontal paths](idle-spans.md) with arbitrary copying, meetings,
and arbitrarily many ordinary steps in a parallel round.

## Question and proposed route

In a comparison exposing a clock and a protected next input, how many
**different** earlier contractions must account for the steps of the
clock over a whole interval of returns? The one-sided supply inequality
allows very sparse returns. Try retaining the converse on a whole
interval by pricing the opposite path. If a redex has enough previous
direct suppliers, an opposite path cannot coincide with that redex.
So two payments by the same earlier event should have the same recent
sequence of result and operand transmissions, provided enough earlier
payments are available. Test this first against duplication and erased
copies. For a useful instance make a literal clock with bounded powers
in that binary sequence. Look for an effective bound on every interval
at bounded width, then test how width can grow.

The intended use is to charge time on an incoming path without assuming
that all earlier returns have the same spelling. A conclusion about
one repeated proof still needs both arbitrary widths and passage to
different proofs, followed by coverage of all unwanted solutions. A
bound needed for a particular choice of clock is not a classification
of fixed points. Use temporary Lean for the high-rank comparison and
the word test. Keep calculations about beta paths separate from them.

## The bound

Use the [strip](crossing-exposures.md#setting-and-test) with the actual
terms and paths

    a : X →* E[U],                   b : X →* U.

The exterior is the clock in §2 below, starting at its initial state
or any later stop. Use its inert update and a closed payload in the
indicated slot. One may surround the clock with a fixed rigid wrapper.
The reduction property we use is that an outer step keeps the inner
program whole, once, apart from possible wrapping of its root. No
such step inspects or substitutes into the inner program. A step
elsewhere cannot deliver a mark to a head binder in this clock. For
the concrete exteriors this last fact follows since the whole clock
always stays an application, never a binder to which a mark on the
whole clock could pass.

Index cuts from zero. The first is a₀=a, b₀=b. At the ith cut take

    aᵢ : Xᵢ →* Eᵢ[Xᵢ₊₁]            bᵢ : Xᵢ →* Xᵢ₊₁
    aᵢ₊₁ = aᵢ / bᵢ                  bᵢ₊₁ = (bᵢ / aᵢ)|slot.

The slash projects by ordinary beta residuals after taking the path
on its right. The outside part of bᵢ / aᵢ takes Eᵢ to Eᵢ₊₁. Count its
head steps as advances at i. Represent paths by lists of parallel rounds
with their selected redex occurrences. Project by parallel squares with
residual selections, retaining all copies. In particular do not replace
the path by a cheaper conversion
to the same end. Let A,B ≥ 1 bound parallel rounds on a,b respectively.
Each residual path still obeys its own bound. Write lᵢ for the number
of selected redexes in bᵢ, counted with their rounds and sites. This
is the **ordinary** size when each round is taken inside first. These
numbers need not be bounded.

Put T=A+4B. In **any** interval of cuts with h advances,

    sum of lᵢ in the interval  ≥  Σ_{s=0,…,h−1} max(1, floor((s−37)/T)).     (1)

This is quadratic in the number of advances, including on an interval
begun after an arbitrary wait. For example, on any n consecutive cuts
of total size at most C n,

    h ≤ 38 + 2T + √(4TCn).                                                (2)

Thus positive average progress on arbitrarily long intervals requires
unbounded **average** size. This excludes every uniformly bounded width
even if there are many immortal sequences of copies, unbounded terms
and arbitrarily late coincidences. It is not a bound on total progress.

## 1. The high-rank converse

Number all events (individual contractions) of a finite path Q in order,
starting at zero. Use the two direct marks at a step e of
[Idle spans](idle-spans.md#projecting-a-supply-backwards), now separately.
Put R at its result root, A' at each inserted root. Transport marks
by union at later substitutions. A mark on the whole application goes
to the result root, a mark at a substituted occurrence to its replacement
root, **no** mark on the contracted binder goes anywhere. Other nodes
keep their marks, with copying and erasure. Write e → f if f consumes
a binder bearing either mark of e. Also test R alone.

Use ranks r(e) on the binder at contraction, initialized to zero on all
nodes and updated as in [Closed sources](closed-sources.md#marking-after-preparation).
A rank k binder gives at least k+1 to the result and all inserted roots.
Keep old application and occurrence ranks there by maximum. Hence

    e → f   implies   r(e) < r(f).

Project Q over a path of at most c parallel rounds, with a choice of one
regular head computation in the result, separated from all other work
as above. For each of its steps record its source in Q. The sources are
strictly increasing. Process steps of Q in order. Even the projection
of an individual step through the entire other arm takes at most one
parallel round, hence covers at most one head step of the chosen clock.
Every next head redex is newly made by its predecessor.

**Claim.** For a chosen step with source f, every direct mark from a
chosen earlier step already held between the corresponding sources.
Conversely if r(e) ≥ c and e gives either specified mark at f, a chosen
earlier step with source e supplies that mark at the chosen step.

For the converse follow just the mark of e. A redex retains its binder
rank on every residual. Each step on the opposite path started with
rank strictly below c, and every copy of e starts with rank at least c.
They cannot coincide at a redex in the projection. To see the strict
bound on the opposite path, do each parallel round inside first. At the
start of round j from zero all ranks are at most j. The operator binder
of an old redex is unchanged by the selected inner steps. Thus ranks
after the round are at most j+1.

In a strict overlap, the square with the one marked contraction commutes
including all those marks, also when the argument is copied or erased.
For an inner contraction in the body use substitution through the
contraction. An operand step puts the mark in each surviving copy. An
outer contraction's mark on a result or inserted root persists there
through later root work. This is the [bit calculation](crossing-exposures.md#focused-check)
with the two output bits set independently. In a coincidence of **other**
steps both rules on that redex agree, introducing no new bit. Therefore
a mark on the binder at f is on every surviving residual binder of f
at its contraction. The only possible sources on the other route to
this binder are copies of e in the projected Q. In particular erasing
all of them would be impossible. No mark delivered from a different
clock or from the payload can reach this binder. So one projected
copy must be among the chosen head steps. In the reverse direction
even a coincidence of e can only remove its contribution on projection.
This proves the claim without any global separation assumption.

For precision on order, index Q by rounds, and within each by a
fixed inside-first order. Give each selected redex a distinct identifier.
An elementary parallel square takes the residual selections, keeping
identifiers. The two developments of the union agree by the labelled
substitution rule. For one selected identifier, supplying the mark
only on the Q side can lose a contribution only on a coincidence.
At a strict overlap it makes no difference whether an inner step is
taken before a duplicating step or in its surviving copies afterwards,
provided **all** copies of that identifier supply the mark. An old
selected binder retains its label up to contraction. This can also
be seen by induction on the term for two subsets of its redexes,
doing the root last if selected. An inner projection in the operand
is copied at each substitution, an inner projection in the body
uses the substituted body, and selecting the root on both sides
discharges it on both. Thus the bit and rank statements iterate
across the whole rectangle. No disjointness of residual copies
in later terms is assumed. The selected clock steps lie in strictly
increasing **rounds**. If two proposed source events of one such
step belonged to the same round, its unique head occurrence would
have two different identifiers, impossible. Independent choices of
order inside the rounds cannot affect the comparison.

**Two computations.** Suppose two projections of Q, each costing at
most c on the opposite arm, have chosen steps with the *same* source f.
The two clocks can be at different phases. Suppose in each projection
at least c+m earlier steps of its selected head sequence occurred.
Then the preceding m transitions have the **same binary word** in
the two computations. The bit at a transition says whether the step
gave R to the binder consumed at the very next step.

Indeed the source of the jth step (from zero) has rank at least j by
the successive direct supplies. Each immediate predecessor therefore
has a source of rank at least c when m>0. Its source is the **last**
source of rank at least c giving either mark at f in Q. An even later
one would also project between this predecessor and the chosen step,
by the claim. So both predecessors have the same source. Their R bits
agree by the claim applied to R alone and uniqueness of the chosen
copy of a single source. Iterate this argument m times.

## 2. A clock with a binary record

Here is a clock chosen so long equal fragments must be far apart.
It takes a constant number of head steps per letter even while
building longer lists. No data are read out of a Church numeral in a
single contraction. Its purpose here is to test the strip. Its
inert payload alone does not implement a classifier.

Use booleans 0=λx y.x, 1=λx y.y, I=λx.x, with b,p ranging over
these bits. Write ⊕ for addition modulo two on the **indices** in
the following finite templates. Use fresh binders and literal insertion.

    Z = λe c.e                     W_b(t) = λe c.c b t
    N(w) = λa.a w
    P_{b,p}(T) = W_{b⊕p}(W_{1⊕b⊕p}(T))
    G[b,p] = λi₁…i_b t T w d.d d (P_{b,p}(T)) p t (N(w)) d
    L[p] = λT w d.d d Z (1⊕p) T (N(w)) d
    J[b] = λt q.q G[b,0] G[b,1] I^b t
    B' = λq.q J[0] J[1]            E' = λq.q L[0] L[1]
    D = λd T p r.r E' B' p T
    M(T,p,r,w) = D D T p r w D

Here I^b means b successive arguments, with b unused binders in G.
D's first binder is unused too. The initial state is
M(Z,0,W_1(Z),w). At a nonempty list the weak head computation is

    M(T,p,W_b(t),w)
      →⁴ W_b(t) E' B' p T w D
      →² B' b t p T w D
      → b J[0] J[1] t p T w D
      →² J[b] t p T w D
      →² p G[b,0] G[b,1] I^b t T w D
      →² G[b,p] I^b t T w D
      →^(4+b) M(P_{b,p}(T),p,t,N(w)).

At Z use

    M(T,p,Z,w)
      →⁴ Z E' B' p T w D
      →² E' p T w D
      → p L[0] L[1] T w D
      →² L[p] T w D
      →³ M(Z,1⊕p,T,N(w)).

Each pending abstraction until its last supply has either a bound
head or the already selected normal program as body, apart from
the passive w. At the final supply to G or L its body has head d,
and the argument D is still on the outside. In particular syntactic
work under binders cannot start the next control early. The lists,
booleans and programs are normal. There is one redex outside the
payload at each stop and no substitution or inspection inside the
payload, including inside the newly formed N. The updates add no
other redex. The enclosing term is always an application. Every
finite reduct therefore reads off a unique number of head steps
along its path, with independent reductions in the hole.

For the transition to the next head step, put 1 when the result
root gave the next consumed binder its mark R. Otherwise put 0.
A returned abstraction gives 1, including a Boolean returning its
second argument. When an inserted head starts a nonempty spine it
is its insertion mark that reaches the next binder, giving 0.
In every case at least one of the two marks reaches that binder.
In the orders just displayed the words are

    digit b    1110  10  0  11  10  11  1^(3+b) 0
    empty      1110  11  0  11  110.

Thus the only markers 0 1^(5+b) 0 identify individual digits b,
at the last zero. Each marker can be read from eight positions
ending there. The first is within 18 and successive gaps are at
most 30, since there cannot be consecutive empty transitions. In
particular every 30 positions include a marker.

### No long repeated fragment close to its first occurrence

Write μ(0)=01, μ(1)=10. In round n starting at zero we read μⁿ(1).
Indeed reversal of this word gives the same word for even n and
its bit complement for odd n, by induction. Prepending the two
digits in P_{b,p} uses the reverse order of the **groups** and
compensates by p=n mod 2. So the next list is μⁿ⁺¹(1). The successive
digits are exactly the Thue-Morse word from index 1. For the word u
starting at 0, u(0)=0, u(2i)=u(i), u(2i+1)=1−u(i). This follows by
splitting μⁿ⁺¹(0) into μⁿ(0) and μⁿ(1).

No three consecutive copies of a nonempty word occur in u. For
a least possible period d of such a cube, if even, retain just
positions with even absolute index, obtaining a shorter cube.
If odd, every adjacent pair from the start up through the first
letter of the second copy must alternate. Either the pair or its
translate by d starts at an even index, hence differs, and the two
pairs agree. This contradicts equal letters at distance d.

Consequently two factors of the head bits beginning g>0 positions
apart cannot agree for

    2g + 37 positions.                                                  (3)

Otherwise all the marker tests agree at distance g for 2g+30
consecutive positions, after dropping seven. Count the markers in
the first g of those positions. If zero, periodicity leaves no
marker in the first 30. If positive, their digits are repeated three
times, since the tests in the first 2g positions agree with the
next ones at distance g. Both are impossible. This argument works
on any suffix of the literal schedule.

## 3. Counting distinct sources

Write H(j) for the advances strictly before cut j. At most B occur
at a cut. Fix a cut k. For each d≥1 project the *same* horizontal path

    Q = b₀ ; b₁ ; … ; bₖ

across d successive nested exposures a₀,…,a_{d−1}, continuing in the
protected slot. This costs at most dA on the opposite arm. Read only
the last exterior. It starts at H(d−1), and the last part from bₖ
gives exactly the advances at cut k+d−1. Indeed passing the first
exposure gives the horizontal path b₁ ; … ; bₖ₊₁ on the slot, by
the strip squares. Subsequent exposures act inside that slot only.
Iterate. This proves the assertion including the site in Q of each
individual payment.

Fix w ≥ 1 and suppose

    H(k) ≥ (A+3B)w + 37.                                                (4)

Every advance in the w cuts beginning at k has its own different
source in bₖ. Within one projection this follows from strictly
increasing source rounds. Otherwise take two such advances g>0
head steps apart, g ≤ Bw. Use the projections corresponding to
their respective cuts. Their opposite costs are at most Aw. In
each reading we have at least

    H(k) − H(w−1) ≥ Aw + 2Bw + 37

earlier clock steps from that reading. A common source would give
the same 2g+37 bits before both advances by §1, contradicting (3).

For the interval in (1), begin counting advances afresh at zero.
Charge the advance with local index s occurring at cut j once to
each cut

    k = j+1−d        for  1 ≤ d ≤ max(1, floor((s−37)/T)).

These cuts lie in the interval since s is smaller than B times
the number of elapsed cuts including j. At any such k take the
largest d used there, say w. When w=1 the assigned events already
have distinct sources. When w>1 an advance at k+w−1 has local index
at least Tw+37. At most Bw advances occurred from k through that
advance, so (4) holds. We can assign all these charges to different
sites of bₖ. Summing proves (1).

To obtain (2), each summand is at least
max(0,(s−37−T)/T). Summing the arithmetic progression gives a lower
bound of (h−38−T)²/(2T) for h≥38+T, which implies (2).

## 4. Checks, scope and remaining test

* Lean 4.33.1 from formal/ at the base, by lake env lean --stdin with
  external WindowRanks.lean, SHA-256
  `a742a16e7cde5d80a1d4e1fe9b00ad8596b8ef091712233d056f418ac3ab4e35`.
  WindowRanks.high and WindowRanks.compare check the source-rank
  lower bound, choice of the latest supplier and induction on all
  m bits for two projections. They assume the source order, supply
  and rank properties and the exact high-rank converse. The beta
  justification above is an ordinary proof.
* Same command with WindowWords.lean, SHA-256
  `0472a108199e2b597c35d2aa07ebcadd6b3fbeff4b759fa309bf262c21545811`.
  WindowWords.cube and WindowWords.distinct check cube avoidance and
  the marker-count implication for any numbering with unit increments,
  a marker in every 30 positions, and those binary recurrences.
  No particular coding of applications or words is assumed. The four
  axiom reports together use propext, Classical.choice and Quot.sound.
* Python 3.12.5, `python3.12 experiments/resolution/supply_windows.py`.
  The [script](../../experiments/resolution/supply_windows.py) looks
  for redexes on the actual finite syntax including subterms under
  binders. On a free payload it checks uniqueness, retention and (3)
  for a prefix of 2295 head steps, 127 markers and 64 ones. It tests
  every gap that fits in that prefix. No random samples. This is a
  finite implementation test, not evidence about the length of an
  unbounded strip.

The calculation rules out sustained positive speed with bounded
average ordinary size. It does not rule out very slow advances or
unbounded copying in bᵢ. Even the theorem for arbitrary widths prices
ordinary work, whereas a single parallel step can do many disjoint
contractions. The next question is whether changing the location of
the **same** payment to different nested exteriors can use all of
these copies, particularly when each exposure retains only one slot.
No claim of a finite count above one follows.
