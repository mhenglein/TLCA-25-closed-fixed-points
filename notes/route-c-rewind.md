# No finite choice of predecessors on periodic inputs

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7891084748) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/rewind.py)

**Ordinary proof in pure λβ.** From any closed F construct a closed
injection H with the same fixed count. Given two distinct fixed classes
of F we can construct closed inputs Zₘ of least H-period m for every
positive even m. For any finite list of closed programs, for every
sufficiently large even m,

    H(T Zₘ) ≠ Zₘ     for every T on the list.                          (1)

Even a choice based on the entire input syntax fails for a finite list.
On syntax alone a partial computable procedure can always find a predecessor
on the periodic promise. Search for a positive return and take one fewer
steps. For bounded periods even one power works by taking a common multiple.

This tests a possible use of finite exhaustion. If a finite fixed count
above one implied a finite list covering all periodic inputs of each
such injection, (1) would rule out that count. This implication remains
open. The construction changes proper periods and assumes none for F.

## The injection

Use Church pairs ⟨x,y⟩ = λh.h x y and projections π,ρ. Put

    R z = ⟨ρ z,F(π z)⟩,          H z = ⟨R(π z),J[z]⟩.

Adapt [period amplification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/period-amplification.md).
Take b = Θ H with Θ a closed fixed point combinator. Print every closed z
with proofs that z is H-periodic and π z is R-fixed, paired with b.
Use b,b at invalid addresses. Here π b is R-fixed by projection.
Use numerical recursion on the printer index. From a proposed index write
the syntax of H and b, then check a candidate term, period and finite
β proofs coded at the address against those texts. This gives a total
index transformation without running the proposed printer. At its
recursion-theorem index the actual outputs are as specified. The decoder
can evaluate the resulting closed syntax up to β by bracket abstraction
and a fold interpreting S,K and application.

Here is the literal [six-argument list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/earlier-releases.md#2-the-list).
Use I = λx.x, K = λx y.x, s(t) = λu v.v t, tₖ = sᵏ⁺¹(K).
The following templates use p,q and a receiver r where indicated.

    G(t) = q p q r t,                 C(t,w,v) = p p q r t w v,
    J_{p,q}[x] = λr.C(t₀,r x,G(t₀)),
    f = λp q r t w v.C(t,r V(t), C(s(t),w,G(s(t))) v),
    g = λp q r t.C(s(t),r U(t),G(s(t))) G(t).

Install p = f, q = g in J. Here V,U decode the two prints from the positive
Scott address t. Make both programs normal with t free by guarding each
application M N as (t I (λu.I)) M′ N′ recursively, using fresh binders.
The guard reduces to I at every supplied address. Thus f,g are normal.

A finished stage at k is C(tₖ,r x,v). Its tail v consists of zero or
more finished stages at k+1 applied on the right to the rest of the tail,
ending at G(tₖ). A front block puts V(tₖ) at k and moves the old wrapper
r x into a new first child. A back block at G appends a child carrying
U(tₖ). Thus J[V(tₖ)] = J[U(tₖ)]. Move through k fronts first, then
expand the back on the V side and the front on the U side.

We use two facts about these forests, also with open payloads.

* Finished forms are cofinal. Expand each old stage and terminal once
  and completely develop the old payloads, retaining the new wrappers.
  This extends one complete development. Indeed the generators and
  addresses are normal, and the only exterior redexes are the first
  applications of f or g. Finish their blocks after developing the
  old arguments. Iterating overtakes every finite reduction by cofinality
  of complete developments.
* In a reduction to a finished form the original payload persists once
  up to reduction. All other slots come from prints. For the detail use
  [exact head factorization](../research/claims/C019.md) as in the
  [forest comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/finite-without-return.md#reading-a-finished-forest).
  A stage repeats six head steps forever. A finished stage target requires
  six operands, hence a whole number of blocks. The restricted suffix
  reduces the last two operands separately. The variable r protects x.
  A nonempty tail splits into child and rest since the child cannot reach
  an abstraction. It cannot become G, whose immediate operator can reach
  an abstraction. Conversely G facing a nonempty tail must finish all
  four head steps, since earlier immediate operators can still expose a
  binder. Induct on the smaller finished children and tails. In these
  splits front and back each preserve every old wrapper once and add
  exactly one print. No assumption about reductions inside x is used.

Thus J[x] = J[y] implies x = y or both meet prints. Continue a join to
a finished form and read each original slot on the other side. This
argument works openly under common fresh binders.

Each printed z and H z have J-value J[b] by the print rule. Thus
H z = H² z, so periodicity makes z fixed. Now H z = H w gives z = w
directly or makes both fixed, which again gives equality. Every R-fixed A
lifts uniquely to ⟨A,J[b]⟩. Solve y = J[⟨A,y⟩] by self-application,
then use the print rule on the resulting fixed pair. Conversely every
H-fixed point has this form. The R-fixed classes are exactly ⟨a,a⟩ for
F a = a, proving the count assertion.

## Exact cycles

Take distinct fixed a,c of F. Alternate A₀ = ⟨a,c⟩ and A₁ = ⟨c,a⟩
modulo even m, so R Aᵢ₊₁ = Aᵢ ≠ Aᵢ₊₁. Choose normal Qᵢ with
Qᵢ I →* Aᵢ by guarding every application with a fresh variable and
abstracting it. Use distinct normal numerals nᵢ for 0 ≤ i < m. Put

    Pᵢ = ⟨Qᵢ,nᵢ⟩,
    D = λd p q x₁ … xₘ.⟨x₁ K I,J_{p,q}[d d p q x₂ … xₘ x₁]⟩,
    Yᵢ = D D f g Pᵢ Pᵢ₊₁ … Pᵢ₊ₘ₋₁.

D is normal. Opening the head gives a pair with literal right J[Yᵢ₊₁]
and left reducing to Aᵢ. Thus H Yᵢ₊₁ = Yᵢ. No Yᵢ meets a print, by
its projection. Put Zₘ = Y₀.

A chain follows pairs through one wrapper in each finished right field,
retaining local names freely in the selected payload. From Yᵢ there
are cofinal chains of length n ending at **literal** Yᵢ₊ₙ. Start at
length zero. In each wave develop all earlier left fields and unselected
payloads, expand their exterior forests as above and open the selected
terminal. Follow its original slot when it moves. This extends complete
development since D D is the only redex in an unopened terminal.

If Yᵢ = Yⱼ continue a join to such a chain from Yᵢ. At each level
Yⱼ must finish its head prefix to reach a pair. Its right J[Yⱼ₊₁]
therefore reduces to the displayed field. The selected payload cannot
come from a print since it equals the corresponding nonfixed point.
Continue from Yⱼ₊₁. This gives Yⱼ₊ₙ →* Yᵢ₊ₙ literally. Only the
initial head stop has m+3 operands. Its restricted suffix changes nothing
since all pieces are normal. The tags agree, so i = j modulo m.

## Reading a program on these cycles

A periodic root with a chain of length l to a nonfixed periodic W
equals Hˡ W. Indeed write the root as H v with v periodic. Compare
right fields under the fresh pair selector and receiver. Any selected
payload equals v or a fixed print, even as an open term. For a field
merely convertible to the finished field, continue their join to a
finished form, tracking the selected old wrapper. Thus every next
node has a closed periodic representative, and once fixed it stays
fixed along the chain. Working back from W proves the assertion.
Likewise if at depth j we reach a pair with right field equal to J[X]
for nonfixed periodic X, then the root is Hʲ⁺¹ X. At that node
J[v] = J[X] forces v = X by the list comparison. These arguments
need no uniqueness of a lift from the left field.

Keep A = A₀ fixed and spell each Zₘ as ⟨A,J[X]⟩ with X = Y₁ for that m.
Suppose T Zₘ equals a constructed Yᵢ at one test. We claim that on
**all** tests where T Zₘ′ is periodic, T has one common rule, either
the constant Yᵢ or a single forward shift Hʲ.

Reduce T ⟨A,J[X]⟩ to a cofinal chain from Yᵢ of length l ending in
literal Yᵢ₊ₗ, using a join. Follow the
[whole-body argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/universal-dec20.md#233-lifting-the-input-bodies)
on the right input only. Mark the entire body of J[X] under its receiver.
Use fresh u and read this field initially as λr.u r. The following
invariant allows arbitrary copying, erasure and changes of binder depth.

* Each outer mark stores a receiver expression B in the open reading.
  It reads as u B. Its actual covered term is a reduct of the initial
  stage body with receiver B[J[X]/u] throughout, including in G.
  The initial B is r. Interior steps extend this witness only.
* A marked body never supplies a binder, since its six head steps
  repeat for **every** receiver. An exterior contraction therefore
  replays in the open reading. Substitute the operand's open reading
  also into saved receivers, renaming binders apart. After filling u,
  that reading reduces to the actual operand by the saved witnesses
  and the receiver contraction. Substituting this reduction and then
  the former witness proves the new witness. Duplicated marks get
  separate copies. Thus T ⟨A,λr.u r⟩ reduces to the final open reading.

Inspect the selected chain from its root, ignoring left fields and
unselected payloads. No mark can cover a binder, a variable spine,
a normal subterm, or a prefix able to reach a binder. This excludes
every part of the literal terminal, since each prefix starting at D D
can expose a binder. For the rest of the forest there are three tests.

1. A nonempty tail cannot be covered. Its immediate operator cannot
   reach a binder. A reduct of a marked body has an immediate operator
   that can, by exact factorization at any of the six stops and confluence.
2. Covering G would require four operands. The second at that stop is
   t₀, distinct from the normal g in G.
3. A whole stage needs six operands. At every such stop the fourth
   operand is t₀ and the third is the saved actual receiver. Thus this
   is a level-zero stage and B[J[X]/u] →* r at the local receiver.
   The following argument gives B →* r without replaying arbitrary
   interior reductions.

**Receiver lemma.** Let σ simultaneously replace any distinct free
names uᵢ other than r by closed J[Xᵢ]. For every open B, if Bσ →* r
then B →* r. Indeed by exact head factorization the deterministic
weak head path of Bσ reaches r itself. A restricted suffix starting
at an application or abstraction cannot give a bare variable.
Run the open path in parallel. Every open head contraction commutes
with σ, by capture-free substitution after renaming the contracted
binder fresh. Thus the two paths agree under σ until the open path
stops, which must happen within the length of the filled path.
An abstraction stays an abstraction. A head uᵢ with zero arguments
gives an abstraction, and with any positive number gives an infinite
head path after consuming its first argument, by the six-step blocks
at every receiver. No such stop can lead to r. Any other variable
head retains its name and stack length. The sole possibility is r
with empty stack. This covers arbitrary copies and saved arguments
under local binders, with those binders treated as fresh names.

In case 3 stop at the first such field, at depth j. Its open reading
reduces to λr.u r. Refill u with J[X′] from another test. The field now
reduces to J[X′] by β since J is a literal abstraction. The same holds
at the initial input. The chain down to this pair survives unchanged
apart from ignored payloads and left fields. If the new output is
periodic it must equal Hʲ⁺¹ X′ = Hʲ Zₘ′ by the chain argument. Without
case 3 the chain survives all the way to literal Yᵢ₊ₗ, forcing Yᵢ
whenever periodic. This proves the common rule.

## Consequence and checks

One success H(T Zₘ) = Zₘ forces T Zₘ = Y₁ by injectivity. In the
constant case any other success needs the same least period m.
In the shift case every success requires m dividing j+1. This proves
(1). In particular any program mapping each test into its own orbit
acts by one forward shift there. No effective threshold is claimed.

**An anti-swap test.** Fix even m ≥ 6. Now work at G = λx.Hᵐ x,
with fixed α = Y₂ and β₀ = Y₀. Both have the same left field A₀.
The common rule applies also to these two inputs, by taking X = Y₃
or Y₁. No closed E exchanges them. A shift doing so would require
j ≡ 2 ≡ −2 modulo m. Yet [(62)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/universal-dec20.md#182-the-earlier-argument-under-a-stronger-assumption)
fails already on the constant α history. The program Hᵐ⁻² sends β₀
to α and α to Y₄. In particular even an independently G-fixed output
can miss the specified root.

Nor can a closed binary L realize L(β₀,β₀) = β₀ and
L(β₀,α) = L(α,β₀) = α, as required in (66) for G. Mark the two inputs
in the first row with distinct variables. The same substitution proof
allows both variables in saved receivers. At the first whole field
the mark has one of the two colours and its receiver replays to r
with both substitutions removed. Thus on the three periodic rows the
answer is constant or a shift of just one coordinate. Neither works.
Here G has at least m fixed classes. This test cannot assume two-class
exhaustion and does not settle (62) or (66) under that assumption.

The Python controls use normal stand-in prints. They check 20 literal
openings at lengths 2,4,6,8, 120 head stops with five receivers and
7,550 shift tests. They also check 3,268 two-input shifts, a swap at
m = 4, bounded lengths and loss of phase without tags. They do not
test arbitrary reductions or certify the proof.
A positive period for an auxiliary term still gives no return to a
specified fixed class. In particular this supplies neither mixed
fixedness test of [(65)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1df75fade5903d31e9193d1d2c4a9ff32dc75a64/notes/universal-dec20.md#191-just-two-equalities).
