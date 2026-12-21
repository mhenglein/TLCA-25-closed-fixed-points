# A single history assignment blocks both returns at every power

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7914424730) · [Problem](../research/problem.md) · [Finite controls](../experiments/route-c/rootgain.py)

**Ordinary argument in λβ.** For the injective presentation H below,
one simultaneous assignment to a suffices at every d ≥ 1. No need to
protect a list of failed tests, separate all periodic points or bound
the number of solutions. On a second presentation we characterize
success given the other assignment for a suitable pair in **every**
finite nontrivial fixed set. Neither result decides whether a finite
count above one exists.

## The test

Use the [periodic print construction](route-c-rooted.md#three-closed-tests)
H x = ⟨F(π₁ x), J x⟩ for arbitrary closed F. Its prints are all periodic
under H. It is injective and projection preserves the whole periodic
action bijectively. Take b the literal seed at any closed normal tag and
a ≠ b another H-fixed class. Equality means β. Suppose a closed L satisfies

    L(b,z) = Hᵈ z  at free z,       L(a,b) = a,        d ≥ 1.          (1)

Let H pᵢ₊₁ = pᵢ at every index. Let Γ be an applicative congruence on
closed β-classes identifying all pᵢ with a but keeping a,b distinct.
No effectiveness condition on the history or Γ is needed. Put

    f(x) = 1 if x is H-periodic in β and x Γ b, and 0 otherwise.

Then at any i, writing p = pᵢ,

    L(p,y) = Hᵈ w    implies    f(y) = 1 and f(w) = 0.                 (2)

In particular neither L(p,a) nor L(a,r) for **any** r = L(p,r)
belongs to im Hᵈ. Indeed f(a) = 0. For the other claim apply (2) to
the constant a history with Γ equal to β. This forces r = b, so
L(p,b) = b = Hᵈ b, contradicting (2) on the original history.
Injectivity excludes even eventual periodicity of either output.

For [tests (65) and (66)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/671e65a32937c37d4178fb4e53ba92e0bc41e52e/notes/universal-dec20.md#191-just-two-equalities)
take G = L b and r = Θ(L p). The remaining output L(a,Θ G)
is a if Θ G = b and otherwise misses im Hᵈ by the same constant
history test. Thus even a successful middle test leaves both others
out at the **same entry**.

## Count only the periodic children identified with b

First f(H x) = f(x). The forward implication from f(x) = 1 uses
congruence and H b = b. If f(H x) = 1 with period r > 0, cancellation
gives Hʳ x = x. Apply H^(r−1) to H x Γ b to obtain x Γ b.

Use the [open display and seed replacement](route-c-transmission.md#the-free-input-survives-a-change-of-the-other-argument)
and the [one-level forest score](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/cross-readings.md#2-reading-a-finite-forest).
The latter uses only equality of the two prints in each row, which
holds here. Join the open equation in (1). Complete the d successive
right forests down the original child to z. At each level all other
children are closed and independent of z. Replay the marked seed
in the first argument with the constant a history and with the tail
starting at pᵢ. A mark of generation j uses the corresponding entry
at i+j. Its unfolding is valid by the history equation. The closed
marked applications cannot cover the required binders, normal
generators or spines containing the local receiver free. Hence the
two displays have the same forest shapes, offsets and selected path.
Install b at z in the first, y in the second. The roots are a and
Hᵈ w. Corresponding siblings off the path are Γ-equivalent, since
they differ only in those history fillings.

For clarity, the selected occurrence need **not** stay the predecessor.
At any displayed node equal in β to H t, write Uᵢ for the child payloads
and Vⱼ for the prints subtracted at its offsets. These are closed after
filling. On the literal H t the one-level score is [t]. Thus on this
display the score theorem gives

    ∑ᵢ [Uᵢ] − ∑ⱼ [Vⱼ] = [t].

For each closed β-class q take its coefficient in this free abelian
group. Rearrangement gives

    #{i | Uᵢ = q} = 1{t = q} + #{j | Vⱼ = q}.

This is multiset equality, with no assertion about order or origin.
It applies separately at each filled node. No open-axis condition at
a descendant is required. If a parent lies in im Hᵐ for m > 0, choose
t in im H^(m−1). **Every** child belongs to im H^(m−1) because each
print is periodic. Thus from either root one can follow the selected
occurrences for d levels, even if a print takes the selected place.
In the first display the root is periodic, so its predecessor and all
its prints are periodic. Induction gives periodicity of every child
encountered there. Summing the coefficient identity against f gives
the sum over children minus the sum over offsets equal to f(t), which
is f of the parent.

An off-path sibling cannot increase its f value. If its new value
counts, its old value is already periodic and Γ-equivalent to b.
Subtract the first identity from the second at each level. The offsets
cancel. The change at the parent is at most the change at the selected
child. Iterating gives

    0 ≤ f(w) = f(Hᵈ w) − f(a) ≤ f(y) − f(b) = f(y) − 1.

This proves (2). We never apply a forest score to a Γ-class or assume
that fixed terms identified by Γ are equal in β.

## What would make a return possible?

Switch to [fixed prints only](route-c-rooted.md#one-closed-probe-that-would-produce-new-f-solutions).
This preserves the full fixed count. Suppose the fixed set S has finite
size at least two. Choose b occurring at two different normal tags of
the same code, possible by pigeonhole. Among x in S other than b,
choose a minimizing the size of

    R(x) = {u in S other than b | some closed P fixes b and P x = u}.

For each u in R(a), composition gives R(u) ⊆ R(a). Minimality gives
equality, so some closed Q fixes b and takes u back to a. With two
classes there is just one possible a.

Suppose now that a congruence identifying all pᵢ with **b** separates
b from the other members of S. No assignment to a is assumed.
The following are equivalent.

1. For some i,L,d as in (1), either L(pᵢ,a) or L(a,r) with
   r = L(pᵢ,r) belongs to im Hᵈ.
2. Some closed C and index k satisfy C a = a and C b = C pₖ = b.
3. At one index k there are L,d as in (1) with L(pₖ,a) = a and
   L(pₖ,b) = b. Thus r = b works and L(a,r) = a.

For 1 ⇒ 2 use the indicator of actual β-equality to b. In the first
case the change at the terminal is −1 while the change at the root
is nonnegative. In the second case the constant history argument
forces r = b. Compare L(pᵢ,b) = b against L(a,b) = a. Now the terminal
change is zero and the root change is +1. Either way at least one
off-path sibling changes from a fixed value u other than b to b.
Express that sibling as P of the latest history entry pₖ used in it.
Replace each earlier entry pⱼ by H^(k−j) of that input.
This gives P a = u and P pₖ = b. At input b the original open display
is restored. Every off-path child there is a print up to β. Thus
P b is fixed by the print policy. The assignment to b
forces P b = b. Thus u belongs to R(a). Take C = Q ∘ P with Q as
above. The extracted index k may be later than i.

For 2 ⇒ 3 use the [collision axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/56a1d985df0756740835fca66ddaacda4a241881/notes/paired-inputs.md#1-keeping-the-input-free)
M(b,z) = M(z,b) = Hᵈ z and put L(t,z) = M(C t,z).
Then L(pₖ,a) = M(b,a) = a, L(pₖ,b) = M(b,b) = b and
L(a,b) = M(a,b) = a. For 3 ⇒ 1 use a = Hᵈ a. If a prescribed Θ gives Θ(L b) = b,
it also gives Θ(L pₖ) = b since the operators agree in β. Otherwise
the existential r in 3 does not certify that particular choice.

A first attempt compared whole signed sums after passing to Γ. This
would need a rule for reading arbitrary Γ-classes. The indicator
argument instead compares siblings before taking any deeper reading.

The [script](../experiments/route-c/rootgain.py) tests role exchanges,
two-cycles sharing the Γ-class of b and an aperiodic orbit through
depth nine. It also checks the choice of a on 4,165 directed graphs
with up to four vertices besides b. These are finite controls. A history
admitting both assignments cannot supply the separator in 2. The
argument gives no way to force one from finite exhaustion.
