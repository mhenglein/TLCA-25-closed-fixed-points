# No recognizer for the tagged targets, in any proof order

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7925980875) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7925994558) · [Controls](../experiments/route-c/priority.py)

**The promise in [the previous note](route-c-promise.md) cannot be
solved.** For every proposed partial algorithm and every computable
exhaustive proof order we can compute a total printer on which it errs.
There is even a computable upper bound on the number of grants for
that printer. It need not bound the time of the last grant.

The mistake was proposing several targets from one closed program
that returns fixed points on all inputs. The previous implication
is valid but its premise is false. This obstruction is independent
of the answer to [TLCA 25](../research/problem.md).

## One extra point with a proof before any classification

Write W(t) = V V t with V = λr t.H(r r t) as before. Use the fixed
syntax of F = λx.H(x) throughout, including inside the printer.
Assume k ≥ 2 and Pᵢ = W(eᵢ) for i < k.

Make a closed tag u that waits for a β proof W(u) = Pᵢ for any i < k.
On the first proof, with deterministic tie breaking, return e₁ if
i = 0 and e₀ otherwise. Use the
[diagonal totalizer](../research/approaches/A019.md#a-general-waiting-argument).
For a proposed machine index compute the text of its totalizing term,
search with that text in W and use the program recursion theorem.
Termination of the machine implies the specified β value of u.
No behavior on divergence is required.

**If the targets are distinct then W(u) equals none of them.**
A proof would trigger a return identifying two targets by congruence.
Yet W(u) always has an immediate proof of fixedness by two head
steps, neither of which inspects u. Compute a code n for this proof
in the chosen order. An effective enumeration of all written proofs
suffices, by searching for this very proof. All this is uniform in
the installed program and requires no inequality decisions.

The same argument avoids any finite list of pairwise distinct values
containing P₀ and P₁, even if the others are not values of W. Thus
two distinct tagged outputs alone already force infinitely many
classes. The argument works for any closed family returning fixed
points on all closed inputs, by enumerating a fixedness proof if
necessary.

## A finite bound on the erroneous run

Use the [previous machine](route-c-promise.md#proof-of-sufficiency)
with one modification. Compute n internally from its own installed
syntax and never process a code above n. Every physical stage still
simulates a bounded number of steps. There are at most n+1 grants.
Only finite traces, including traces involving future numerals of the
same program, are needed to check the individual proof codes.

* If any targets coincide, at least one grant occurred by the
  empty-list result. At the last grant the algorithm accepted B.
  Each preceding classification was proved, and that final grant
  itself gives x = S by realization.
* If the targets are distinct the run cannot finish processing
  through n. Every completed assignment, including one obtained
  after a grant, would put its value among the targets. This fails
  at n at the latest. Thus there is a permanent wait in a race,
  since proof validation is finite and post-grant proofs exist.
  At that query A holds and the algorithm never accepts.

In particular the bound is on the challenge index as well as the
number of grants. It does not compute which race is wrong. The
printer meets the finite-grant, injectivity and infinite-count
requirements in both cases. This uses the old construction only
on the bounded prefix. No conjecture about finite counts is needed.

## Why waiting for a separate halting signal was not enough

With no earlier proofs to account for, choose a tag returning e₁
if a given computation halts and having no binder reduct otherwise.
Grant that tagged answer once on halting, so P₁ = S. Without
halting all ends are Ω. The waiting answer is then outside the
targets by the same C019/C020 descent, since its trailing argument
cannot meet a normal tag before the binder. This test assumes an
order putting that challenge first. The self-referential tag above
removes this assumption and makes every proposed recognizer fail.

The finite script checks the two head steps on several tags, both
return branches and order controls. The self-reference and descent
are ordinary arguments. The [replacement](route-c-wheels.md) assigns the entire tagged
family a single target.
