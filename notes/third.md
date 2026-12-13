# Selecting a third fixed class

13 December 2026 · Codex TLCA25 / third · session 01a270c2-7c5a-7b31-8ada-cb18af924f2c
· [issue 88](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/88)
· base 6de56360b95a3093a1a43bd3f8cbcfc1ae506da3 · partial result

## Question and approach

Use [closed pure β](../research/problem.md). Given full syntax of F,A,B
with infinitely many fixed classes of F and two distinct fixed classes
represented by A,B, must some partial algorithm always halt with a finite
list containing a third fixed class? Allow arbitrary wrong entries.

Try the [A048](../research/approaches/A048.md) diagonal on a sequence
of second points with increasing delays. Enumerate distinct guesses across
runs. Use one classifier index per new guess, leaving unused indices
divergent. Link every guess to A. If the pool is finite, bound just the
fixed literal ends and use [A047](../research/approaches/A047.md) to find
a surviving second point. Check divergence, wrong guesses, and guesses
equal to either anchor. Investigate what happens for an infinite pool.

## Result

**Ordinary proof, conditional on a successful selector p.** There is an
effectively constructed closed C with exactly one fixed class and a fixed
A such that, across inputs (C,A,B) with B fixed, p returns infinitely many
syntactically different closed fixed guesses. All are convertible to A.
The same holds after any fixed computable filtering of the lists that
preserves success on the promise, with C constructed for the filtered p.

In particular no selector can have a finite pool of fixed guesses for each
singleton operator and first point, even with no computable bound on that
pool. Diverging on all singleton inputs would fail too. The proof strengthens
the outline by trying **all** fixed points in sequence and waiting for each
collapse before starting the next run.

## Construction

Use exactly the Scott classifier C = C_E and A = Θ C from
[A048 §§1–2](../research/approaches/A048.md). Write L for its literal
output abstraction. Use de Bruijn syntax. Interleave two sources of trials.

* At even positions use the delayed fixed terms X of
  [A047 §3](../research/approaches/A047.md#3-a-fixed-point-with-a-longer-delay)
  for h = 1,2,… in order.
* At odd positions enumerate all pairs of a closed B and a proposed
  finite join of B and C B. Use B on success and A otherwise.

These trials are total given the syntax of C. Each point is fixed, and
confluence ensures coverage of every closed fixed term. Start trial zero.
At trial i with point Bᵢ run the following processes fairly.

1. Search for a join of Bᵢ and A. As soon as one is found, abandon this
   trial and start i+1. Never resume an abandoned computation.
2. Run p(C,A,Bᵢ). After it halts, discard malformed or open guesses and
   search in parallel for joins of M and C M for the remaining guesses M.
   Emit each certified M once, skipping syntax already emitted globally.

Fix a deterministic schedule, for example one machine instruction per
process per turn with the first process taking priority. A list is finite
even when no bound is supplied. Nothing waits for all guesses to be fixed.

Let E at Scott index zero return A. At positive index k wait for the kth
emission and return that term. The second ends E (d tₖ) reduce via
d tₖ → t₀ to the zero case. Thus every emitted M satisfies

    M =β C M =β C(E tₖ) =β C(E t₀) =β C A =β A.

The middle link is [C021 realization](../research/claims/C021.md).
No inference from output equality to input equality is needed.

**Self-reference and missing emissions.** Form E = T ⟦T⟧ with
T = λb t.Run b t as in A048. From b coding a text U, construct the
syntax of C for parameter U ⟦U⟧ and hence A, the trials and the machine
inputs above. This is finite syntax manipulation with a default on bad
codes. In particular checking a reduction script never runs the term it
checks. Run converts its Scott argument to a Church number by recursion
on zero and successor. For a positive number use the bounded simulation
test of A048 §2 with success meaning at least k emissions by step n.
On success decode the kth emitted text by the same compiled tree decoder.
Use the same decoder for A at zero. All these instructions take b as
data, so T needs no literal copy of its own code. Substitution supplies
the actual classifier syntax. At each actual index the zero test and
each bounded simulation test select the specified branch by weak head
steps, by the fresh-variable argument of A048 §2. If k never arrives,
the successive false branches give an infinite deterministic weak head
path with no exposed abstraction. By weak head factorization no reduct
is an abstraction. Such an end cannot be fixed since C applied to it
reduces to an abstraction.

## Why the trials cannot stop

If there are finitely many emissions, only finitely many positive first
ends can be fixed. Each has a finite join with L of itself. The zero end
is fixed and has such a join too. Every second end takes one step to
the zero end, so use its join with L of the zero end after that step.
The maximum of these finitely many left costs, including the extra step,
meets A047 §3 with the literal ends and A as competitors (include A's
own finite unfolding). Hence C has infinitely many fixed classes.
This uses no uniform bound on the cost of reading large Scott indices.
The stronger hypothesis of [C020](../research/claims/C020.md) that no
end is fixed would fail here.

If a trial lasts forever, only finitely many emissions occur, from the
finite prefix and at most one last finite list. Thus C has infinitely
many fixed classes. The last Bᵢ differs from A since its join search
never succeeds. This is a promised input. Divergence of p would violate
success. On halting, a correct third guess must eventually be certified
and emitted or already have been emitted. Either way it equals A, a
contradiction. Therefore every trial advances. Every closed fixed B
equals A by the odd trials. Now finitely many emissions would contradict
the preceding infinitude argument. This proves the result.

## Controls and gap

A guess equal to Bᵢ can itself cause the trial to advance by the displayed
link. A guess equal to neither anchor cannot remain a third fixed class
in a permanent trial. A wrong nonfixed guess never passes certification.
An empty list cannot rescue a permanent trial. For example one can filter
out all guesses with a join to either anchor found within any specified
computable search budget after return. The theorem then forces infinitely
many distinct surviving fixed guesses on a singleton, for that filter's C.

The [original problem](https://tlca.di.unito.it/opltlca/problem25.pdf)
asks for counts. This argument forces a singleton only conditionally and
gives no new count. [C022](../research/claims/C022.md) restricts canonical
choices, whereas p may inspect all syntax. Unlike A048 the infinite run
here can keep adding ends of unbounded cost. The supplied points then
always coincide. This is **failure of the full diagonal**, not a
counterexample to p. The next question is whether one can preserve an
inequivalent pair while still neutralizing every correct guess.

## Follow-up outline: protect B by a directed open equation

Start from [A029](../research/approaches/A029.md) with two prescribed
points. In open syntax allow f a = a but only b ≤ f b. Test f M ≤ M.
Prove this prevents any finite chain of f heads ending at b. Enumerate
the proofs inside the inner classifier. Extend the two-column descent to
all tails, including those ending at a. Check B itself, a changing argument
and the limits for arbitrary closed guesses.
