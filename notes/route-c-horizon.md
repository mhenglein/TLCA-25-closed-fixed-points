# A bound on a finite list of approvals would give exactly two classes

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7925356280) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/horizon.py)

Ordinary reduction in λβ, using the untagged
[Nested cuts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/nested-cuts.md) and
[Bounded reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/bounded-reading.md) arguments as premises.

**For every total computable G we can install one total printer.** Either

* its operator has exactly two closed fixed classes, or
* P =β S, the approval table D is finite and nonempty, and **every**
  approved x has least display depth δ(x) > G(e,D).

Here e gives the installed program, hence all the syntax. D lists the
actual approved addresses, texts, negative certificates and paddings.
G can read this entire list. It must terminate also on provisional
tables. D excludes the execution times and transcripts of the gate
itself. Defaults are specified by e. No unfiltered seed is used.

Thus a single such computable upper bound for **one** approved input
on each finite-table merger suffices for exactly two. This includes
bounds that work only for these scheduled printers, uniformly in the
gate. There is no need to identify the input. We have no such bound.
A stopped printer in the second case need not have finite fixed count.

## A query before deciding whether to print

Use the single list of Nested cuts §§1,5 with F x → B[x], the default
S →* B[S] and the normal-code terminal P →* B[P]. A display chooses
one payload in each of d successive finished fields, ending by reduction
to literal P. Allow d = 0 and δ = ∞. At j take the §6 certificate
including the finite negative walk, its bound M and a join proving
fixedness with b parallel rounds on the B[x] side. Set

    N = j + 10 + b + M.

The back and any decided default use S with N = j + 10, b = 0 by the
literal opening. Keep the ten raw layers, guarded normal code for Bᴺ[x]
and N² serial delay of Bounded reading §1. **Omit the external running
time from N.** First allow partial front programs. A diverging program
has no binder reduct at the operator of the final decoder application.
Verify every proposed success independently before dispatch.

Let L be the minimum N + δ(x) on all terminating instructions, including
defaults, possibly ∞. The estimates of Bounded reading §2 use no clock.
The minimum raw depth lies between L+5 and L+10, and δ(S) is one more.
In particular no default minimizes finite L.

For a certified fixed x, the single-input test of Bounded reading §§3–5
at k always terminates. A hit gives a display at x. It must hit if

    δ(x) ≤ k    and    max(1,k) + 5 < L.                            (1)

Here is why removing the clock preserves this use of the test.

* Follow the finite reference comparisons and all earlier operands.
  At a still pending decoder application reject that branch by §3.
  This is safe in (1). Near the last three raw layers use the short
  witness check of §§4–5 before starting an unpromised root test.
* If the supplied finite reduction **fired** that application, its
  operator reached a binder. Head-strict simulation now guarantees a
  finite successful computation, including for an address normalized
  afterwards by confluence. Simulate until it finishes. Alternatively
  enumerate a finite halting transcript and a continuation of the
  comparison. The §3 rectangle still debits N² and gives a reference
  Bᴺ[x′]. No time bound on obtaining the transcript is needed.
* This transition cannot recur without consuming depth. The finite
  branching, guaranteed levels and exact earlier-operand argument are
  unchanged. We never try to recover all successes with N ≤ k.
  That separate algorithm **does** use the clock.

This termination argument quantifies over partial machines. In
particular, observing a firing in a finite syntactic path is evidence
of termination even if it is the very address being decided. Simply
asking the machine for that address in advance would be circular.

## The gate

Install by program recursion as in Nested cuts §5. From e write
F,P,S without evaluating any addresses. To answer j replay stages
0 through j in order, starting with an empty table. At stage i

1. If a β proof of P = S has code ≤ i, default here and forever.
2. Check proposal i by finite traces, enumerating all §6 certificates.
   Default on failure. Otherwise form D′ by appending the proposed row.
3. Put h = G(e,D′). For **each** row in D′ run the query on its x at
   every k from 0 through h. On any hit reject only this proposal.
   Otherwise approve it and retain D′.

All stages terminate by the partial-machine argument, including when
earlier stages are recomputed. Thus every raw print represents S by
opposite expansions and certified fixedness. This justifies using the
ordinary total-list conclusions from now on.

**If P differs from S**, a fixed x outside the two classes has no
display. Indeed each payload represents x or S by joining to B[x]
and retaining the old wrapper. The same holds recursively with local
names free. Such an x supplies a §6 certificate by the old walk.
Earlier approved inputs equal S and also have no display. Hence the
proposal passes every query, forcing x = S, a contradiction.

**If P equals S**, the proof cutoff makes D finite. L is finite by
cofinal openings and the raw estimate. A minimizer must be an
approved row, so D is nonempty. At the last successful append D′ was
exactly D. Put h = G(e,D). If L ≤ h+5, a minimizer has d = L−N ≤ h
and max(1,d)+5 < L since N ≥ 10. The query at d would have hit.
Thus L > h+5. Now (1) at d = δ(x) rules out d ≤ h for **every** row,
including the case h = 0 since L ≥ 10.

## Additional controls and limits

One can simultaneously exclude β proofs of P = S of code ≤ h by
checking those before each append. This proof-size version alone
needs no depth search. For depth, checking only the latest row can
miss an older minimizer when G grows. Testing only k = h can exceed
the completeness range. A provisional hit could concern a proposed
spelling of P, so it cannot by itself justify a permanent stop.
The script checks these distinctions on finite tables and tests
firing versus stalling on small β terms. It does not certify the
imported projection lemmas or realize the numerical tables as terms.

**Consequence if two is impossible.** Even on total printers promised
to approve only finitely many rows, merger is then as hard as halting.
Before the gate at i additionally require a given machine to halt
within i steps, defaulting otherwise. Repeat each certificate at
arbitrarily large addresses. Nonhalting gives only defaults, hence
separation by the minimum argument. Halting gives eventual coverage
if separated, thus merger under the assumption, then a finite table
beating G. The reduction supplies e, not the table. Merger itself is
enumerable by β proofs.

The remaining question is whether a finite approved list forces a
short display with a bound computable even on hypothetical tables.
Searching until a merger is found only terminates on a positive
instance and cannot serve as G.
