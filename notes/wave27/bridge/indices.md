# Attempts to recover a solution when given the entire history

27 December 2026 · W27 follow-up to [the history theorem](report.md) · same hypotheses and base. This is a separate ordinary extension. Its comparison is with [A111 §2](../../orbit-equivalences.md#2-partial-procedures-for-getting-back-to-a-fixed-point), which supplies a procedure with one term at a time.

## Additional test

Let F have finitely many fixed classes, at least two. Let S be a fixed exhaustive list with one representative per class. An index of a history is a program that on every integer time outputs the text of a closed term, with the β history equations. Two indices present the same history when the entries agree modulo β at every time. A partial computation on indices may inspect the entire index and run arbitrary finite computations. It need not use the index just as an oracle.

Fix a uniformly partial computable list of procedures. For each procedure assume that on valid indices

* each defined output is one of the classes in S, presented by closed syntax,
* two defined outputs on indices presenting the same history agree modulo β,
* it is defined with distinct outputs on two literal constant programs c(v), c(w) for v,w in S. The compiler c returns the specified literal text at every input.

No effectiveness in finding the last two presentations is required. There is a version of the array in [the theorem](report.md) such that **every procedure in the given list is undefined on the supplied index of every row outside the class of 0**. All these rows still have the same interpretations as the distinguished constant history in every multiple-arrow web. For example, a single algorithm defined on every history with this interpretation and returning the correct value on all constant histories is impossible under the stated output and extensionality conditions.

## Which presentations are tested?

We first tried allowing arbitrary presentations of constant histories, even those for which constancy is unrecognizable. A bounded search cannot in general certify that an arbitrary supplied program produces a particular constant history. We therefore require the following precise version for the proof:

**For each procedure, two different answers occur on the ordinary constant programs** c(v), with v drawn from the actual finite list S. Here c(v) is a fixed compiler returning the literal text v at every input. This suffices for the algorithm example. If the domain is saturated on valid indices, that weaker presentation assumption implies this version, by replacing arbitrary presentations with the literal ones. Without either requirement the proof would need to obtain the presentations another way.

## Freezing the first successful stage

Test the weaker point in a direct implementation first. Merely switching the term at the detected depth is insufficient. It makes the **past computation from that term** agree with a chosen constant, while earlier times on the history (at larger depths) may still differ. Later mergers could force two incompatible constant assignments. The repair freezes the current equivalence roots on a hit.

Use the same stage addresses, but now write Y(i,n) = C_n M(i,n) with the **original** index i in this expression. At an ordinary nonzero stage n, the code returned by M(i,n) uses M(r_(n+1)(i),n+1) as the next address. Whenever i and j have the same root at stage n, their outputs are β equal since they receive the same code, even when their addresses are spelled differently. In particular this still gives the history equation in the absence of a hit. For the finite support proof use the actual successor addresses along this chain, all in the same final class.

Each address at stage q simulates the common bounded tests of stages 0 through q. These are computations on fixed texts and bounded machine traces, not calls to an unbounded evaluator. Include the two original tests. Add a third search for i with current root nonzero and a procedure returning an answer on the program for row i, together with a certified different output from that procedure on c(v) for some v in S. Certify the difference by finite β witnesses matching the two outputs to **different indices in S**. The hypothesis on S justifies that comparison. The compiler for a row index emits the Y texts by total syntax calculations without running the underlying waits. This uses the same program self-reference as the original construction.

If the earliest hit is at stage n, fix the root assignment from that stage forever. For the third test, give the current root of i the reply v and all others m. For the original tests use their prescribed assignments. Every address M(j,q) for q ≥ n replies at r_n(j), ignoring later mergers. Hence **every row is now a valid constant history**, since from n onwards it gives a fixed class, and before n the ordinary transitions follow ancestors of that same root. Earlier zero roots stay assigned m. In particular a hit in the new test makes the compared row equal to c(v) at every integer time. This contradicts the differing answers. The original two contradictions still apply.

Consequently no hit occurs. A defined answer on any of the specified nonzero rows would eventually have a finite trace and a certificate against one of the two literal constant answers, so the procedure is undefined there. The array depends on the list. We have no enumeration of all sound procedures. For an individual preselected nonconstant index one can hard-code an extra answer on just that index in addition to the ordinary constants, so the order of quantifiers matters.

## Limits

This does not rule out a procedure that always returns one preferred solution regardless of the history, or one that depends on a particular spelling in a way that changes answers. It does not derive additional fixed classes. The new question is whether there is an intrinsic procedure exploiting the **β history equations** that must return a fixed class, agrees on different presentations and takes distinct values on two constant inputs. Such a procedure with the stated totality would contradict the finite hypothesis.

## Why a certified computation cannot change

This clarification addresses the [first objection](../../../reviews/wave27/coding-review.md) and [second review](../../../reviews/wave27/coding-second.md). Fix once and for all the index e supplied by the recursion theorem for the bounded response compiler. For each i let hᵢ be exactly the program obtained by specializing the syntax emitter at e and i. On input −d it writes C_d M(i,d), and on positive t it writes the t literal applications of F to C_0 M(i,0). Here M is the syntax of the totalized call at e, available by total operations on numbers. The emitter does not compute the value of that call. The same hᵢ is the input to the search, the presented history and the index used in extensionality.

At a test stage q bound i, the procedure index and proof codes by q. For each such candidate and each representative v in the finite list, simulate the procedure on hᵢ and on c(v) for at most q raw steps each. A universal machine counts all subcalls, including executions of hᵢ and any evaluation of terms. Suspending a simulation supplies no answer. Accept only two halting traces and two positive conversion proofs matching their outputs to different entries of S. Use a fixed order on candidates, with the original tests included. Recompute all stages through the address depth to find the earliest hit. Each search is a finite computation. Any genuinely halting pair of traces and matching proofs will fit a sufficiently large stage. There is no oracle test for the complement of a β class.

If n is the first hit let b(j) be its reply at r_n(j), with b(0) = m. At every depth q ≥ n the call at (j,q) yields the coded reply for b(j), so C_q M(j,q) =β b(j). For q < n induct down from n. At a nonzero root the successor address is (r_(q+1)(j),q+1), with the same b by nested equivalences. The transition gives F b(j) =β b(j). At an earlier zero root b(j) = m and the same result holds. Forward application from depth zero then gives b(j) at every positive time as well. This proves validity of every row in the hypothetical hit case without invoking extensionality first.

For the third test, b(i) = v. The resulting equality of the history of hᵢ with the history of c(v) is a mathematical consequence about the **unchanged texts**. Rerunning the same finite deterministic traces on the very same indices gives the same outputs step for step. No stage edits an index, replaces the argument of a procedure or substitutes an evaluated value in a trace. Extensionality now contradicts the certified distinct answers. This proof is an ordinary application of the syntax totalizer and the recursion theorem. It has not been machine checked.
