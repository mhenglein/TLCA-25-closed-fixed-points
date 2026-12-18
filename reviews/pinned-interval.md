# Review of the two-edge interval and the one-point theorem

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7852139775) · [Proof](../notes/pinned-interval.md) · [Checks](../experiments/pinned-interval/replay.py)

Reviewed on `codex/tlca-25-20261214`, base c0cc38d3513138808ba87da9706f829fea6218de. The original finite-count question is open. The strongest conclusion here is about **an arbitrary operator with a periodic point from a particular infinite family**. No step reads the syntax of an unknown closed input.

## What was checked

1. The first counterexample uses Ω and two calls with normal halves. Their pin interval contains exactly the forward orbit, yet the [call injection](../notes/pin-interpolation.md#5-a-collision-and-two-different-outputs) supplies fixed pairs elsewhere. Independent review extended the suffix argument to arbitrary zero operators on zero inputs. Restorations of unrestricted inputs in §4 use the special Ω K shape.
2. One independent approach supplied the two-binder terminal and then simplified a construction using a separate state test to **one** list with a fifth row. We removed an extra Ω in the numeral data. The leading Ω alone excludes separation by protected observations. Checks of the converse included unsupplied and ready stages, different reductions of the two halves and a wildcard equal to the actual input program.
3. A separate review caught a wrong state at the pending first half. Its old payload must still be L(r,h) under the binder of h. Only **after** firing the ready redex can it become L(r,D). The note now uses that distinction throughout and the replay rejects the earlier expression. The second half carries L(u,h), which is the slot needed for recognition. Keeping this slot instead of reading a changed print is essential.
4. For the transfer result two reviews considered the two different masks and the problem of nested tags independently. A mask in a first-half field can leave local dependencies after replay. The weak test must allow them. In particular a payload x(y α) can erase α when either variable is replaced by λz.I, while retaining α openly. We only require independence from the two local state names in the **strong** last-half tests. For the return to one axis, the proof uses separate fresh names at individual free occurrences. Restoring identical tags indiscriminately could miss changes made inside opposite tags.
5. For the one-point theorem separate checks targeted order in the finished list, altered mandatory coordinates, the delay proof with nonnormal tags and exclusion of a high-arity seed. The assembled §§6–8 were then checked again. In §6 the filter uses **β-classes**, even on an open L. A syntactic exception for one arbitrary occurrence would be unsafe. Use the numbered factorization theorem, which bounds the internal rounds and preserves the endpoint. In §7 the arbitrary previous tail stays intact when two differently spelled prints are compared by later links. No assumption that a successful edited wildcard was already present at the original index is valid.
6. We first considered deriving only infinitude from the existing distinct-delay estimate. The proof instead fixes one large h and varies an arbitrary closed tag, producing a closed injection. When stripping the h supplies it must allow the three copies to change independently. The large-binder bound refers only to presentations built by the canonical waves from the literal label. In particular an arbitrary term in the class K can have an arbitrarily long binder run. The use of Fᵐ is in the comparison cost, not in the definition of the generated fixed points.

Dependencies are [Pin interpolation](../notes/pin-interpolation.md), [the mask calculation](../notes/masked-returns.md#2-a-certificate-permitting-independent-fillings), [weak head factorization](../formal/FrontierResearch/WeakHead.lean) and its [directed budget form](../formal/FrontierResearch/Directed/Budget.lean). [One zero anchor](../notes/one-zero-anchor.md) lifts tests under a finite-count assumption. [Contractive tails](../notes/contractive-tails.md) uses a different construction of special periodic points. [Join cost](../notes/join-cost.md) measures different delays at an arbitrary genuine operator. We give the independent-spelling argument for the particular exposed operators here. No priority claim.

## Reproduction

Run from the repository root with Python 3.12.4 and the existing Lean 4.33.1 library, one thread.

    python3.12 -B experiments/pinned-interval/replay.py
    cd formal
    python3.12 -B ../experiments/pinned-interval/replay.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin

Observed results

    terms, simulations, blocked 648 8398 5458
    rigid spellings without pin 20
    normal generators, joins with formal parameters 10 5
    ready cycle, rejected premature last half 1 1
    independent tag triples through restart 20
    finite preorder and print filters 25488

The first control takes terms through size seven with one possible free variable, every redex, and every pair of original positions, allowing overlap. It applies the two-source projection of [history words](../experiments/labelled-cut/trace.py) and checks replay outside the resulting masks. The rigid sample has four tags and five prefixes. The list check makes one joint choice per state and leaves the ten recursive parameters under binders while consuming the active generator's actual supplies. This checks the exact formal equality before installing the recursive parameters. Each β-step is checked by named and de Bruijn substitutions. The restart test uses h in {1,2,5,16,31}, including divergent tags. The order test makes up to four insertions into a four-node tree and tests every subset of original slots. These are bounded controls. They provide no bound on untested reductions.

The Lean stdin probe asks whether a masked β-step can be replayed on terms agreeing off the mask, including under binders. `replay` and `simulate` pass with no axioms. It also asks whether a delay gain beyond both bounded losses excludes a collision when the spellings of both tags may change. `noCollision` passes using propext and Quot.sound. Its three comparison hypotheses are explicit. Initial errors with polymorphic recursive definitions were fixed by binding the types in the definition headers. These checks do not formalize the labelled confluence, the lists or the application of the estimates to F.

**Remaining gap.** No reduction puts a prescribed arbitrary fixed point into this family while preserving the fixed count. The next comparison to test is where a change in the value can be absorbed by prints without leaving any unprinted occurrence.
