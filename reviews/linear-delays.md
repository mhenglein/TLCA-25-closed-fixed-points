# Review of a changing argument

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7856783185) · [Proof](../notes/linear-delays.md) · [Code](../experiments/linear-delays/replay.py)

Base 3574768d826b8f38ef649ed3badc6df3ef05bb52 on codex/tlca-25-20261214. Remote main b93cc680c04d4a13bb734b0ee6239fb62a97c00c. No shared ledgers or formal sources in this scope. The unrestricted problem is open.

## Checks on the arguments

* The first idea put a label on a closed recursive seed. It controls width at Hⁿ x a, which counts even the copies inside x(Tⁿ a). Cutting at whole calls including the supplied state gives the stronger test at Pₙ(a,y). The term identity H X = λa.B(a,X(T a)) is required openly. A pointwise equation cannot simply be abstracted using η.
* A pending binder in the original printer could already expose a further cell, contrary to a proposed two-case grammar. The replay exhibits the internal step. The proof uses a final guarding argument, so that the two state copies in the last pending stage can still reduce independently but the next printer is blocked. The orbit code was also changed to a normal generator with cofinal rounds. This avoids assuming that arbitrary reductions of its operator allow a stop at any desired orbit index.
* One independent review checked the two histories, including a cleaner proof by erasing all optional outer printers at once. After that erasure only mutually disjoint lineages survive. It is important to test the chosen printer before freezing the other history. The proof using h makes its indispensability persist at every later finite unfolding. This gives separate cofinal tests on the two widths. The reviewer checked the revised pending stages and pointed out a misstatement about proper prefixes ending in q or v. Such prefixes exist but cannot be complete calls. The specialized Pₙ still has to need y, and both width tests are made after specialization.
* A second independent review checked the bounded loss argument. A first-history call cannot cover R V or lie inside closed R. At a sufficiently late cut Q_m, specialize only after the erasure path in Z. Loss at an exponent bounded on an infinite subsequence suffices. Without that bound the same path may need to be found anew for each test. The reviewer supplied the stronger lower bound by pulling back a late loss and minimizing the offset. The review also checked both sets of operation identities, the inverse on periodic classes, and the lifting from g. The initial issue wording about the inverse was corrected. The body of the delay formula has the aᵢ free only when the binders are opened.
* In §6 one review checked erasure after editing printer states, both specializations and the distinct restorations in the tuple. The specialization of the first group can collapse a buried call. For the restoration of the second group its edited printer is inside an F-fixed term for **arbitrary** fields, so the open substitution still works. The extra parameter b is abstracted before applying [axesClosed](argument-shift.md#lean-stdin) with the two remaining variables. Existence of a coherent infinite predecessor list is never assumed.

## Replay

Run from the checkout root. Python 3.12.4 and 3.13.13 gave identical output. Deterministic, no packages or random seed. Failure to reach a written target within 500 contractions in the outermost replay is inconclusive.

```sh
python3.12 -B experiments/linear-delays/replay.py
```

```text
pending phases 5 + 4, 16 guarded cells, old internal step confirmed
28 prefixes, 28 maps at Ω, inverse checked on a two-cycle
1807 contractions cross-checked by named substitution
```

The five and four cases have open fields. The checker enumerates the redex positions in the written phases and compares de Bruijn with fresh named substitution. It also checks the printed positions through sixteen cells, the legacy internal step and a separate erasing example. For d from one through seven it reduces the powers through d and the four map identities with F = Ω. At odd d the two-cycle with Boolean negation falsifies using L alone as inverse. These are bounded tests on syntax. They do not prove any universal width or history claim.

SHA-256

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
6fee93d0684732745983571df8c8a956e3ee480fd07fc8b810fd022a5e53ad07  experiments/linear-delays/replay.py
```

## Focused Lean check

In formal with the pinned Lean 4.33.1 and LEAN_NUM_THREADS=1 use

```sh
python3.12 -B ../experiments/linear-delays/replay.py --stdin | lake env lean --stdin
```

The two printed axiom sets are empty. ShiftTest.bounded assumes loss passes through t and c and tⁱ = c ∘ tʲ with i < j. In (6), c is C_m after Sₜ. Both are closed, so loss passes through the composite. The theorem concludes that every finite loss holds by i. ShiftTest.periods assumes the four functions and all four identities (7) on arbitrary types. It checks the maps on the two sets fixed by the respective powers p+1 and the inverse using g^{pd} before L. There are no β-syntax assumptions in those abstract proofs. Construction of the observations and the reduction arguments are ordinary mathematics. No new Lean file or full build.
