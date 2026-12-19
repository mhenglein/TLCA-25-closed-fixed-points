# Review of the application test

19 December 2026 · [Proof](../notes/applied-operators.md) · [Replay](../experiments/applied-operators/replay.py) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7860286058)

Reviewed on `codex/tlca-25-20261214` against `c25abb09738e6a33699fcd9a7065422242f016ae`. Main was `b93cc680`. The count remains open.

## Argument

Two independent reviews covered the first use in §§1–2 and the projection in §3. The main checks were as follows.

* Keep a free during the first lift. A parameter can then hide a piece mentioning a. The same-depth lifting step needs just a field at Ω, with no lower bound on a second level or assumption about a zero-depth hit there. Freshen the receiver on the **open** reduct only. Identifying ambient names preserves δ by stuttering at Ω.
* At a first hit, parameters in the receiver can have other symbols in them. Retain the entire expressions in the opaque marks. The replay to a bare variable uses no mark, and the smaller expression in the induction has strictly lower source depth. Only the reduction version of the application test uses a relationship between M and N.
* For (2) the two sets of **contracted applications** are disjoint in origin. Reducing M under substitution does not fire any redex created by an argument supplying a binder to M. The argument changes can be made independently in every initial copy. Using an arbitrary join in place of the colour projection would not prove preservation at the terminal.
* The finite maximum follows from the fixed path lengths on just the applied bodies. Replacing this argument by counting origins in the trial would fail. An independent review supplied the register example in §6. Projecting one contraction once and projecting the same comparison under repeated resets are different operations.
* In (4) the first variable depth is positive. In (5) compare leaf depths before clipping at the two different Ω prices. The sharp equality of prices for an ordinary reduction in §3 requires no tree condition. In contrast the K example in §6 shows why using just Ω and P cannot give it without a restriction.
* In (6) the preparation runs under all argument binders with names free. Existence of the field on Ω gives this walk. Simply testing on a tuple yielding a field could force an argument head and would not suffice. Shape and stage projections through head steps give the forward orientation used in (8). Only the initial preparation of the early side is charged there. The late bound has the reverse inequality. Nothing shows that the tuple extracted in (8) is itself part of an approved call.

## Reproduction

From this checkout with the pinned toolchain and existing imports available run

```sh
python3.12 -B experiments/applied-operators/replay.py
export LEAN_NUM_THREADS=1
cd formal
set -o pipefail
python3.12 -B ../experiments/applied-operators/replay.py --stdin | lake env lean --stdin
```

The first run used Python 3.12.4 and script SHA-256 `920630e51bda02b0d4b7ec0ae747e26c05f968f5cd6e8681b70b48b09a9e424a`. Results were

```json
{"comparisons": 17520, "profiles": 2596, "trial": {"auxiliary": 14, "colours": 3, "last": 14}}
```

The integer test closes a set of pairs under full Cartesian products, then compares it with the recursion. It ranges over caps 1 to 4, arities 0 to 2 and all clipped arrays, alone and with two extra functions. There are also two infinite-cap controls. These synthetic arrays test the arithmetic, with no claim of λ-realizability. The trial uses the literal D, a Q′ with small normal f,g and a pair for the two used positions of the field. Each register step is projected through all three head steps, checking labelled joins, the actual restriction and the auxiliary copy to repetition fourteen. The independent named substitution check is used throughout. This finite test bypasses the list installation, the approvals and the decoding of Q′.

The second run used Lean 4.33.1 with the following output.

```text
'FrontierResearch.HeadUnder.transport' depends on axioms: [propext, Quot.sound]
'FrontierResearch.Origin.rectangle' depends on axioms: [propext, Quot.sound]
'FrontierResearch.Origin.preserve' depends on axioms: [propext, Quot.sound]
```

The first block extends the earlier [weak head pass](../experiments/substituted-displays/replay.py) using the repository's pure T, Par, Red and WeakHead.Head. The second uses the same T, Par and Red with a fresh free variable z marking blue applications as z l r. Under a binder this variable becomes some z. Red-only paths use ordinary Red on that encoding. Mixed parallel rounds allow also firing z (λx.m) n, with ordinary substitution. The rectangle leaves a red-only path on the mixed endpoint. The corollary preserves an endpoint inert for red steps. The use as a colouring takes terms with z fresh before encoding. Substitution of encoded operands commutes with this encoding and no ordinary contraction can fire at the head z. These are projection checks. The encoding interpretation, isolation in a display, installed list and the conclusions about the count are outside the Lean checks.
