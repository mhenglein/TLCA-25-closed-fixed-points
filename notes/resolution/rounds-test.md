# Full-round test with a spurious supplier

26 December 2026. Independent bounded control for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149), run at base `3ea8e0391e570ffb65d716e5a41b263edd00b3f3`.

## Question

Can a block of `k` full parallel rounds contain no contraction that is even
eligible for the repeated-call test? The prescribed-rounds claim says no under
the additional hypothesis that the open term has no root-active cover. I first
tested the recurring syntactic candidate from the existing common-label
control. The purpose was to catch a spurious supplier before searching for a
no-cover counterexample.

## Fixed inert collision

The reproducible source is the `m=2`, `n=1`, shifts `(0,1)` instance of
`experiments/resolution/common_labels.py`. Let

```text
Ω  = (λu.u u) (λu.u u)
P0 = Ω (λa b.b)
P1 = Ω (λa b.a)
```

The generated open term is `H(x) = I (I (wrap₂(x)))`. The two address paths
from the open source are

```text
e = [1, 101]
g = [ε, 1000, 100, 10]
```

They have lengths 2 and 4, so `k = 4`. Filling `x` with `P0` along `e`, or
with `P1` along `g`, reaches the same literal closed target. The two open
endpoints retain `x` at addresses `10011` and `10101` respectively.

This is the existing finite control with a cover described in
`notes/resolution/prescribed.md`, section 5. I do not claim that it satisfies
the no-cover hypothesis.

## Trace

The script `experiments/resolution/rounds_test.py` performs one structural full
development per round. It calls a redex a **weak link** when its parameter has
two occurrences with one in an operand, and its argument contains a variable
bound by a lambda strictly above that redex. The stronger argument test from
`backwards-paths.md` can only remove links from this set.

```text
collision m=2 n=1
paths: [['1', '101'], ['', '1000', '100', '10']] k: 4
open endpoint t positions: [['10011'], ['10101']]
closed endpoints equal: True
round 0: nodes=106 redexes=8 weak_links=2
  link 11000 copies ('110000000000', '110000000001')
    operand ('110000000001',) refs (('110001000010', '11'),)
    argument_has_t False
  link 1101 copies ('11010010', '11010011')
    operand ('11010011',) refs (('11011000', '11'),)
    argument_has_t False
round 1: nodes=138 redexes=9 weak_links=2
  links: 0000000 and 011, both referring to binder `''`
round 2: nodes=173 redexes=12 weak_links=2
  links: 000000000 and 0111, both referring to binder `''`
round 3: nodes=205 redexes=14 weak_links=2
  links: 000000000 and 011111, both referring to binder `''`
round 4: nodes=237 redexes=16 weak_links=2
  links: 000000000 and 01111111, both referring to binder `''`
```

The structural full development and an inside-out sequential development agree
at every round. The inside-out contraction addresses are printed by the script.
The same two weak links occur at the actual contraction times in every round.
Thus this control does not provide a no-link block. It does provide a recurring
weak link whose apparent supplier is not an actual binding on the selected
open walk.

The actual open machine trace is

```text
('a', '', -1), ('l', '0', 0), ('x', '00', 0),
('a', '1', -1), ('l', '10', 3), ('x', '100', 3),
('s', '11', -1)
```

Both first-round links refer to the same outer binder `11`. Their arguments do
not contain the varying `x`. The machine reaches that lambda with an empty
stack and stops there, so those two first-round suppliers are not actual
arguments or bindings on this marked walk. They are syntactic suppliers
created by reducing under an unapplied outer binder.

After the first full round, the same shape reappears with references to binder
`''`. This is now the wrapper lambda at the root. The outer identity has
consumed the wrapper as its argument and returned it. The wrapper is left at
the root with an empty stack, so its binder is still unsupplied. The script
checks that the machine on the round-one term stops immediately at the root
lambda. All recurring weak links therefore have a syntactic reference but no
actual varying argument or binding.

## An obstruction at every depth

The finite control extends to an ordinary argument for **at least one**
persistent candidate. In the [generator](../../experiments/resolution/common_labels.py)
for m = 2, opening the wrapper gives

    λa. F F (a x) (G G)
    F = λf y z. f f (a P0) (y z)
    G = λg. a P1 (g g).

Treat P0 and P1 as opaque constants. Their only reductions stutter and
neither can expose an abstraction. Every binder in the remaining expression
uses its variable. This property survives reduction by capture-avoiding
substitution. In particular a contraction surrounding a marked G G
cannot discard its last copy. The only outside name in G is a, and the
wrapper is never applied. The initial identity redexes only return it.
Inside G there is no nontrivial step. At the marked root itself,

    G G → a P1 (G G).

Thus every reduct has a copy, and a complete development must contract
at least one copy of the marked redex present at its start. The new copy
can remain for the next round. Both g occurrences are present, including
an operand use. The path in the argument G to a goes through a lambda
then two operators, with heights 1, 0, 1, 2. Hence this redex even passes
the [stronger argument test](backwards-paths.md#1-statement) every round.
The wrapper has no actual argument. This is a persistent false positive
for inferring a supplying call from the syntactic test alone.

## Result and scope

The original trace check incorrectly discarded the empty address after
round zero. Correcting that test and checking each contraction separately
recovers the two hits per round above. A second traversal using an explicit
binder stack also confirmed the counts for ten rounds. The proof of
persistence only needs the G G hit.

This [covered control](prescribed.md#5-more-labels-need-not-give-independent-histories)
does not satisfy the missing-cover hypothesis. The prescribed-rounds
implication remains unchallenged. A useful next test would require that
the binder of the candidate reference can actually receive an argument
in the relevant walk. Even a proof that a cover always exists leaves
the count in the covered system to determine.

Run from the repository root.

```text
python3.12 -IB experiments/resolution/rounds_test.py
```

Python version used: 3.12.5. The script has no random input and makes no
changes outside its output stream.
