# Component check for the masked exterior

H27-0728 private review, same #150 scope and base
`2d6fe3160a8816a06a16f183d0a870122a509a89`. I checked the proposed
`M_(r-1)` narrowing against `heights.md` §4, `central/geometry.md`,
`central/packing.md` and `central/Slots.lean`. No repository or external files
were changed.

## Verdict

**Conditional pass.** The one-component conclusion is sound for the inherited
v2 exterior grammar if component ownership is made explicit at pending
supplies. The whole payload of one neutral raw atom, including all code and
index syntax physically inside it, must be one component. A maximal index
expression outside atoms is another component. The incoming D-side placeholder
is excluded. A generic lambda context can move a component across a beta
boundary, so the claim is a transport statement, not an ordinary syntax-tree
fact.

## Transport of components

The §4 invariant gives the needed cases.

* Internal work in a raw atom stays in its entire payload. An external step
  carries, copies or erases that payload as a whole. It cannot extract an
  interior field root into a different raw atom.
* The only data admitted from the exterior into a raw atom are index terms.
  When a pending index is supplied, transfer the **whole current index
  component** into that atom payload. If several copies are made, follow the
  single copy containing the selected paid box. Do not split the code, index
  variables or their pending parameters into separate ownership units.
* A maximal index expression outside atoms is a component until that transfer.
  It cannot contain a paid old-line field unless the grammar has already
  admitted such a field as index data. The §4 index invariant only gives the
  required conclusion when “index expression” is tracked by origin, not by a
  superficial syntactic shape.
* The outer list variable `a` and the neutral pair body are linear Y/T
  skeleton positions. A redex on such a skeleton can carry the whole wrapper
  once, or copy or erase it. It cannot insert a skeleton constructor into the
  interior of a supplied payload. `Mesh.barrier` formalizes the corresponding
  path fact: on a surviving skeleton path no strict ancestor calls an external
  variable on an operand containing that position.

With these rules, a chain of paid boxes traced backwards from the protected S
root has one component at every cut. A component boundary may move when a
whole index is supplied into a raw atom, but all nested paid hosts move
together. `Hit.cross` breaks a box used as an operator, and no new boxes are
introduced after the cut. Thus a live chain cannot acquire a second component
by crossing an exterior constructor.

## Pending supplies and the mask

Pending `S^m(t₀)` arguments are the main edge case. A partially supplied
`f₀`/`g₀` term must be parsed with its pending index as one component even if
the index has already reduced internally. At the next supply, ordinary beta
substitution may copy that component. It does not divide a marked chain inside
the component. The protected S-side chain is followed through the one copy
whose lexical box reaches the target root.

For `M_(r-1)`, replacing the entire incoming wrapper by `w` removes the D-side
component, including any marks inside it. A later exterior step cannot enter
`w`, and restoring the actual atom at `w` simulates the same exterior step.
The S-side wrapper is a separate component and remains under the neutral list
and pair skeleton. A component rooted in the removed atom is therefore not a
counterexample to the claimed S-side chain.

## Counterexample boundary

Without the origin-typed index rule, the conclusion fails in generic lambda
calculus. A term `(λx.H x) N` can move a marked field from an index-like
subterm `N` into the interior of an exterior constructor `H`. If `N` is later
copied while another paid host remains in `H`, the resulting nested chain spans
two proposed components. Likewise an arbitrary external function can wrap a
whole root-active term in a display. These controls do not satisfy the v2
sorted Y/T/N grammar or its linear old-wrapper invariant. They show exactly
which premise must be stated, rather than refuting the fixed masked argument.

## Remaining obligation

The ordinary handoff should state an `owner` invariant for each residual
component.

```text
owner(component) is unchanged by internal steps,
whole-component copying or erasure, and transfers atomically when an N index
is supplied into a raw atom. No Y/T or old-wrapper payload enters an N index.
```

Together with `Mesh.barrier`, `Hit.cross`, and the protected S-side residual
lemma, this discharges the one-component narrowing at `M_(r-1)`. `Slots.lean`
checks the open projection/barrier mechanism, but it does not formalize this
owner invariant or the v2 raw-atom origin grammar. The result remains a
conditional local review and does not solve #150 or Q001.

Scope released at 08:15 GMT, 27 December 2026.
