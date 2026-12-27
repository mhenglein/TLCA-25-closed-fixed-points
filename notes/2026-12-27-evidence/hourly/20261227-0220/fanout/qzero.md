# Stationary `q=0` review: top-level R hosts

27 December 2026, H27-0220. Private review only. This checks `central/stationary.md` and the abstract arithmetic in `central/Marker.lean`.

## Verdict

The stationary argument is **promising and conditionally sound**, with one central residual-origin obligation still requiring an ordinary proof. If the tagged B B roots really yield distinct host node words in the single literal input `u_j`, then the last-heavy decoder proves `|u_j| >= t_j-1 >= j`. Since `q=0` makes every `u_j` literally the same `x`, choosing `j=n+1` contradicts `|x| <= n` once the `far` and `window` inequalities give `r > slots(S,n) > n`.

The abstract arithmetic and word decoder are checked. The claim that the tags lie in one copy of `u_j` with distinct hosts is not yet a theorem of residual projection.

## Checked numerical part

`Marker.lean`/`Marker.log` pass the following abstract statements with the stated Lean axioms.

* `decode` maps a word ending in a heavy `m` followed by a suffix of charge at most `b` to `m`.
* `size` gives one host per strictly increasing heavy value.
* `far` combines the print floor, depth cap, serial clock, bit budget and `p >= 9` to obtain `slots(S,n) < r`.
* `window` gives `n < slots(S,n)` for the record sizes in scope.

The finite `birth.py` control checks the exact payment spine, strict growth of the operator-binder charge, the `R[l_k]W` suffix and several altered prefix histories on the finite filler. It is evidence for the word calculation only, not a proof for arbitrary residual histories.

## Word calculation that must be used

For the k-th old `B B` opening, the result-root word has the literal suffix

```
R[l_k] W
```

where `W` is the body-root word of the right `B` and `l_k` is the operator-binder word. The decoder `decode` can use `b = br(W)` if the following are proved for the actual projected chain.

1. `br(l_2) > br(W)` and `br(l_{k+1}) > br(l_k)`.
2. Every later tag on the same host would occur inside the right suffix `W`, or otherwise has charge at most `br(W)`. Work in the protected old child must not prefix the host root.
3. The old root remains an inert carried application, so the suffix is not consumed by a later root contraction.

Under these facts, no host word can decode two distinct `br(l_k)`, and `Marker.size` applies.

## Residual-origin gap

The residual cube and a passive bit prove that each selected B B firing emits a tagged `R[l_k]` on its own final protected root. They do not automatically prove that all these tags have distinct hosts among the nodes of the **single literal term `u_j`**. A beta step can duplicate one source application into many residual applications. The finite `Z Z P` control used in the fanout review makes this explicit. Distinct final roots may share one source origin, and a residual-origin map alone does not inject final roots into source syntax nodes.

Therefore the sentence in `central/stationary.md` saying that the tag “lies in `u_j`” needs a stronger lemma. It must state that, for these successive old openings, the full labelled projection through the j matched protected children maps each tag to a distinct node word in the same literal `u_j`, rather than merely to a residual of some source occurrence. The proof must cover an opening whose B operator was created by substitution from a copied B body and must rule out two tagged roots being represented by one source host through different residual branches.

This is the only substantial gap I found in the stationary route. If that host-injectivity lemma is supplied, the q=0 exclusion is a real conditional advance. Without it, `Marker.size` counts endpoint hosts but does not imply a bound by `|u_j|`.

## Reassessment after `Origin.lean`

The new fresh-letter certificate resolves the generic-copy objection. It does not rely on an injective map from final residuals to source occurrences. For each freshening, the marked final word is asserted to be `Generated(hosts)` by copying whole written words, concatenating them, and adding only unmarked `R`/`A` tokens after the fresh letter has become enclosed. `Origin.origin` then gives the `covered` predicate, and `Origin.count` applies `Marker.size` to the same written host list. The `Z Z P` fanout control remains a valid warning against a raw source-copy bound, but it no longer refutes this B-specific last-heavy argument.

One precise operational implication remains to be supplied in the ordinary residual proof. For every k and every continuation used by the comparison, prove that the final ancestor word containing a fresh-letter occurrence directly inside `R[l_k]` has a `Generated(hosts_j)` decomposition over the **same literal list of `u_j` node words**, with the suffix after `br(l_k)` of cost at most `br(W)`. The proof must cover copying, erasure, insertion under binders, and parallel inside-first serialization, and must show that a fresh letter already inside an `R` or `A` token cannot later become direct inside a newly created `R` token. `Origin.lean` proves the combinatorial consequence once `Generated` is established. The new certificate gives the needed route, but it is still an ordinary lambda-residual lemma rather than a Lean theorem in `Origin.lean`.

Subject to that operational instantiation, I withdraw the earlier host-injectivity objection. The stationary q=0 exclusion is a strong conditional result. The printed-child size addendum remains only a location bound because no independent upper bound on the printed exterior is available.

## The `j=r` printed-child addendum

The proposed addendum at the switch is consistent with the residual picture. If the first disagreement is at `r`, the later paid roots can lie in the printed child of the list wrapper at level `r-1`, outside the selected old slot. The neutral final application carries that closed child once, so tags from the deepest `u_r` cannot cross into it. Under the same host-injectivity and suffix assumptions, this gives a lower bound on the size of that printed/list exterior.

It does not currently produce a contradiction. The installed printer is allowed to output a literal iterate `F_c^(i+1)(x)`, whose expanded syntax can grow with the index and can absorb a linear (or much larger) number of tagged sites. No bound `|C_(r-1)| < i-d+r-1` is available from the record bit length in the current construction. This addendum is therefore a useful location statement and a possible route to a size-budget lemma, but it cannot replace the missing `u_j` host-injectivity proof or rule out stationary trials by itself.

## Scope and release

No counterexample to the B-specific suffix facts was found in the finite controls. No proof was obtained for arbitrary exterior work or arbitrary printed payloads. This review does not establish a solution of TLCA 25. The assigned private path is released.
