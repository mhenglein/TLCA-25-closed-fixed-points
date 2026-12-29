# A guarded search over pairs

[Current review](absence.md) · [Proof](../../notes/commands28/absence.md) · [Replay](../../notes/commands28/absence-replay.md)

This ordinary alternative concerns a searchable granted-pair predicate on tags. β-saturation is essential for the stated argument. The final theorem instead searches for raw endpoint contact. It works with a single tagged input, then quantifies over every argument of the zero g, not only numerals. It checks reflection of tag equality directly by reducing the two halves. No decoder returning a hidden tag is required. The search for endpoint contact is completely constructed in Lean.

## Independent proposal

# Searchable missed tags: independent audit

## Question

Given a searchable gate on two child slots, can a single protected tag class
`p` that is never granted be replaced by infinitely many pairwise inequivalent
closed tags that are also missed, even when the gate permits arbitrary finite
descendant work and the two children may carry independently reduced wrappers
`W(t1)` and `W(t2)`?

## First test

Package the complete grant condition as a positive, beta-saturated predicate
`P(t1,t2)`. Use one guarded recursion-theorem term `g` that searches all
certificates `P(g numeral_i, g numeral_j)`. On any first hit it changes to a
fixed abstraction `lambda q.p`; on no hit it remains an application-headed
zero. If a hit occurs, both arguments reduce to `p`, contradicting
`not P(p,p)`. This should yield every pair of distinct (and, if desired,
equal) missed tags `g numeral_i` at once.

## Required assumptions

1. The certificate search is c.e.
2. `P` is invariant under beta conversion in both tag coordinates. This is
   essential; literal exact-target tests do not suffice.
3. The guarded recursion construction has the usual nonhalting invariant:
   no search hit implies that `g` has no abstraction reduct.
4. The wrapper `W` is injective on the selected beta classes, e.g. a closed
   recovery context maps `W(t)` back to `t`. A hidden slot that is erased by
   the decoder does not preserve tag inequivalence.

## Stop condition

Stop at a direct diagonal proof, a counterexample to beta saturation or
wrapper injectivity, or five failed variants of the same search.

---

# Searchable missed tags: independent verdict

## Result

**PASS, under an explicit effective-interface hypothesis.** The infinitude
claim does not need the full A083 sequence compiler. A single guarded
nonhalting diagonal handles the stronger binary situation in which the two
halves may carry independently reduced descendant tags.

The result is conditional in exactly the places the new claim needs to make
explicit:

1. the grant predicate is computably enumerable;
2. it is saturated under beta conversion in both tag coordinates;
3. the protected miss is a miss of the whole tag class, not merely one
   literal spelling; and
4. the wrapper preserves tag classes, for example via a closed recovery
   context `R` with `R (W t) ->* t` on the selected tags.

Without (2), a literal syntactic search is not covered. Without (4),
inequivalent tags can be hidden or erased by `W` and need not give distinct
wrapper classes.

## Binary diagonal

Let `P(s,t)` mean:

```
some root is granted and its two children have allowed finite descendant
certificates carrying the tag classes W(s) and W(t), respectively.
```

The words “allowed finite descendant certificates” are important. They include
arbitrary reductions and arbitrary work inside either half, and should be
defined using conversion-closed reachability (`a ->* r` and `r =beta W(s)`,
or an equivalent descendant-closed formulation). With that definition,
`P` is c.e. and beta-saturated. A rule that searches only for the literal
normal form `W(s)` is not automatically saturated and needs a separate proof.

Assume the protected class is missed:

```
not P(p,p).
```

Use one guarded recursion-theorem term `g`. It dovetails all finite
certificates

```
P(g numeral_i, g numeral_j)       for all i,j in N.
```

On the first certificate it changes to the closed abstraction
`lambda q.p`. In the absence of a certificate it remains application-headed
and has no abstraction reduct. An elementary way to specify the guarded
shape is to use a self-indexed searcher `Search(r)` which returns `I` on the
first certificate and otherwise remains an application-headed loop, put
`H(r) = Search(r) K_p` with `K_p = lambda q.p`, and take the ordinary fixed
point `g = Y H`. On a hit, `g ->* I K_p ->* K_p`; on no hit, every exposed
state is still application-headed. The self-indexed searcher is the standard
recursion-theorem step and only enumerates finite certificates; it does not
need A083's universal table, retained subsequence, or full formal compiler.

Put

```
d_i = g numeral_i.
```

If any `P(d_i,d_j)` certificate appears, then `g ->* lambda q.p`, hence

```
d_i ->* p       and       d_j ->* p.
```

Beta saturation would then give `P(p,p)`, contradicting the protected miss.
Therefore no certificate appears for any pair `(i,j)`.

Consequently `g` has no abstraction reduct, and each `d_i` is a closed zero:
every forward reduct of `g numeral_i` remains an application with the numeral
as its right argument. If `d_i =beta d_j`, Church-Rosser gives a common
forward reduct. Since no reduct of `g` is an abstraction, no contraction can
cross the outer application boundary; the normal right arguments remain
`numeral_i` and `numeral_j`. They can have a common reduct only when
`i=j`. Thus the `d_i` are pairwise beta-inequivalent.

This proves the stronger statement

```
for every i,j, not P(d_i,d_j),
```

not merely an infinite subsequence of unary misses. If the gate only uses
equal tags, search `P(g numeral_i,g numeral_i)`; if it allows independent
descendant tags, search all ordered pairs as above. The same diagonal handles
both.

## Transfer to wrappers and descendants

If `W` is beta-congruent and has a closed recovery map on the selected tags,
then `W(d_i)` are pairwise inequivalent: an equality
`W(d_i) =beta W(d_j)` would recover `d_i =beta d_j`. Since `P(d_i,d_j)` was
defined over all finite descendant certificates, reductions that change the
two tags independently are already included; no synchronization of the two
halves is used.

The argument therefore supplies infinitely many missed wrapper classes for
the effective gate, while leaving the actual printer and the decoder
untouched. It is compatible with the intended “after one charge, use the
actual right descendant” bookkeeping: every possible finite pair of
descendants was placed in the single search before the diagonal was closed.

## What this does not prove

This is not a price-descent proof and does not repair the earlier single-call
mistake. A free prefix `Y ->free* X` does not imply that the full left arm to
the common target is free. The diagonal only proves non-coverage of the
searchable gate predicate.

It also does not constrain a genuinely noneffective metric. If the gate uses a
non-c.e. negative condition (“no descendant ever reaches `W`”), the first-hit
diagonal cannot be run. Likewise, if `W` erases its tag before any closed
recovery context can observe it, tag inequivalence does not transfer to
wrapper inequivalence. These are real hypotheses, not presentation details.

## Evidence and checks

The direct proof was checked against the exact A083 quantifier order in
`notes/zero-return.md` and `research/approaches/A083.md`, and against the
stronger tag-family construction in `notes/resolution/finite-bounds.md` §3.
No repository file, Git branch, issue, or public artifact was changed. No new
Lean theorem was claimed: the only nontrivial formal interface is the guarded
recursion-theorem lemma, which is deliberately isolated as an assumption of
the searchable effective model.
