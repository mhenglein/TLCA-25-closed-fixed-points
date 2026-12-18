# Checks on closed chains of changes

18 December 2026 · [Proof](../notes/diagonal-chains.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848617091) · [History argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7848897368) · `codex/tlca-25-20261214` from `e0c62fa626b1bc1f8a686c0f25154b2d387a75dc`

**Status.** Ordinary proofs of the transitivity lemma, joint strict decrease and the two adjacent tests on actual finite sets. No resolution of [TLCA 25](../research/problem.md).

## Attempts to break the argument

* A single return through a map satisfying (2) was excluded in [Binder return](../notes/binder-return.md). That calculation alone does not cover a path with an arbitrary middle value. Pasting the two operations provided by (8) as a composition can add another J to an answer. There is no cancellation assumption. Instead (7) uses **two** lists of waits. Their final values may overlap even though in the no-hit analysis the waits must not.
* An independent review identified a real precaution in the proof of (6). Different literal numerical stages alone would not exclude one's being an intermediate reduct of another. The separate alarm on distinct indices and its impossible reply exclude coincident marks. The clean cofinal stages are still needed for nesting. Neither assertion is required on a positive certificate.
* The same review checked the open variable in (9) and the two different vectors assigned in (7). Reversal of a pair in R cannot be assumed for general A,B. The swap in §4 acts on the pins as well as on the end inputs. The use of paired inputs in §4 is separate from reversing the **base** pair in the diagonal test.
* Two independent readings found the one-pin strengthening. One also extended it to complete histories. In (10) the predicate is fixed **for each ordered output pair**. Testing whether the outputs happen to be different would require more than a positive β certificate. The list of missed terms and the choice of a minimal pair are nonuniform. At the first exceptional slot j all equations before j are still available. Only a finite product is required.
* A final fresh read of §§1–6 passed the two searches, opposite histories of marks, reversal, arbitrary finite derivations over (11) and the scope of the fixed-set conclusion. It prompted the clarification that a C012 test with both variable inputs fixed would still need a centre outside the fixed set. No inference is made that the pin belongs to any fixed class.

## Finite counterexample to a purely relational shortcut

On {0,1,2} take the two unary operations f = (0,0,2), g = (1,2,1), in value order. Intersect all reflexive relations preserved by both and allowing a directed path from 0 to 1. Each contains (0,2) and (2,1). Indeed a simple path either uses both or is the edge (0,1). In that case applying g gives (1,2), then applying f or g gives (0,2) or (2,1) respectively. Yet the relation missing only (0,1) and (1,0) qualifies. The intersection is not transitive. This tests the need for more than compatibility and reachability in §3. The example is a unary algebra, with no λ interpretation claimed.

## Replay

From the root with Python 3.12.4, then the pinned Lean 4.33.1 with one thread

```sh
python3.12 -B experiments/diagonal-chains/replay.py
cd formal
python3.12 -B ../experiments/diagonal-chains/replay.py --stdin | lake env lean --stdin
```

[Replay](../experiments/diagonal-chains/replay.py) has SHA-256 `289435ace4fc7c82f96e653ff10e7c9f9e1091fac83a53077733e5ac75046155`.

```
{"charts": 3276, "compatible": 4, "history": 9216}
'Pin.diagonal' depends on axioms: [propext, Quot.sound]
'Pin.strict' depends on axioms: [propext, Quot.sound]
```

**Finite checks PASS.** The two lists in (7) and the swap are checked through m = 6 on three values, allowing repetitions. The four qualifying relations above are found by enumeration. History input pairs are checked at two independent positions for products of two arbitrary self-maps of four points fixing 0 and 1.

**Lean stdin PASS.** Does the two-way reply give an equality of point terms in β without η or functional extensionality on λ-terms? `Pin.diagonal` checks it using the original two certificates and reply equalities. `Pin.strict` gives a unary arrow with no reverse from universal pin witnesses and a missing pin for the original pair. These check conditional implications. They do not construct the self-referential waits, verify the lifting or formalize the theorem for general paths.

**Resume.** A proof of infinitude by (1) needs two different actual fixed answers attainable at the same pin. Test why requiring a **single** equation for fixedness matters. A pair of simultaneous fixed equations can already have arbitrary finite common count, hence the same obstruction applies to that common set.
