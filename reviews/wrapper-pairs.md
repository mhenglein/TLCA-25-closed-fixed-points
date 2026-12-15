# Checks on wrapper pairs

15 December 2026 · [Proof](../notes/wrapper-pairs.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7737151293) · [Finite controls](../experiments/wrapper-pairs/trace.py) · [Output](../results/wrapper-pairs/trace.json)

## Review

Start with two answers differing by one wrapper and try to replay their fixedness proofs at a fresh parameter. Test whether a change must disappear to permit a meeting. Then impose the wrapper change on the preimages in [C010](../research/claims/C010.md), checking entry from all other inputs. Try to promote those predecessors to fixed points by changing the operator. Count returns even for arbitrary mixtures and test whether one closed term can make the necessary choices.

* In §1 the stream counterexample permits a shift by one despite permanent passive syntax. It would be invalid to recover the supplied digit by projecting through Q. Only a meeting test is available. The separate loop Z has the stronger cancellation property proved in [long-arguments](../notes/long-arguments.md#2-bounded-levels-and-cancellation).
* The [first lift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7737342863) used Ω itself instead of the outside Z. That works for the fibre count, but the hidden argument is then a permanent frame and can be seen by the Berarducci tree. With Z there is no such frame. Independent review checked disjointness of blocks, saturation and recognition of a leaf by search. Even though there is no assumed term decoding the payload of Z, it can be recomputed at each fixed point using the equation. This gives the individual candidate maps in §5.
* Another independent reading checked the return under a mixed word. The preceding input lies on a rotated word. Its first projection is forced by periodic cancellation at F. A point returning after a word with last mode i need not itself be **fixed** by mode i for a general F. It is periodic there. The full word's length determines the power tested at F.
* The proof uses the partition theorem with both block coordinates taken modulo β, including the dispatcher. A comparison of literal programs would be insufficient. The classifier can use one enumeration of all indices and words fixed before the actual dispatcher is built. The zero-based mode indices of §2 include 0. The extra indices in §4 are strictly positive.
* A final reading checked the full note, including the two different uses of a classifier. In §3 the obstruction concerns a total choice **of indices**, or a term constrained to choose everywhere. This qualification was made explicit. In §5 the choice on a finite input set is available on syntax by a finite table. On an arbitrary promise, a positive search through multivalued menus can depend on the written representative.
* The reduction at §5 is in both directions. There is no conclusion that all actual two-input instances admit closed selection. In §2 the equation H² x = H x has the larger count, while every mode has just one periodic class in the constant example.

## Finite checks

Run `python3.12 -B experiments/wrapper-pairs/trace.py` at the repository root, standard library only. For indices 0 through 5 and four payloads, the test computes the wrapper iterator, checks the three-step return in Z and projects each pair twice. It also checks the stream and prefix expansions at one shift. All 24 cases use the [two substitutions](../experiments/regular-separation/probe.py) by indices and by fresh names. There is no implementation of the general classifier in this script.

For an independent check of the word argument take two modes with disjoint ranges contained respectively in {0,1} and {2,3}. Enumerate all 256 pairs of tables. Compute recurrence once by positive transitive closure and again by explicitly applying all 30 nonempty words of length at most four. This suffices on these graphs because a shortest return has no repeated intermediate vertex. Check 8,320 rotations. Eight choices of tables, surjective projection onto two elements and base transformation pass the intertwining and exact kernel tests. All 240 resulting fixed-set comparisons pass. This is a small graph test only. The off-orbit infinite tree and β-class counts use the proof.

Without the kernel condition, the maps (0,0,0,0) and (2,2,3,3) give a mixed return at 2 missed by the union of the separate periodic sets. The return goes through 0. At 2 the second map alone advances to 3 and stays there.

## Lean

The question was whether exact cancellation on each fibre and rotation suffice to exclude entry and force uniqueness by last mode. In the following test, X and A are arbitrary sets of classes, I the modes, h their action, l the projection, f the base, p the union of returns and q the base periodic predicate. Data states exactly the hypotheses used in these two steps. The lift hypothesis supplies a periodic predecessor of the specified mode over each base value. In the ordinary proof it comes from the second-coordinate construction and rotation. Both declarations passed via stdin in formal/ with the pinned environment and one thread. Both printed no axiom dependencies. The test does not check the λ coding, the hypotheses themselves or the existence of a selector.

```lean
import Std
namespace Modes
variable {I X A : Type} {h : I → X → X} {l : X → A} {f : A → A}
  {p : X → Prop} {q : A → Prop}

structure Data (h : I → X → X) (l : X → A)
    (f : A → A) (p : X → Prop) (q : A → Prop) : Prop where
  maps : ∀ i x, l (h i x) = f (l x)
  seen : ∀ x, p x → q (l x)
  next : ∀ a, q a → q (f a)
  cancel : ∀ a b, q a → q b → f a = f b → a = b
  lift : ∀ i a, q a → ∃ z, p z ∧ l z = a ∧ ∃ t, p t ∧ h i t = z
  last : ∀ i j x y, h i x = h j y → i = j
  kernel : ∀ i x y, h i x = h i y ↔ x = y ∨ p x ∧ p y ∧ l x = l y
  ends : ∀ x, p x → ∃ i y, p y ∧ h i y = x

variable (d : Data h l f p q)
include d

theorem stays (x : X) (i : I) : p (h i x) ↔ p x := by
  constructor
  · intro a
    obtain ⟨j,y,b,e⟩ := d.ends _ a
    have := d.last _ _ _ _ e
    subst j
    rcases (d.kernel i y x).mp e with r|r
    · exact r ▸ b
    · exact r.2.1
  · intro a
    obtain ⟨z,c,u,t,r,g⟩ := d.lift i (f (l x)) (d.next _ (d.seen _ a))
    rw [← g,d.maps] at u
    have eq := d.cancel _ _ (d.seen t r) (d.seen x a) u
    have yz := (d.kernel i t x).mpr (.inr ⟨r,a,eq⟩)
    rwa [← yz,g]

theorem unique (i : I) (x y : X) (a : p x) (b : p y)
    (e : l (h i x) = l (h i y)) : h i x = h i y := by
  rw [d.maps,d.maps] at e
  exact (d.kernel i x y).mpr (.inr ⟨a,b,d.cancel _ _ (d.seen x a) (d.seen y b) e⟩)
#print axioms unique
#print axioms stays
end Modes
```
