# Checks for the count-preserving lift

16 December 2026 · [Argument](../notes/passive-recursion.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758891216) · local base f7d7c9c99e4f330b0680be94595b6b4e604e8207

**Result.** Ordinary proof, with one conditional implication checked on Lean stdin below. It concerns the entire periodic action in every theory and excludes finite rotation chains through zeros on the indicated lift. The arbitrary count question stays open. The obstruction to projections meeting a complete orbit does not prevent recovery on just periodic inputs.

## Adversarial checks

* Two independent readings of the forest step checked the level used in each subtraction, changes outside the image and agreement on intermediate payloads. Just following a single payload back from an equality need only give a finite list. Its identity can change. Scoring the whole forest permits a proof of reflection. The packet argument does not presume exactness in arbitrary theories.
* The original [two-test design](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759186407) used waits to certify zeros. An independent review found the simplification to general ground premises. This also removes the need to bootstrap two kinds of validity at once. It preserves a single J in all theories. Constant behavior in maximal consistent theories shows why universal cancellation would be false.
* A positive search can avoid a c.e. family of forbidden meetings. It cannot simply enumerate all true R comparisons. The revised test only schedules candidates and waits for invalidation. The reviews checked the sign q−p−j on redirects, (7) before the success of the tests, and a proposed final comparison scheduled before the relevant names merge. Such an early certificate cannot be true, since it would stop the active steps with the protected tags. A later, different certificate is harmless when the records are no longer active. The Π₂ test for Dβ prevents extending arbitrary avoidance to that level.
* The layer argument was checked from both the join and the syntax of reducts. The opened variable in a spine under a binder matters. The number of E operands can vary by binder. A child retains z even if there are temporary duplications. In (10) injectivity of P on closed inputs gives only a **closed** cancellation law. For (8) we used the explicit open proof in the [replication argument](../notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input), since the checked [axes declaration](../formal/FrontierResearch/Probes.lean#L344) quantifies over closed instances.
* Neither a finite set of effective changes nor the infinite complete orbits give new fixed points. The next test must use the simultaneous axis identities and a reason that the resulting class is fixed, or exclude another solution on the whole domain.

## Finite controls

With Python 3.12.4 run `python3.12 experiments/passive-recursion/trace.py` and compare stdout to the [saved JSON](../results/passive-recursion/control.json). The [code](../experiments/passive-recursion/trace.py) checks every single contraction by both [de Bruijn](../experiments/regular-separation/probe.py) and [named](../experiments/fixed-descent/control.py) substitution. The release is tested on 27 pairs including open fields, with a negative check for a free name in place of a pair. Total 111 contractions. The layer test enumerates all reductions to depth six for one transient duplication containing a second E E, with 665 syntactic states and 1,863 contractions. This does not test all possible contexts.

The finite graph test independently compares packets to directly activating a requested link on agreement of its two fields. With three instructions in a path, two bits per side and all six comparisons there are 24,576 tests. There were zero discrepancies and 10,128 when the packet addresses were dropped. No randomness or claim of an unbounded search. SHA-256 values of the script, JSON and two substitution dependencies in that order

    1c0a3a60b7f1dc616cf85a8783941413bb8d9f74bed0413f8079f931a2c47a0c
    eeee0845c19e86de6268bbbb9c44556dfcf0777e33111e8bdfbf026b2917f76a
    d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
    1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f

## Lean stdin

Question · Does a single premise suffice for all extensions, and can the packet factorization imply contraction without assuming reflection or decidability of the theory? With the pinned Lean 4.33.1, one thread, run `lake env lean --stdin` in `formal/` with the following input. PASS. The axiom report for `everyTheory` was `[propext, Quot.sound]`.

The conclusion quantifies over [Theory and Gen](../formal/FrontierResearch/RawChange/Ground.lean#L12) on closed terms and the actual [unary Calls](../formal/FrontierResearch/CongruenceFeedback/Guard.lean#L13). The packet premise asks for a common closed decoder D at the two sides of one premise. In the ordinary construction this is the classifier on the given address with the final field left as argument. The test does not construct that classifier, check the tuple generalization or certify the orbit results.

```lean
import FrontierResearch.CongruenceFeedback.Guard
namespace FrontierResearch
open T RawChange.Ground CongruenceFeedback.Guard
open Injective (box fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {g r : Rel} {a b c d p q x y J : Closed}

def plusOne (g : Rel) (p q : Closed) : Rel :=
  Gen (fun x y => g x y ∨ (x = p ∧ y = q))

theorem liftOne (s : Theory r) (w : r p q)
    (t : ∀ {x y}, g x y → r x y) (e : plusOne g p q a b) : r a b := by
  refine least s ?_ e
  rintro _ _ (f | ⟨rfl,rfl⟩)
  · exact t f
  · exact w

theorem combine (m : plusOne g a b x y) (n : plusOne g c d p q) :
    plusOne g (box a c) (box b d) x y ∧ plusOne g (box a c) (box b d) p q := by
  let s := generated (fun x y => g x y ∨ (x = box a c ∧ y = box b d))
  have w : plusOne g (box a c) (box b d) (box a c) (box b d) :=
    .add (.inr ⟨rfl,rfl⟩)
  exact ⟨liftOne s (along s (s.apply w (hold s _)) (fstBox _ _) (fstBox _ _))
           (fun h => .add (.inl h)) m,
         liftOne s (along s (s.apply w (hold s _)) (sndBox _ _) (sndBox _ _))
           (fun h => .add (.inl h)) n⟩

theorem compactOne (s : Theory r) (e : Gen (fun x y => g x y ∨ r x y) a b) :
    ∃ p q, r p q ∧ plusOne g p q a b := by
  induction e with
  | base e => exact ⟨_,_,s.base e,.base e⟩
  | add e =>
    rcases e with l | h
    · exact ⟨a,a,hold s _,.add (.inl l)⟩
    · exact ⟨_,_,h,.add (.inr ⟨rfl,rfl⟩)⟩
  | flip _ ih =>
    obtain ⟨_,_,h,k⟩ := ih
    exact ⟨_,_,h,.flip k⟩
  | chain _ _ i j =>
    obtain ⟨_,_,h,k⟩ := i
    obtain ⟨_,_,u,v⟩ := j
    exact ⟨_,_,boxEq s h u,.chain (combine k v).1 (combine k v).2⟩
  | apply _ _ i j =>
    obtain ⟨_,_,h,k⟩ := i
    obtain ⟨_,_,u,v⟩ := j
    exact ⟨_,_,boxEq s h u,.apply (combine k v).1 (combine k v).2⟩

def packets (J : Closed) :=
  ∀ x y p q, plusOne (Calls J x y) p q x y → ∀ H,
    ∃ D, Beta (J ·ₗ (H ·ₗ x)) (D ·ₗ p) ∧ Beta (J ·ₗ (H ·ₗ y)) (D ·ₗ q)

theorem everyTheory (h : packets J) (s : Theory r)
    (e : Gen (fun a b => Calls J x y a b ∨ r a b) x y) : r x y := by
  obtain ⟨p,q,u,v⟩ := compactOne s e
  refine liftOne s u ?_ v
  rintro _ _ ⟨H,rfl,rfl⟩
  obtain ⟨D,i,j⟩ := h x y p q v H
  exact along s (context s D u) i.symm j.symm

#print axioms everyTheory
end FrontierResearch
```
