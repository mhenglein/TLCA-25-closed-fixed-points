# Checks on advancing a chain at every late address

19 December 2026 · [Issue and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7864501343) · [Proof](../notes/fresh-addresses.md) · [Replay](../experiments/fresh-addresses/replay.py)

Claimed on codex/tlca-25-20261214 at 35a7965c. The checkout advanced to 32703dcba077bcfa48f8b8d8cbfdcefe1b52e1a4 for the independent template certificate in #157. Those two new paths are disjoint from the claim. No change to the trial schedule or to a census result. The [unrestricted counting question](../research/problem.md) is **open**.

## Adversarial review

* An independent reader checked the literal two-front projection. After two fronts the continuing Ω occurs in the **second** child. In the residual of the introduced contraction the argument of η can already have lost some identities. It occurs once even then. Taking c=1 needs no ordinary initial front, and the two tests for the price of θ still distinguish I from K′. The supplied indices in the decoder slot must also be normalized.
* The same reader independently checked slow playback, the lengths 35 and 18, and the inert last operand in the negative tests. Order is asserted in each entry individually. The one contracted I I in b projects to a simultaneous step across different entries. The terms in the comparison have unbounded size as c varies. The ordinary family of trials can use padding, so its own addresses can far exceed c.
* A second reader checked the choice of minimum weak-head time on the tail and the orientation of the link. We use unboundedly many valid addresses and take ℓ strictly past the finished tree on the charged arm. Choosing the shortest guard by **address** would give no ordering of the remaining times after the guards. For (7) the target side takes one front and one back, and the continuing child meets the decoded back. No equality between the directed prices from the last stop Zⱼ and from its decoded result is assumed.
* That reader identified a gap in the first sharpness assertion. Directed prices can rise when reducing the **right** term. The initial open example gives the bound c at Wₙ, but can be matched one step earlier at the literal specialization, before the leading I I is contracted. The [new witness with a final K in the open update](../notes/fresh-addresses.md#literal-specialization) gives a free path from the literal instance to Wₙ. The reader also checked this repair. The repeated comparison and (6)–(7) concern the normalized fields throughout and do not use literal sharpness.

## Computation

With Python 3.12.4 from the checkout root use

```sh
python3.12 -B experiments/fresh-addresses/replay.py
```

The local test uses the actual stage, both children, the open and closed index calculations, and C = λu w.w u I in place of the full decoder. For each (c,i) it forms the deepest stage inside the two β applications, computes the projection in both directions and compares the ordered labelled endpoints. It checks every projected position against the prescribed *new* sequence on the stage, including the c payments at each print. The unchanged outer frames are omitted.

For the rotation test the register r is D D, where D = λd.⟨I Iᶜ,⟨I Iᶜ,d d⟩⟩ with separate operands. Use push(r)=⟨I,⟨I,I r⟩⟩ and Site(r)=I r. This has a single structural step followed by both chains. The test uses both sites, the shared substitution, literal controller applications, a passive first-field context and one rotation in each repetition. It checks through **two full cycles and one extra turn**, comparing the complete old child and each of the three projected groups per turn at each site. It also compares the two labelled endpoints of the cumulative rectangle at every prefix, reusing the previous rectangle. An earlier slower check rebuilding the projection from the beginning at each prefix gave the same cases and passed 8,324 elementary squares including repeats.

The [grid code](../experiments/key-projection/trace.py) checks both labelled endpoints of each elementary square. The [labelled step](../experiments/labelled-cut/trace.py) compares erasure with ordinary de Bruijn and fresh-name substitution. The initial implementation used the wrong association of the two children in the expected term, which failed the first shape assertion. It now has the older child applied to the tail under the newer one. The first test of the appended entry also tried to follow the variable tail in place of selecting its first field. The corrected test reads the pushed entry itself.

Output below gives c, i, specialization to I, length of π, then c, L and the final turn, then the totals (including both orientations).

```
[[1, 0, false, 18], [1, 0, true, 18], [2, 1, false, 20], [2, 1, true, 20], [4, 3, false, 24], [4, 3, true, 24]]
[[1, 3, 7], [2, 5, 11]]
{"contractions": 42560, "squares": 3800}
```

These are two complementary tests. Neither runs the self-referential printer or the full 35/18 comparison, verifies the negative tests, or decides a β-inequality. The lower bound and the universal residual statements are ordinary proofs.

SHA-256 of the replay and selected inputs

```
349685e9aa7628186744ba9222afdf7e39b5115ca2ec4980777a9cbccb36fd23  experiments/fresh-addresses/replay.py
77a998cccff78da1aab1e8486a4935aaef43710ce0c9a12c8b9bcca4fbce2cfd  experiments/activation-order/replay.py
d8b1f8af895e1dfe172b5b85ed1dadbb31a4181e51ef45751dcb8800c677f779  experiments/key-projection/trace.py
ea453ec4e5df95692d6fee02cfb290a10d7ed61d8b0cf7fc2e6890ff0f5526ae  formal/FrontierResearch/Directed/Delay.lean
```

## Focused Lean checks

Run from formal/ with the pinned Lean 4.33.1, revision 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

```sh
export LEAN_NUM_THREADS=1
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/fresh-addresses.md | lake env lean --stdin
```

Using the project's β relation, `advance` checks both open shifts (η is also the successor), `base` checks the specialization with c+i operands, and `pay` checks the endpoint before C. These reduction proofs do not count prices. The abstract `atEntry` checks the path order for all positions j<L and all numbers of shifts n. Its assumptions are the individual entry recurrence after unmasking and the push action on each edge, as established in the note. The interpretation of the edges, their residuals and the schedule of their groups stay outside Lean. Lean reports `propext` on base, with `Quot.sound` also on the other three checks.

```lean
import FrontierResearch.Directed.Delay
namespace FrontierResearch.FreshIndex
open T Factor Directed.Delay
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} (c i : Nat)
def eta (z : T A) := lam (ren some z ·ₗ var none ·ₗ I)
def theta (z : T A) := lam (chain i (ren some z ·ₗ chain c (var none)))
theorem extra (u : T A) : chain i u ·ₗ I = chain (i+1) u := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact ih (u ·ₗ I)
theorem add (u : T A) : chain i (chain c u) = chain (c+i) u := by
  induction c generalizing u with
  | zero => simp [chain]
  | succ c ih => rw [chain,ih,Nat.succ_add,chain]
theorem inside {u v : T A} (h : Red u v) : Red (chain i u) (chain i v) := by
  induction i generalizing u v with
  | zero => exact h
  | succ i ih => exact ih (.app h .refl)
theorem renChain (u : T A) (f : A → B) : ren f (chain i u) = chain i (ren f u) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => exact ih (u ·ₗ I)
theorem renEta (z : T A) (f : A → B) : ren f (eta z) = eta (ren f z) := by
  simp only [eta,ren,renRen]
  rfl
theorem renTheta (z : T A) (f : A → B) :
    ren f (theta c i z) = theta c i (ren f z) := by
  simp only [theta,ren,renChain,renRen]
  rfl
theorem atArg (z h : T A) : Red (theta c i z ·ₗ h) (chain i (z ·ₗ chain c h)) := by
  apply Red.trans Generator.fire
  simp only [subChain,sub,cancel,plug]
  exact .refl
theorem advance (z : T A) :
    Red (eta (theta c i z)) (theta c (i+1) z) ∧
    Red (theta c i (eta z)) (theta c (i+1) z) := by
  constructor
  · unfold eta
    rw [renTheta]
    apply Red.lam
    apply Red.trans (Red.app (atArg c i _ _) .refl)
    rw [extra]
    exact .refl
  · unfold theta
    rw [renEta]
    apply Red.lam
    apply inside
    apply Red.trans Generator.fire
    simp only [sub,cancel,plug]
    exact .refl
theorem base : Red (theta c i (I : T A)) (lam (chain (c+i) (var none))) := by
  unfold theta
  rw [← add]
  exact .lam (inside i Generator.fire)
theorem pay (z : T A) :
    Red (theta c i z ·ₗ I) (chain i (z ·ₗ I)) := by
  have clear : Red (chain c (I : T A)) I := by
    induction c with
    | zero => exact .refl
    | succ c ih =>
      rw [← extra]
      exact .trans (.app ih .refl) Generator.fire
  exact .trans (atArg c i z I) (inside i (.app .refl clear))
#print axioms advance
#print axioms base
#print axioms pay
end FrontierResearch.FreshIndex

namespace FreshCycle
variable {α : Type}
def path (edge : Nat → α) (j : Nat) : Nat → List α
  | 0 => []
  | n+1 => edge j :: path edge (j+1) n

theorem pushed (edge : Nat → α) (shift : α → α) (L : Nat)
    (act : ∀ j, shift (edge j) = edge (j+L)) (j n : Nat) :
    (path edge j n).map shift = path edge (j+L) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [path,path,List.map_cons,act,ih,show j+1+L = j+L+1 by omega]

theorem atEntry (edge : Nat → α) (shift : α → α) (L : Nat)
    (act : ∀ j, shift (edge j) = edge (j+L)) (R : Nat → Nat → List α)
    (init : ∀ j, j < L → R j 0 = [])
    (turn : ∀ n j, j < L → R j (n+1) = edge j ::
      (if j+1 < L then R (j+1) n else (R 0 n).map shift))
    (j n : Nat) (hj : j < L) :
    R j n = path edge j n := by
  induction n generalizing j with
  | zero => exact init j hj
  | succ n ih =>
    rw [turn n j hj,path]
    split
    · rename_i h
      rw [ih _ h]
    · rename_i h
      rw [ih 0 (by omega),pushed edge shift L act,show 0+L = j+1 by omega]

#print axioms atEntry
end FreshCycle
```
