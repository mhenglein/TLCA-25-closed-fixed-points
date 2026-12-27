# bridge.lean

Historical Lean input for hourly/20261226-2316/phase. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Phase

-- A finite cycle of symbols is indexed by residues below m.
def segment (m : Nat) (z : Nat → Bool) (start : Nat) (w : List Bool) : Prop :=
  ∀ i (hi : i < w.length), w[i] = z ((start+i)%m)

def allowedPrefix (m : Nat) (z : Nat → Bool) (w : List Bool) : Prop :=
  segment m z 0 w

theorem prefixClosed {m : Nat} {z : Nat → Bool} (t v : List Bool)
    (h : allowedPrefix m z (t ++ v)) : allowedPrefix m z t := by
  intro i hi
  have r := h i (by simp; omega)
  rw [List.getElem_append_left hi] at r
  exact r

theorem suffixMatch {m : Nat} {z : Nat → Bool} (t v : List Bool)
    (h : allowedPrefix m z (t ++ v)) : segment m z (t.length % m) v := by
  intro i hi
  have r := h (t.length+i) (by simp; omega)
  simpa only [List.getElem_append_right (Nat.le_add_right t.length i),
    Nat.add_sub_cancel_left, Nat.zero_add, Nat.mod_add_mod] using r

variable {X U : Type}
-- The edge starts just AFTER the matched segment, removing that segment.
def certificate (m : Nat) (z : Nat → Bool) (a : U → W X) (dest : U → X)
    (P : X → Nat → Nat) : Prop :=
  ∀ (u : U) (l : Nat), l < m → ∀ v x, Path (a u) v x → segment m z l v →
    v.length + P x ((l+v.length)%m) ≤ 8 + P (dest u) l

def potential (m : Nat) (P : X → Nat → Nat) (x : X) (s : List Bool) :=
  P x (s.length % m)

theorem graphToWord {m K : Nat} (hm : 0 < m) (z : Nat → Bool)
    (a : U → W X) (dest : U → X) (P : X → Nat → Nat)
    (hp : ∀ x l, l < m → P x l ≤ K) (hc : certificate m z a dest P) :
    (∀ x s, potential m P x s ≤ K) ∧
    (∀ u t v x, allowedPrefix m z (t ++ v) → Path (a u) v x →
      v.length + potential m P x (t ++ v) ≤ 8 + potential m P (dest u) t) := by
  constructor
  · intro x s
    exact hp _ _ (Nat.mod_lt _ hm)
  · intro u t v x h f
    have e := hc u (t.length % m) (Nat.mod_lt _ hm) v x f (suffixMatch t v h)
    simpa only [potential, List.length_append, Nat.mod_add_mod] using e

#print axioms graphToWord
#print axioms prefixClosed
end Phase

```
