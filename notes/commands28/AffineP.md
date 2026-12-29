# Affine special case · Lean input

28 December 2026 · [Reproduction](row-replay.md)

Independent check of the side condition only. Superseded for this count by [the direct proof](TripleCount.md).

SHA-256 `ec03de3628f8d131bd6d6966d0c590053cbd0651e349adea551d000af3bc8099`

```lean
import FrontierResearch.AffineIterates
import FrontierResearch.Injective

namespace FrontierResearch.OwnBuildAffine
open T Factor Affine AffineIterates
local infixl:70 " ·ₗ " => T.app

def Hc (c : Closed) : Closed :=
  lam (lam (var none ·ₗ
    ren (fun e : Empty => some (some e)) (const (const (const c))) ·ₗ
    var (some none)))

def c0 : Closed := lam (var none ·ₗ I ·ₗ I)

theorem c0Body : Affine.Body c0 := by
  unfold c0
  simp [Affine.Body, Affine.count, Affine.top, Affine.extend, Factor.I]

theorem HcWithin : AffineIterates.Within (Hc c0) := by
  have constBody : ∀ m : Closed, Affine.Body m → Affine.Body (const m) := by
    intro m hm
    unfold const
    constructor
    · rw [Affine.fresh]
      exact Nat.zero_le _
    · exact hm.rename _
  have h1 : Affine.Body (const c0) := constBody c0 c0Body
  have h2 : Affine.Body (const (const c0)) := constBody _ h1
  have h3 : Affine.Body (const (const (const c0))) := constBody _ h2
  unfold Hc AffineIterates.Within
  constructor
  · have hzero : Affine.count (Affine.extend 0 Affine.top)
        (ren (fun e : Empty => some (some e)) (const (const (const c0)))) = 0 := by
      rw [Affine.countRen]
      have e : (fun x : Empty => Affine.top (some x)) = (fun _ => 0) := by
        funext x
        simp [Affine.top, Affine.extend]
      simp only [Affine.extend]
      rw [e]
      exact Affine.zero _
    simp only [Affine.count, Affine.extend, Nat.zero_add]
    rw [hzero]
    simp [Affine.top, Affine.extend]
  · apply AffineIterates.Outer.more
    apply AffineIterates.Outer.body
    have hren : Affine.Body
        (ren (fun e : Empty => some (some e)) (const (const (const c0)))) := h3.rename _
    exact ⟨⟨trivial, hren⟩, trivial⟩

end FrontierResearch.OwnBuildAffine
```
