import FrontierResearch.TheoryReturn.Anchors
import FrontierResearch.RawChange.Patterns

/-! Raw pairs modulo the C016 kernel in a theory below Passive. -/
namespace FrontierResearch.LabelFibers.Fiber
open T SwapLabels RawChange.Ground RawChange.Patterns SuffixReturn.Rules TheoryReturn.Anchors

abbrev Fiber (r : Rel) (p q : Pair) := Kernel r p.1 p.2 q.1 q.2
abbrev Coord (r : Rel) (p q : Pair) := r p.1 q.1 ∧ r p.2 q.2
abbrev SpecialAt (r : Rel) (p : Pair) := Special r p.1 p.2
abbrev BelowP (r : Rel) := ∀ {x y}, r x y → Passive x y

variable {p q t : Pair} {r s : Rel}

theorem widen (h : ∀ {x y}, r x y → s x y) (e : Fiber r p q) : Fiber s p q := by
  have u {a : Pair} (v : SpecialAt r a) : SpecialAt s a := by
    rcases v with v|v
    · exact .inl ⟨h v.1,h v.2⟩
    · exact .inr ⟨h v.1,h v.2⟩
  rcases e with k|k|k
  · exact .inl ⟨h k.1,h k.2⟩
  · exact .inr (.inl ⟨h k.1,h k.2⟩)
  · exact .inr (.inr ⟨u k.1,u k.2⟩)

theorem liftE (d : Theory r) (e : E p q) : Fiber r p q :=
  widen d.base (betaKernel.mpr e)

theorem sym (d : Theory r) (e : Fiber r p q) : Fiber r q p := by
  rcases e with h|h|h
  · exact .inl ⟨d.flip h.1,d.flip h.2⟩
  · exact .inr (.inl h.symm)
  · exact .inr (.inr h.symm)

theorem rev (d : Theory r) (e : Fiber r p q) : Fiber r p.swap q.swap := by
  have f {a : Pair} (v : SpecialAt r a) : SpecialAt r a.swap := by
    rcases v with v|v
    · exact .inr v.symm
    · exact .inl v.symm
  rcases e with h|h|h
  · exact .inl h.symm
  · exact .inr (.inl ⟨d.flip h.1,d.flip h.2⟩)
  · exact .inr (.inr ⟨f h.1,f h.2⟩)

theorem restore (k : BelowP r) (v : SpecialAt r p) : SpecialAt Beta p := by
  rcases v with v|v
  · exact .inl ⟨exactWitness (k v.1),exactWitness (k v.2)⟩
  · exact .inr ⟨exactWitness (k v.1),exactWitness (k v.2)⟩

theorem avoid (d : Theory r) (k : BelowP r) (h : SpecialAt r p) (v : r p.1 p.2) : False := by
  have u {x y : Closed} (a : r x (witness 0)) (b : r y (witness 1)) (z : r x y) : False :=
    Nat.zero_ne_one (separate (k (d.chain (d.flip a) (d.chain z b))))
  rcases h with h|h
  · exact u h.1 h.2 v
  · exact u h.2 h.1 (d.flip v)

theorem carryLeft (d : Theory r) (v : Coord r p q) (e : Fiber r q t) : Fiber r p t := by
  rcases e with h|h|h
  · exact .inl ⟨d.chain v.1 h.1,d.chain v.2 h.2⟩
  · exact .inr (.inl ⟨d.chain v.1 (d.chain h.1 (d.flip v.2)),h.2⟩)
  · refine .inr (.inr ⟨?_,h.2⟩)
    rcases h.1 with a|a
    · exact .inl ⟨d.chain v.1 a.1,d.chain v.2 a.2⟩
    · exact .inr ⟨d.chain v.1 a.1,d.chain v.2 a.2⟩

theorem join (d : Theory r) (k : BelowP r) (a : Fiber r p q) (b : Fiber r q t) : Fiber r p t := by
  rcases a with u|v|v
  · exact carryLeft d (q := q) u b
  · rcases b with u|w|w
    · exact sym d (carryLeft d (q := q) ⟨d.flip u.1,d.flip u.2⟩ (sym d (.inr (.inl v))))
    · exact .inr (.inl ⟨v.1,w.2⟩)
    · exact (avoid d k (p := q) w.1 v.2).elim
  · rcases b with u|w|w
    · exact sym d (carryLeft d (q := q) ⟨d.flip u.1,d.flip u.2⟩ (sym d (.inr (.inr v))))
    · exact (avoid d k (p := q) v.2 w.1).elim
    · exact .inr (.inr ⟨v.1,w.2⟩)

theorem single {i j : Nat} (ne : i ≠ j) (h : Fiber Passive p (witness i,witness j)) :
    E p (witness i,witness j) := by
  apply betaKernel.mp
  rcases h with v|v|v
  · exact .inl ⟨exactWitness v.1,exactWitness v.2⟩
  · exact (ne (separate v.2)).elim
  · exact .inr (.inr ⟨restore (fun x => x) (p := p) v.1,
      restore (fun x => x) (p := (witness i,witness j)) v.2⟩)

theorem different : ¬ Fiber Passive diag transposed := fun h =>
  mismatch (single Nat.zero_ne_one h)

end FrontierResearch.LabelFibers.Fiber
