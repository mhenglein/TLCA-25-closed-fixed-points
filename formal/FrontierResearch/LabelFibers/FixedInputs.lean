import FrontierResearch.LabelFibers.Limits

/-! Sharp bounds for each pair of specified slot inputs, with no restriction on their entries. -/
namespace FrontierResearch.LabelFibers.FixedInputs
open T Slots SwapLabels RawChange.Ground SuffixReturn.Rules Fiber Move Catalog Limits
open ZeroReturn.Sequence (Universal)
open ZeroReturn.Probes (probe)
open Injective (fst snd)
open Equations (Extend)

variable {C X Y a b u v U V : Closed} {p q t : Pair} {w : Nat → Closed}

def Fits (C X Y : Closed) (p q : Pair) :=
  ∀ i j, ∃ t, Proof C (enc i j) X t p ∧ Proof C (enc i j) Y t q

def Single (C X Y : Closed) (p q : Pair) :=
  ∃ M, Global.Labels C M ∧ NameAt C M X p ∧ NameAt C M Y q

def Often (w : Nat → Closed) (C X Y : Closed) :=
  ∀ n, ∃ i ≥ n, Probe.Local C (probe (w i)) X ∧ Probe.Local C (probe (w i)) Y

theorem toSingle (h : Joint C X Y p q) : Single C X Y p q := by
  obtain ⟨M,_,f,l,r⟩ := h
  refine ⟨M,?_,l.1,r.1⟩
  intro x y
  obtain ⟨t,u,_⟩ := f (enc x y)
  exact ⟨t,u⟩

theorem fits (h : Single C X Y p q) : Fits C X Y p q := by
  obtain ⟨_,f,l,r⟩ := h
  intro i j
  obtain ⟨t,m⟩ := f i j
  exact ⟨t,oneProof m l,oneProof m r⟩

theorem oneEquation (z : Closed)
    (l : Fiber (Extend (probe z) (enc a b)) t p)
    (r : Fiber (Extend (probe z) (enc u v)) t q) :
    Fiber (Double z (enc a b) (enc u v)) p q := by
  obtain ⟨i,j⟩ := included (x := z) (enc a b) (enc u v)
  exact Fiber.join (generated _) (Limits.passive _ _ _ _ _)
    (Fiber.sym (generated _) (Fiber.widen (fun e => mono (generated _) i e) l))
    (Fiber.widen (fun e => mono (generated _) j e) r)

theorem bound (m : Universal w) (s : Often w C (enc a b) (enc u v))
    (h : Fits C (enc a b) (enc u v) p q) : Fiber (Extend (enc a b) (enc u v)) p q := by
  obtain ⟨N,d⟩ := pairLimit m a b (enc u v) p q
  obtain ⟨i,j,l,r⟩ := s N
  obtain ⟨t,e,f⟩ := h (fst (w i)) (snd (w i))
  exact (d i j).mp (oneEquation (w i) (t := t) (l e) (r f))

theorem sharp (h : Realizes 1 C) (m : Universal w) (s : Often w C (enc a b) (enc u v)) :
    (Span (Joint C (enc a b) (enc u v)) p q ↔ Fiber (Extend (enc a b) (enc u v)) p q) ∧
    (Span (Single C (enc a b) (enc u v)) p q ↔ Fiber (Extend (enc a b) (enc u v)) p q) ∧
    (Span (Fits C (enc a b) (enc u v)) p q ↔ Fiber (Extend (enc a b) (enc u v)) p q) := by
  have k : BelowP (Extend (enc a b) (enc u v)) := Erase.inside ⟨a,b,u,v⟩
  have x := lower (p := p) (q := q) h k
  have j := includeSpan (p := p) (q := q) (e := Joint C (enc a b) (enc u v))
    (f := Single C (enc a b) (enc u v)) toSingle
  have t := includeSpan (p := p) (q := q) (e := Single C (enc a b) (enc u v))
    (f := Fits C (enc a b) (enc u v)) fits
  have g := cap (p := p) (q := q) (e := Fits C (enc a b) (enc u v)) (generated _) k
    (fun e => bound m s e)
  exact ⟨⟨fun e => g (t (j e)),x⟩,⟨fun e => g (t e),fun e => j (x e)⟩,
    ⟨g,fun e => t (j (x e))⟩⟩

theorem common {c : Stages.Data} (s : Schedule c) (m : Universal w) (a b u v : Closed) :
    Often w (LiteralReturn.op c 0) (enc a b) (enc u v) :=
  fun n => ⟨n,Nat.le_refl _,Probe.reads s (m.1 n) _ _,Probe.reads s (m.1 n) _ _⟩

theorem explicit {c : Stages.Data} (s : Schedule c) (h : Realizes 1 (LiteralReturn.op c 0)) :
    Span (Fits (LiteralReturn.op c 0) (enc a b) (enc u v)) p q ↔
    Fiber (Extend (enc a b) (enc u v)) p q := by
  obtain ⟨_,m⟩ := ZeroReturn.Sequence.sequence
  exact (sharp h m (common s m a b u v)).2.2

theorem obstruction (m : Universal w)
    (d : ¬ Fiber (Extend (enc a b) (enc u v)) p q) :
    ∃ N, ∀ i ≥ N, ∀ t : Pair, ¬ (Fiber (Extend (probe (w i)) (enc a b)) t p ∧
      Fiber (Extend (probe (w i)) (enc u v)) t q) := by
  obtain ⟨N,e⟩ := pairLimit m a b (enc u v) p q
  exact ⟨N,fun i j _ g => d ((e i j).mp (oneEquation _ g.1 g.2))⟩

theorem violation (m : Universal w) (d : ¬ Fiber Passive p q)
    (h : Fits C (enc a b) (enc u v) p q) :
    ∃ N, ∀ i ≥ N, (∃ t, Proof C (probe (w i)) (enc a b) t p ∧
      ¬ Fiber (Extend (probe (w i)) (enc a b)) t p) ∨
    (∃ t, Proof C (probe (w i)) (enc u v) t q ∧
      ¬ Fiber (Extend (probe (w i)) (enc u v)) t q) := by
  have k : BelowP (Extend (enc a b) (enc u v)) := Erase.inside ⟨a,b,u,v⟩
  obtain ⟨N,o⟩ := obstruction (p := p) (q := q) (a := a) (b := b) (u := u) (v := v) m
    (fun e => d (widen k e))
  refine ⟨N,?_⟩
  intro i j
  obtain ⟨t,l,r⟩ := h (fst (w i)) (snd (w i))
  by_cases e : Fiber (Extend (probe (w i)) (enc a b)) t p
  · exact .inr ⟨t,r,fun v => o i j t ⟨e,v⟩⟩
  · exact .inl ⟨t,l,e⟩

end FrontierResearch.LabelFibers.FixedInputs
