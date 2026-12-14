import FrontierResearch.AnchorRows.Orbit

/-! Any replacement forces all ordered output blocks already on the extra list. -/
namespace FrontierResearch.AnchorRows.Coverage
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Orbit Invariant RawChange.Ground
open ZeroReturn.Search (Avoid union avoidable miss)
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {g : Rule} {p q : Pair} {X Y : Closed}

def lists (g : Rule) (p : Pair) := ∃ X t, g X t ∧ E p t
def rawAt (z : Closed) : Pair := (Injective.fst z,Injective.snd z)

structure Searches (c : Stages.Data) (g : Rule) : Prop where
  listed : Histories.Search (fun z => lists g (rawAt z))
  flipped : Histories.Search (fun z => lists g (rawAt z).swap)
  orbit : ∀ p, Histories.Search (fun z => Same Passive p (rawAt z))
  touches : ∀ p, Histories.Search (Orbit.change c g p)

theorem coded (e : Beta X (box p.1 p.2)) : E (rawAt X) p :=
  .inl ⟨(Beta.app e .refl).trans (Injective.fstBox _ _),
    (Beta.app e .refl).trans (Injective.sndBox _ _)⟩

theorem carries (e : E p q) (a : lists g q) : lists g p := by
  obtain ⟨_,_,h,k⟩ := a
  exact ⟨_,_,h,transE e k⟩

theorem protect (a : ¬ lists g p) (u : Searches c g) :
    Avoid (fun z => lists g (rawAt z) ∨ lists g (rawAt z).swap) := by
  apply union
  · exact avoidable u.listed (box p.1 p.2) fun _ h k => a (carries (flipE (coded h)) k)
  · exact avoidable u.flipped (box p.2 p.1) fun _ h k =>
      a (carries (pairRelReverse (flipE (coded (p := p.swap) h))) k)

theorem erased (h : ¬ (lists g p ∨ lists g p.swap)) : ¬ Touched g Beta p := by
  rintro ⟨_,_,w,k⟩
  rcases actual k with l|l
  · exact h (.inl ⟨_,_,w,l⟩)
  · exact h (.inr ⟨_,_,w,pairRelReverse l⟩)

theorem survives (e : Same Passive p q) : TheoryReturn.Wide.color p = TheoryReturn.Wide.color q := by
  induction e with
  | base e => exact TheoryReturn.Wide.respect e
  | swap p => exact (TheoryReturn.Wide.reverse p).symm
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | @raw u v l r =>
    have keep {u v : Pair} (l : Passive u.1 v.1) (r : Passive u.2 v.2)
        (t : TheoryReturn.Wide.selected u) : TheoryReturn.Wide.selected v := by
      rcases t with h|h
      · exact .inl ⟨exactWitness (.chain (.flip l) (.base h.1)),
          exactWitness (.chain (.flip r) (.base h.2))⟩
      · exact .inr ⟨exactWitness (.chain (.flip l) (.base h.1)),
          exactWitness (.chain (.flip r) (.base h.2))⟩
    exact congrArg Links.mark (propext ⟨keep l r,keep (.flip l) (.flip r)⟩)

theorem distinct : ¬ Same Passive diag transposed := by
  intro k
  have a : ¬ TheoryReturn.Wide.selected diag := fun h => notDiagonal h .refl
  have b : TheoryReturn.Wide.selected transposed := .inl ⟨.refl,.refl⟩
  have e := survives k
  simp [TheoryReturn.Wide.color,Links.mark,a,b] at e

theorem proper (p : Pair) (s : Searches c g) : Avoid (fun z => Same Passive p (rawAt z)) := by
  have v : ∃ w, ¬ Same Passive p w := by
    by_cases a : Same Passive p diag
    · exact ⟨transposed,fun h => distinct (a.symm.trans h)⟩
    · exact ⟨diag,a⟩
  obtain ⟨w,u⟩ := v
  exact avoidable (s.orbit p) (box w.1 w.2) fun _ e h => u (h.trans (.base (coded e)))

theorem twoMisses (s : Searches c g) (a : ¬ lists g p) :
    ∃ u v, ¬ Touched g Beta u ∧ ¬ Touched g Beta v ∧ ¬ Same Passive u v := by
  have w := protect a s
  obtain ⟨x,h⟩ := miss w
  obtain ⟨y,b⟩ := miss (union w (proper (rawAt x) s))
  exact ⟨rawAt x,rawAt y,erased h,erased (fun k => b (.inl k)),fun k => b (.inr k)⟩

theorem exclude (t : Table.Tape c g) (m : Marks c) (s : Searches c g) (a : ¬ lists g p) :
    ∃ u v z, OpenLabels.Wait.Zero z ∧ ¬ Answers c u v (probe z) := by
  obtain ⟨u,v,l,r,w⟩ := twoMisses s a
  exact ⟨u,v,conflict t m l r (s.touches u) (s.touches v) w⟩

def Local (c : Stages.Data) :=
  ∀ p q z, OpenLabels.Wait.Zero z → Answers c p q (probe z)

theorem coverage (t : Table.Tape c g) (m : Marks c) (s : Searches c g)
    (h : Local c) (p : Pair) : lists g p := by
  apply Classical.byContradiction
  intro a
  obtain ⟨u,v,z,k,b⟩ := exclude t m s a
  exact b (h u v z k)

theorem necessary (t : Table.Tape c g) (m : Marks c) (s : Searches c g)
    (r : Retracts (C c) X) (p : Pair) : lists g p := by
  obtain ⟨_,_,h⟩ := Projection.necessary r
  exact coverage t m s (fun a b z _ => underLaws h a b (probe z)) p

end FrontierResearch.AnchorRows.Coverage
