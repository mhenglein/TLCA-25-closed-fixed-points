import FrontierResearch.SuffixReturn.Compare

/-! Each match gives a calculation with the two temporary equations.
    A whole mark cannot span two data if the original pairs differ. -/
namespace FrontierResearch.SuffixReturn.Bridge
open T Stages Slots LiteralReturn SwapLabels Projection Rules Mark
open Bohm (closedIn closedSelf)
local infixl:70 " ·ₗ " => T.app
variable {probe : Probe} {A : Type} {m n a b u v : T A} {i : Pair} {X Y : Closed}

theorem shapeBeta (g : Shape a b m) : Beta m (enc a b) := by
  obtain ⟨_,l,t⟩ := g.finish
  obtain ⟨x,y,e⟩ := t.convert
  have h := l.sound.trans e
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,_,f,s,r⟩ := g.follow p
  obtain ⟨_,_,d,k,w⟩ := (Shape.raw x y).follow q
  obtain ⟨rfl,rfl⟩ := r.det w rfl
  exact h.trans (encCongr (d.sound.trans f.sound.symm) (k.sound.trans s.sound.symm))

theorem rowStep (g : Row probe a b u v) :
    Change probe.setup probe.l probe.r (enc a b) (enc u v) := by
  obtain ⟨l,r,i,t,x,y⟩ := g
  have h : Change probe.setup probe.l probe.r
      (closedIn (mixed probe.setup probe.l probe.r) : T A) (closedIn (datum probe.setup i)) := by
    rcases t with rfl | rfl
    · exact .left
    · exact .right
  exact .trans (.beta (encCongr l.2 r.2)) (.trans h (.beta (encCongr x.2.symm y.2.symm)))

theorem directedStep (g : Directed probe a b u v) :
    Change probe.setup probe.l probe.r (enc a b) (enc u v) := by
  rcases g with h | h
  · exact rowStep h
  · exact .trans (.beta (swap b a).symm)
      (.trans (.app (.beta .refl) (rowStep h)) (.beta (swap v u)))

theorem matched (h : Match probe m n) : Change probe.setup probe.l probe.r m n := by
  induction h with
  | v => exact .beta .refl
  | abs _ i => exact .abs i
  | ap _ _ i j => exact .app i j
  | mark l r t =>
    apply Change.trans (.beta (shapeBeta l))
    apply Change.trans _ (.beta (shapeBeta r).symm)
    exact t.elim directedStep (fun e => (directedStep e).symm)

theorem changed (h : Meet probe X Y) : Change probe.setup probe.l probe.r X Y := by
  obtain ⟨_,_,l,r,t⟩ := h
  exact .trans (.beta l.sound) (.trans (matched t) (.beta r.sound.symm))

theorem closedCell (g : Cell probe i X) :
    Beta X (label (op probe.setup 0) i.1 i.2) := by
  have h := g.2
  rw [closedSelf] at h
  exact h

theorem hit {u v : Closed} (g : Directed probe X Y u v)
    (e : InRange (op probe.setup 0) (enc X Y))
    (h : Realizes 1 (op probe.setup 0)) (ne : ¬ E probe.l probe.r) : False := by
  apply mixedOutside h ne
  rcases g with ⟨l,r,_⟩ | ⟨l,r,_⟩
  · exact e.transport (encCongr (closedCell l).symm (closedCell r).symm)
  · exact (involution e).1.transport ((encCongr (closedCell l).symm (closedCell r).symm).trans
      (swap X Y).symm)

theorem literal (probe : Probe) (i : Pair) :
    Cell probe i (value probe.setup i.1 i.2) := by
  constructor
  · unfold value J
    rw [outBody]
    exact ⟨_,rfl⟩
  · rw [closedSelf]
    exact (labels _ _ _).symm

theorem input (M : Closed) (g : i = probe.l ∨ i = probe.r) :
    Meet probe (M ·ₗ mixed probe.setup probe.l probe.r) (M ·ₗ datum probe.setup i) := by
  have h : Row probe (value probe.setup probe.l.1 probe.l.2)
      (value probe.setup probe.r.2 probe.r.1)
      (value probe.setup i.1 i.2) (value probe.setup i.2 i.1) :=
    ⟨literal probe probe.l,literal probe probe.r.swap,i,g,literal probe i,literal probe i.swap⟩
  have t := Match.ap (Match.refl (probe := probe) M)
    (Match.mark (.raw _ _) (.raw _ _) (.inl (.inl h)))
  exact (show Meet probe _ _ from ⟨_,_,.refl,.refl,t⟩).change
    (.app .refl (encCongr (labels _ _ _).symm (labels _ _ _).symm))
    (.app .refl (outs _ _ _).symm)

end FrontierResearch.SuffixReturn.Bridge
