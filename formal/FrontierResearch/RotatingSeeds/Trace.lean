import FrontierResearch.RotatingSeeds.Forced
import FrontierResearch.RotatingSeeds.Origin

/-! The input records one simultaneous substitution at every layer,
including the histories of the open body's and the arguments' binders.
The conclusion reconstructs the full unlabelled row. -/
namespace FrontierResearch.RotatingSeeds.Trace
open Shell Tree Tracks
set_option autoImplicit false

structure Stream where
  term : Nat → Nat → Tree Unit
  body : Nat → Tree (Option Nat)
  close : T (Option Nat) → T Unit

def program (s : Stream) : Forced.Program where
  term t := erase (s.term t)
  body t := plain (s.body t)
  close := s.close

def data (c : Nat) (s : Stream) : Data where
  history t r := top (s.term t r)
  source t r :=
    let a := top (s.term (t+1) r) 0
    if a.height < t+c+a.param then none else some a.param

structure Steps (n c : Nat) (s : Stream) : Prop where
  op : ∀ t, plain (s.term t 0) = s.close (plain (s.body t))
  range : ∀ t, valid n (s.body t)
  previous : ∀ t, prior c t (s.body t)
  args : ∀ t j, 1 ≤ j → j ≤ n → prior c t (s.term t j)
  move : ∀ t, fill c t (s.term t) (s.body t) = app (var ()) (row (s.term (t+1)) n)

variable {c n : Nat} {s : Stream}

theorem roots (p : Steps n c s) : Roots n c (data c s) := by
  intro t r h
  by_cases a : old c t (top (s.term (t+1) r) 0)
  · exact .inl a
  obtain ⟨_,_,_,j,i,b,_,_,g,f⟩ := Origin.output (p.range t) (p.previous t) (p.args t) (p.move t) h a
  exact .inr ⟨j,i,b,by simp [data,g,newAt],g,f⟩

theorem bound {b : Tree (Option Nat)} {k : Nat} {v : T (Option Nat)}
    (h : valid n b) (e : plain b = T.app (.var (some k)) v) : 1 ≤ k ∧ k ≤ n := by
  cases b with
  | var | lam => cases e
  | app u w =>
    have g := (T.app.inj e).1
    cases u with
    | var x =>
      cases g
      exact h.1
    | lam | app => cases g

theorem run (p : Steps n c s) : Forced.Run n (data c s) (program s) where
  op := p.op
  step t := by
    have e := congrArg plain (p.move t)
    rw [eraseFill,plain,eraseRow] at e
    exact e
  bound t _ _ e := bound (p.range t) e
  copy t r j b q := by
    by_cases a : old c t (top (s.term (t+1) r) 0)
    · unfold old at a
      simp [data,a] at q
    obtain ⟨g,u,e,k,_,_,x,l,h,_⟩ :=
      Origin.output (p.range t) (p.previous t) (p.args t) (p.move t) b a
    simp [data,h,newAt] at q
    subst j
    exact ⟨l,_,_,e,x⟩

theorem recognized (p : Steps n c s) (d : Readout n c (data c s)) (t : Nat) :
    plain (row (s.term t) n) = Spine.row (fun _ => s.close (Spine.pattern n)) n := by
  rw [eraseRow]
  exact Forced.forced (run p) (roots p) d t

end FrontierResearch.RotatingSeeds.Trace
