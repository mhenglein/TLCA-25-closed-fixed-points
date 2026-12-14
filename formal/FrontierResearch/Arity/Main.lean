import FrontierResearch.Arity.Partner
import FrontierResearch.Arity.Support

/-! Without a partner, some binary tree of depth k involves at least
    k+1 distinct essential leaves. The same operation is used across each level. -/
namespace FrontierResearch.Arity.Main
open T SwapLabels MixedGrid.Graph MixedGrid.Packing Masks Labels Support
variable {C U V G : Closed}

/-- The path to a leaf records the left or right choice at each level. -/
def Path : List Bool → Type
  | [] => Unit
  | _ :: w => Bool × Path w

theorem finite (w : List Bool) : ∃ l : List (Path w), ∀ i, i ∈ l := by
  induction w with
  | nil => exact ⟨[()], fun i => List.mem_cons.mpr (Or.inl rfl)⟩
  | cons _ w ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨_,cover l h⟩

/-- A word chooses either m or its conjugate at each successive level. -/
noncomputable def eval (r : Realizes 1 C) (t : Splits C U V) :
    (w : List Bool) → (Path w → S C) → S C
  | [] => fun x => x ()
  | false :: w => node (m r t) (eval r t w)
  | true :: w => node (Dual (star r) (m r t)) (eval r t w)

theorem diagonal (r : Realizes 1 C) (t : Splits C U V) (w : List Bool) (x : S C) :
    eval r t w (fun _ => x) = x := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · change m r t (eval r t w (fun _ => x)) (eval r t w (fun _ => x)) = x
      rw [ih,diag]
    · change Dual (star r) (m r t) (eval r t w (fun _ => x)) (eval r t w (fun _ => x)) = x
      rw [ih,other]

theorem step (r : Realizes 1 C) (t : Splits C U V)
    (bad : ¬ MixedGrid.Graph.Partner C (Partner.candidate U V))
    (w : List Bool) (k : Nat) (e : Many (eval r t w) k) :
    ∃ b, Many (eval r t (b :: w)) (k+1) := by
  let H := eval r t w
  let repeats (f : S C → S C → S C) :=
    ∃ i, Essential (node f H) (true,i) ∧ Essential (node f H) (false,i)
  by_cases a : repeats (m r t)
  · exact ⟨false,grow (diag r t) e a⟩
  by_cases b : repeats (Dual (star r) (m r t))
  · exact ⟨true,grow (other r t) e b⟩
  obtain ⟨_,p⟩ := Support.split (finite w) (diag r t) a
  obtain ⟨_,q⟩ := Support.split (finite w) (other r t) b
  exact (bad (Partner.partner r t (diagonal r t w) p q)).elim

theorem unbounded (r : Realizes 1 C) (t : Splits C U V)
    (bad : ¬ MixedGrid.Graph.Partner C (Partner.candidate U V)) (k : Nat) :
    ∃ w, w.length = k ∧ Many (eval r t w) (k+1) := by
  induction k with
  | zero =>
    obtain ⟨a,b,e⟩ := proper r
    refine ⟨[],rfl,[()],rfl,(by change ([()] : List Unit).Nodup; simp),fun i _ => ?_⟩
    refine ⟨fun _ => tag C (a,b),fun _ => tag C (b,a),fun j ne => (ne rfl).elim,?_⟩
    exact fun eq => e (Quotient.exact (show tag C (a,b) = tag C (b,a) from eq))
  | succ k ih =>
    obtain ⟨w,d,e⟩ := ih
    obtain ⟨b,v⟩ := step r t bad w _ e
    exact ⟨b :: w,by simp [d],v⟩

/-- The alternative concerns just one explicit candidate. A different
    partner could coexist with unbounded essential arities. -/
theorem alternative (r : Realizes 1 C) (h : Corrects C G) :
    ∃ U V, ∃ t : Splits C U V,
      MixedGrid.Graph.Partner C (Partner.candidate U V) ∨
      ∀ k : Nat, ∃ w, w.length = k ∧ Many (eval r t w) (k+1) := by
  obtain ⟨U,V,t⟩ := MixedGrid.Packing.split h
  exact ⟨U,V,t,Classical.or_iff_not_imp_left.mpr (unbounded r t)⟩

end FrontierResearch.Arity.Main
