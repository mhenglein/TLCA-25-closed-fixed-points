import FrontierResearch.FiniteInterpolation.Trial

/-! A cofinal choice of indices can stabilize every searchable question on the
    written maps. It need not be computable or strictly increasing. -/
namespace FrontierResearch.FiniteInterpolation.Thin
open T Factor Slots SwapLabels Projection Histories ZeroReturn.Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

def Late (T : Nat → Prop) := ∃ N, ∀ i ≥ N, T i

def Often (T : Nat → Prop) := ∀ N, ∃ i ≥ N, T i

theorem either (b : Nat → Prop) (T : Nat → Prop) (a : Often b) :
    ∃ d, Often d ∧ (∀ i, d i → b i) ∧
    ((∀ i, d i → T i) ∨ (∀ i, d i → ¬ T i)) := by
  by_cases e : Often (fun i => b i ∧ T i)
  · exact ⟨_,e,fun _ v => v.1,.inl fun _ v => v.2⟩
  refine ⟨fun i => b i ∧ ¬ T i,?_,fun _ v => v.1,.inr fun _ v => v.2⟩
  obtain ⟨k,h⟩ := Classical.not_forall.mp e
  intro j
  obtain ⟨i,l,v⟩ := a (j+k)
  exact ⟨i,by omega,v,fun t => h ⟨i,by omega,v,t⟩⟩

theorem thin (T : Nat → Nat → Prop) :
    ∃ s : Nat → Nat, (∀ i, i ≤ s i) ∧
    ∀ k, Late (fun i => T k (s i)) ∨ Late (fun i => ¬ T k (s i)) := by
  let State := {b : Nat → Prop // Often b}
  let step := fun (k : Nat) (b : State) => either b.val (T k) b.property
  let seq : Nat → State := Nat.rec
    (motive := fun _ => State)
    ⟨fun _ => True,fun i => ⟨i,by omega,trivial⟩⟩
    (fun k b => ⟨Classical.choose (step k b),(Classical.choose_spec (step k b)).1⟩)
  have down (k : Nat) (j : Nat) : (seq (k+1)).val j → (seq k).val j :=
    (Classical.choose_spec (step k (seq k))).2.1 j
  let s := fun i => Classical.choose ((seq i).property i)
  have w (i : Nat) : i ≤ s i ∧ (seq i).val (s i) :=
    Classical.choose_spec ((seq i).property i)
  have sub (k i : Nat) (e : k ≤ i) (j : Nat) : (seq i).val j → (seq k).val j := by
    induction e with
    | refl => exact id
    | step _ ih => exact fun d => ih (down _ _ d)
  refine ⟨s,fun i => (w i).1,?_⟩
  intro k
  have v (i : Nat) (e : i ≥ k+1) : (seq (k+1)).val (s i) :=
    sub _ _ e _ (w i).2
  rcases (Classical.choose_spec (step k (seq k))).2.2 with p | p
  · exact .inl ⟨k+1,fun i e => p _ (v i e)⟩
  · exact .inr ⟨k+1,fun i e => p _ (v i e)⟩

def Stable (q : Nat → Closed) := ∀ A, Histories.Search A →
  Late (fun i => A (q i)) ∨ Late (fun i => ¬ A (q i))

theorem settle (q : Nat → Closed) :
    ∃ s : Nat → Nat, (∀ i, i ≤ s i) ∧ Stable (fun i => q (s i)) := by
  obtain ⟨s,b,t⟩ := thin fun k i => accepts k (q i)
  refine ⟨s,b,?_⟩
  intro A a
  obtain ⟨k,rfl⟩ := compiled a
  exact t k

universe u

theorem finite {α : Type u} {T : α → Nat → Prop} (l : List α)
    (a : ∀ j ∈ l, Late (T j)) : Late fun i => ∀ j ∈ l, T j i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons j l ih =>
    obtain ⟨k,b⟩ := a j (by simp)
    obtain ⟨m,d⟩ := ih fun t v => a t (by simp [v])
    exact ⟨k+m,fun i e => List.forall_mem_cons.mpr ⟨b i (by omega),d i (by omega)⟩⟩

theorem bothLate {S T : Nat → Prop} (a : Late S) (b : Late T) :
    Late fun i => S i ∧ T i := by
  obtain ⟨k,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨k+j,fun i e => ⟨u _ (by omega),v _ (by omega)⟩⟩

end FrontierResearch.FiniteInterpolation.Thin
