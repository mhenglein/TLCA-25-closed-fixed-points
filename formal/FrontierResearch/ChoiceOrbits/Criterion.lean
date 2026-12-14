import FrontierResearch.ChoiceOrbits.Delay
import FrontierResearch.ZeroReturn.Search

/-! Exactly which listed equations can be allowed on independent rows?
    A request must have solutions at each finite depth. Different depths
    may use unrelated witnesses. -/
namespace FrontierResearch.ChoiceOrbits.Criterion
open T Histories Equations RawChange.Ground Scan TailAssignments EquationStreams DeedBox.Missed
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

variable {L : Requests} {z : Table}

def starts (L : Requests) (z : Table) (k : Nat) (f : Nat → Data.D) (i : Nat) :=
  L.op (f i) ·ₗ z (k+i) 0

def Protect (L : Requests) (z : Table) (k : Nat) (R : Rel) :=
  ∀ n (f : Nat → Data.D), (∀ i, i < n → L.check (f i) = Data.D.z) →
    ∀ a b, R a b → ¬ Extend (fill ident n (starts L z k f))
      (fill ident n (fun i => L.target (f i))) a b

theorem noBlock {Q : Nat → Test}
    (step : ∀ i x y, Later L (Q i) (z i 0) x y → Hit (Q (i+1)) x y)
    (k n : Nat) (f : Nat → Data.D) (p : ∀ i, i < n → L.check (f i) = Data.D.z) :
    ¬ Fails (Q k) (fill ident n (starts L z k f))
      (fill ident n (fun i => L.target (f i))) := by
  induction n generalizing k f with
  | zero =>
    rintro ⟨a,b,h,e⟩
    exact (Q k).valid a b (collapse .refl h) e
  | succ n ih =>
    intro h
    have l : (fun i => starts L z k f (i+1)) = starts L z (k+1) (fun i => f (i+1)) := by
      funext i
      simp only [starts,Nat.succ_add,Nat.add_succ]
    rw [fill,fill,l] at h
    apply ih (k+1) (fun i => f (i+1)) (fun i a => p (i+1) (Nat.succ_lt_succ a))
    exact ⟨_,_,.add ⟨rfl,rfl⟩,step k _ _ ⟨f 0,p 0 (Nat.zero_lt_succ _),h⟩⟩

theorem suffice (ok : Deep L G) (R : Nat → Rel) (d : ∀ i, Detects (R i)) :
    ∃ z : Table, (∀ i, Back G (z i)) ∧ ∀ k, Protect L z k (R k) := by
  obtain ⟨z,Q,g,c,h⟩ := Delay.schedule ok R d
  exact ⟨z,g,fun k n f p a b m v => noBlock h k n f p ⟨a,b,v,c k a b m⟩⟩

/-- The single request that fails has an enumerable range at the
    offending depth. Every output there differs from the target. -/
theorem miss {H t : Closed} {n : Nat} (e : ¬ ∃ w : Closed, Beta (H ·ₗ it G n w) t) :
    Detects (fun a b => (∃ w, Beta a (H ·ₗ it G n w)) ∧ b = t) := by
  obtain ⟨K,v⟩ := iterateMap G ident n
  let U := post H K
  have reduce (w : Closed) : Beta (U ·ₗ w) (H ·ₗ it G n w) :=
    (applyPost H K w).trans (.app .refl ((v w).trans (itCongr .refl n (identFixed _))))
  let A := fun x => ∃ w : Closed, Beta (ident ·ₗ x) (U ·ₗ w)
  have c : ClosedUnder A := by
    rintro x y h ⟨w,p⟩
    exact ⟨w,(Beta.app .refl h.symm).trans p⟩
  refine ⟨Flexible.Split A (Listed [t]),Flexible.splitSearch (ZeroReturn.Search.image ident U)
    (listSearch _) c (listClosed _),?_,?_,?_⟩
  · rintro a b u v l r ⟨w,q,g,h,p,j⟩
    obtain ⟨rfl,rfl⟩ := T.app.inj g
    exact ⟨u,v,rfl,h,c (.app .refl l) p,listClosed _ (.app .refl r) j⟩
  · rintro a b l ⟨w,q,g,h,⟨i,p⟩,j⟩
    obtain ⟨rfl,rfl⟩ := T.app.inj g
    exact e ⟨i,(reduce i).symm.trans (p.symm.trans ((identFixed _).trans
      ((Beta.app .refl l).trans ((Pointwise.one _ _).mp j))))⟩
  · rintro a _ ⟨⟨w,h⟩,rfl⟩
    exact ⟨a,_,rfl,ident,⟨w,(identFixed _).trans ((identFixed _).trans
      (h.trans (reduce _).symm))⟩,(Pointwise.one _ _).mpr (identFixed _)⟩

theorem criterion (L : Requests) (G : Closed) :
    Deep L G ↔ ∀ R, Detects R → ∃ z : Table, (∀ i, Back G (z i)) ∧ Protect L z 0 R := by
  constructor
  · intro h R d
    obtain ⟨z,g,k⟩ := suffice h (fun _ => R) (fun _ => d)
    exact ⟨z,g,k 0⟩
  intro h d p n
  apply Classical.byContradiction
  intro e
  obtain ⟨z,g,k⟩ := h _ (miss e)
  apply k 1 (fun _ => d) (fun _ _ => p) (L.op d ·ₗ z 0 0) (L.target d)
    ⟨⟨_,.app .refl ((g 0).history 0 n).symm⟩,rfl⟩
  exact along (generated _) (.apply (.add ⟨rfl,rfl⟩) (.base .refl)) (fstBox _ _) (fstBox _ _)

end FrontierResearch.ChoiceOrbits.Criterion
