import FrontierResearch.RowSeeds.Overlap

/-! A necessary consequence of a missing count. Reindexing the rows
    may introduce a splitting of the fibre over A. -/
namespace FrontierResearch.RowSeeds.Necessary
open T Factor BohmSeed Bohm Spectrum Forests Three Call Trace Overlap
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B Q U H : Closed} {i : Nat}

theorem roomA (A B : Closed) : Room A B A := ⟨var false,.refl,.refl,.refl⟩

theorem within (h : Reach A B U) (a : Beta (H ·ₗ A) A) : Reach A B (H ·ₗ U) := by
  obtain ⟨g,l,r⟩ := h
  exact ⟨change H g,(changeApply _ _ _).trans ((Beta.app .refl l).trans a),
    (changeApply _ _ _).trans (.app .refl r)⟩

/-- The witness is a new parameter. Its selected fixed point can still be B. -/
theorem failure (rev : Reverse Q A B) (g : ¬ AllCounts) (bad : ¬ Safe Q A B i) :
    ∃ x, Reach A B x ∧ ¬ Beta x A ∧ ¬ Beta x B ∧
      Reach A B (pick (prog Q) i x) ∧ ¬ Room A B (pick (prog Q) i x) := by
  obtain ⟨x,k⟩ := Classical.not_forall.mp bad
  have t : Reach A B x := Classical.byContradiction fun d => k (fun h => (d h).elim)
  have out := fun p => k (fun _ => p)
  have z : ¬ Beta (pick (prog Q) i x) A :=
    fun p => out ⟨var false,.refl,.refl,p.symm⟩
  obtain ⟨a,b⟩ := anchor rev g i
  have e := (chooseApply (prog Q) i A).trans a
  obtain ⟨H,p,q⟩ := within t e
  exact ⟨x,t,fun v => z ((pickCongr _ _ v).trans a),
    fun v => z ((pickCongr _ _ v).trans b),⟨H,p,q.trans (chooseApply _ _ _)⟩,out⟩

theorem many (rev : Reverse Q A B) (g : ¬ AllCounts) (n : Nat) :
    ∃ i, n ≤ i ∧ ¬ Safe Q A B i := by
  by_cases h : Safe Q A B n
  · exact ⟨n+1, Nat.le_succ _, fun k => g (twoTags rev (Nat.ne_of_lt (Nat.lt_succ_self n)) h k)⟩
  · exact ⟨n,Nat.le_refl _,h⟩

def Obstruction (Q A B x y : Closed) : Prop :=
  Reach A B x ∧ ¬ Beta x A ∧ ¬ Beta x B ∧ Fixed (Q ·ₗ x) y ∧ Reach A B y ∧ ¬ Room A B y

theorem reindex (rev : Reverse Q A B) (a : Beta (H ·ₗ A) A) (b : Beta (H ·ₗ B) B) :
    Reverse (change Q H) A B := by
  have p := (changeApply Q H A).trans (.app .refl a)
  have q := (changeApply Q H B).trans (.app .refl b)
  exact ⟨⟨rev.1.1,fun x => (fixedCongr p .refl).trans (rev.1.2 x)⟩,
    fun x => (fixedCongr q .refl).trans (rev.2 x)⟩

theorem outside (rev : Reverse Q A B) (g : ¬ AllCounts) :
    ∃ x y, Obstruction Q A B x y := by
  obtain ⟨_,_,d⟩ := many rev g 0
  obtain ⟨x,h,u,v,f,k⟩ := failure rev g d
  exact ⟨x,_,h,u,v,choice Q x _,f,k⟩

/-- The test visits only parameters reachable from B while fixing A.
    It asks about all reachable fixed outputs at the other rows. -/
theorem sufficient (rev : Reverse Q A B)
    (t : ∀ x y, Reach A B x → ¬ Beta x A → ¬ Beta x B →
      Fixed (Q ·ₗ x) y → Reach A B y → Room A B y) : AllCounts := by
  apply Classical.byContradiction
  intro g
  obtain ⟨x,y,h,u,v,f,c,k⟩ := outside rev g
  exact k (t x y h u v f c)

/-- A uniform choice separates an auxiliary preimage of A from A and B. -/
def SplitFibre (Q H A B : Closed) := ∃ x K : Closed,
  Reach A B x ∧ ¬ Beta x A ∧ ¬ Beta x B ∧ Beta (H ·ₗ x) A ∧
  (∀ z, Fixed (Q ·ₗ (H ·ₗ z)) (K ·ₗ z)) ∧
  Beta (K ·ₗ A) A ∧ Beta (K ·ₗ B) A ∧ Beta (K ·ₗ x) B

theorem imageOrSplit (rev : Reverse Q A B) (g : ¬ AllCounts)
    (a : Beta (H ·ₗ A) A) (b : Beta (H ·ₗ B) B) :
    (∃ x y, Reach A B x ∧ Obstruction Q A B (H ·ₗ x) y) ∨ SplitFibre Q H A B := by
  have z := reindex rev a b
  obtain ⟨i,_,d⟩ := many z g 0
  obtain ⟨x,c,u,v,f,k⟩ := failure z g d
  let e := prog (change Q H)
  have j : Fixed (Q ·ₗ (H ·ₗ x)) (pick e i x) :=
    (fixedCongr (changeApply _ _ _) .refl).mp (choice _ _ _)
  have ne (p : Beta (pick e i x) A) := k ⟨var false,.refl,.refl,p.symm⟩
  have t : ¬ Beta (H ·ₗ x) B := fun h =>
    ne ((rev.2 _).mp ((fixedCongr (Beta.app (.refl (m := Q)) h) .refl).mp j))
  by_cases w : Beta (H ·ₗ x) A
  · have y := (rev.1.2 _).mp ((fixedCongr (Beta.app (.refl (m := Q)) w) .refl).mp j)
    obtain ⟨p,q⟩ := anchor z g i
    right
    refine ⟨x,choose e i,c,u,v,w,?_,(chooseApply _ _ _).trans p,
      (chooseApply _ _ _).trans q,(chooseApply _ _ _).trans (y.resolve_left ne)⟩
    intro t
    exact (fixedCongr (changeApply _ _ _) (chooseApply e i t).symm).mp (choice _ _ _)
  · exact .inl ⟨x,_,c,within c a,w,t,j,f,k⟩

theorem image (rev : Reverse Q A B) (g : ¬ AllCounts)
    (a : Beta (H ·ₗ A) A) (b : Beta (H ·ₗ B) B)
    (single : ∀ x, Reach A B x → Beta (H ·ₗ x) A → Beta x A) :
    ∃ x y, Reach A B x ∧ Obstruction Q A B (H ·ₗ x) y := by
  rcases imageOrSplit rev g a b with p|⟨x,_,c,u,_,w,_⟩
  · exact p
  · exact (u (single x c w)).elim

/-- Both outcomes of the three-value interpolation test are inhabited.
    These controls do not assume that the two reversed rows exist. -/
theorem gates :
    Room (K : Closed) (const I) (const I) ∧ ¬ Room omegaTerm ident ident := by
  constructor
  · refine ⟨var false ·ₗ var true ·ₗ closedIn (const I),?_,?_,?_⟩ <;>
      rw [runAt,sub,sub,closedSub,closedSelf]
    · exact (Beta.app Beta.root .refl).trans (constApply _ _)
    · exact (Beta.app (constApply _ _) .refl).trans Beta.root
    · exact (Beta.app Beta.root .refl).trans (constApply _ _)
  · rintro ⟨t,z,u,v⟩
    have l : Red (sub (fill (var ()) (closedIn omegaTerm)) t) (var ()) := by
      apply Probes.openProbe <;> rw [subFill,sub,closedSub,closedSelf]
      · exact z
      · exact u
    have r : Red (sub (fill (closedIn omegaTerm) (var ())) t) (var ()) := by
      apply Probes.openProbe <;> rw [subFill,sub,closedSub,closedSelf]
      · exact z
      · exact v
    have a := Probes.subRed (fun _ => var false) l
    have b := Probes.subRed (fun _ => var true) r
    simp only [subFill,sub,closedSub] at a b
    exact Probes.noAxes t omegaTerm omegaTerm a b

end FrontierResearch.RowSeeds.Necessary
