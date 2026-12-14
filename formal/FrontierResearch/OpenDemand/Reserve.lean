import Init

/-! A proof with cost at most p ending with head and residual dates at
least q has reserve q − p. The ceiling n prevents opening the last call. -/
namespace FrontierResearch.OpenDemand.Reserve
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

abbrev Test := Nat → Nat → Prop

def Earn (n : Nat) (P : Test) (d : Nat) :=
  d = 0 ∨ ∃ p q, P p q ∧ p + d ≤ q ∧ p + d ≤ n

theorem maximum (R : Nat → Prop) (h : R 0) (n : Nat) :
    ∃ d, R d ∧ d ≤ n ∧ ∀ j, R j → j ≤ n → j ≤ d := by
  induction n with
  | zero => exact ⟨0,h,Nat.le_refl _,fun _ _ e => e⟩
  | succ n ih =>
    by_cases a : R (n+1)
    · exact ⟨n+1,a,Nat.le_refl _,fun _ _ e => e⟩
    obtain ⟨d,r,t,m⟩ := ih
    refine ⟨d,r,by omega,fun j k l => m j k ?_⟩
    have ne : j ≠ n+1 := fun e => a (e ▸ k)
    omega

noncomputable def score (n : Nat) (P : Test) : Nat :=
  Classical.choose (maximum (Earn n P) (.inl rfl) n)

variable {P Q : Test} {d c : Nat}

theorem attained (n : Nat) (P : Test) : Earn n P (score n P) :=
  (Classical.choose_spec (maximum (Earn n P) (.inl rfl) n)).1

theorem greatest (h : Earn n P d) : d ≤ score n P := by
  apply (Classical.choose_spec (maximum (Earn n P) (.inl rfl) n)).2.2 d h
  rcases h with rfl | ⟨p,q,_,_,l⟩ <;> omega

theorem positive (h : 0 < score n P) :
    ∃ p q, P p q ∧ p < n ∧ p < q := by
  rcases attained n P with e|⟨p,q,a,k,l⟩
  · omega
  exact ⟨p,q,a,by omega,by omega⟩

theorem initial (h : P 0 d) (l : d ≤ n) : d ≤ score n P :=
  greatest (.inr ⟨0,d,h,by omega,by omega⟩)

def Deleted (c : Nat) (P : Test) := ∀ p q, P p q → q ≤ c

def Kept (c : Nat) (P Q : Test) :=
  (∀ p q, P p q → c < q → Q p (q-c)) ∧ (∀ p q, Q p q → P (p+c) q)

theorem deleted (h : Deleted c P) (n : Nat) : score n P ≤ c := by
  rcases attained n P with e|⟨p,q,a,k,l⟩
  · omega
  have := h p q a
  omega

theorem forward (h : Kept c P Q) (n : Nat) : score n P ≤ score n Q + c := by
  by_cases small : score n P ≤ c
  · omega
  rcases attained n P with e|⟨p,q,a,k,l⟩
  · omega
  have g : Earn n Q (score n P - c) :=
    .inr ⟨p,q-c,h.1 _ _ a (by omega), by omega, by omega⟩
  have := greatest g
  omega

theorem backward (h : Kept c P Q) (n : Nat) : score n Q ≤ score n P + c := by
  by_cases small : score n Q ≤ c
  · omega
  rcases attained n Q with e|⟨p,q,a,k,l⟩
  · omega
  have g : Earn n P (score n Q - c) :=
    .inr ⟨p+c,q,h.2 _ _ a,by omega, by omega⟩
  have := greatest g
  omega

theorem prices (h : Kept c P Q) (n : Nat) :
    score n Q - c ≤ score n P ∧ score n P ≤ (score n Q - c) + 2*c := by
  have := forward h n
  have := backward h n
  omega

end FrontierResearch.OpenDemand.Reserve
