import FrontierResearch.OneContext.Paths

namespace FrontierResearch.OneContext.Spine
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Paths Factor Probes Recurrence
variable {n m : Nat} {f s t : Closed}

def row : Nat → Closed
  | 0 => omegaTerm
  | n+1 => row n ·ₗ ident

theorem noBinder (n : Nat) (b : T (Option Empty)) : row n ≠ lam b := by
  cases n <;> intro k <;> cases k

theorem rigid (n : Nat) : Rigid (row n) := by
  induction n with
  | zero => exact fun h => omegaControl.2.1 _ (.step h .refl)
  | succ n ih =>
    intro y h
    generalize p : row n = a at h
    rw [row,p] at h
    cases h with
    | app l r =>
      rw [←p] at l
      have i : Rigid ident := rigidLam (rigidSpine none 0)
      rw [ih l,i r]; rfl
    | root => exact (noBinder n _ p).elim

theorem size (n : Nat) : nodes (row n) = nodes omegaTerm + n * 3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row,nodes,ih,show nodes ident = 2 from rfl]; omega

theorem index (e : Beta (row n) (row m)) : n = m := by
  have p := congrArg nodes (rigidBeta (rigid _) (rigid _) e)
  rw [size,size] at p
  omega

theorem notWitness (n j : Nat) : ¬ Beta (row n) (witness j) :=
  fun h => noBinder n _ (rigidBeta (rigid _) (rigidLam (rigidSpine none _)) h)

def extend (t : Closed) : Nat → Closed
  | 0 => t
  | n+1 => extend t n ·ₗ ident

theorem normalPart {u : T (Option Empty)} {z : Closed}
    (p : sub (plug omegaTerm) u = z) (h : normal z = true) (t : Closed) :
    sub (plug t) u = z :=
  (normalUnchanged (s := plug omegaTerm) (m := u)
    (by rw [p]; exact h) (by
      rintro (_|e) k
      · cases k
      · cases e)).trans p

theorem replace (n : Nat) (u : T (Option Empty)) (p : sub (plug omegaTerm) u = row n)
    (t : Closed) : sub (plug t) u = extend t n ∨ sub (plug t) u = row n := by
  induction n generalizing u with
  | zero =>
    cases u with
    | var i => cases i with
      | none => exact .inl rfl
      | some e => cases e
    | lam => cases p
    | app a b =>
      obtain ⟨l,r⟩ := T.app.inj p
      right
      rw [sub,normalPart l rfl,normalPart r rfl]; rfl
  | succ n ih =>
    cases u with
    | var i => cases i with
      | none =>
        have j : row 0 = row (n+1) := p
        have q := index (n := 0) (m := n+1) (by rw [j]; exact .refl)
        omega
      | some e => cases e
    | lam => cases p
    | app a b =>
      obtain ⟨l,r⟩ := T.app.inj p
      rw [sub,normalPart r rfl,row,extend]
      exact (ih a l).imp (fun h => by rw [h]) (fun h => by rw [h])

theorem atRow (p : Beta (f ·ₗ omegaTerm) (row n)) (t : Closed) :
    Beta (f ·ₗ t) (extend t n) ∨ Beta (f ·ₗ t) (row n) := by
  let b : T (Option Empty) := ren some f ·ₗ var none
  have bs (a : Closed) : sub (plug a) b = f ·ₗ a := by
    unfold b
    rw [sub,cancel]; rfl
  have j : inert (plug omegaTerm) := by
    rintro (_|e)
    · exact .inr rfl
    · cases e
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  rw [Rigid.eq (rigid n) r,←bs] at l
  obtain ⟨v,h,e⟩ := pullRed j l
  have u := subRed (plug t) h
  rw [bs] at u
  rcases replace n v e t with q|q
  · rw [q] at u
    exact .inl u.sound
  · rw [q] at u
    exact .inr u.sound

theorem next (n : Nat) : extend (row 1) n = row (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extend,ih]; rfl

theorem noSingle (h : Step (row 0) (row 1) (row 0) (row n)) : n ≤ 1 := by
  obtain ⟨f,a,b⟩ := h
  rcases atRow a (row 1) with p|p
  · exact Nat.le_of_eq (index (m := 1) (b.symm.trans p))
  · have k := index (m := 0) (b.symm.trans p)
    omega

theorem oneMore (i : Nat) : Path (row 0) (row 1) (row i) (row (i+1)) := by
  induction i with
  | zero => exact .edge
  | succ _ ih => exact .apply ih (.base .refl)

theorem walk (i : Nat) : Path (row 0) (row 1) (row 0) (row i) := by
  induction i with
  | zero => exact .base .refl
  | succ i ih => exact .chain ih (oneMore i)

end FrontierResearch.OneContext.Spine
