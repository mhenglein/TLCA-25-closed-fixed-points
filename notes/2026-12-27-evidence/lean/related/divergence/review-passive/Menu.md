# Menu.lean

Historical Lean input for related/divergence/review-passive. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/- To append to Trays.lean. Can one choose a single sequence of inputs,
   independent of the product size, separating all finite prefixes after
   any numbers of steps? Do their first images already solve the equation
   in every commanded product, including m=0? -/
namespace FrontierResearch.Trays.Audit
open T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {a b F : Closed}

def tailOp (a : Closed) := lam (box (ren some a) (var none))
def repeatA (a : Closed) := point (tailOp a)
theorem unfoldA (a : Closed) : Beta (repeatA a) (box a (repeatA a)) := by
  apply Beta.trans (pointFixed _).symm
  apply Beta.trans Beta.root
  rw [subBox,cancel]
  exact .refl

theorem readA (a : Closed) (i : Nat) : Beta (atIndex i (repeatA a)) a := by
  induction i with
  | zero => exact (atCongr (unfoldA a) 0).trans (fstBox _ _)
  | succ i ih =>
    apply Beta.trans (atCongr (unfoldA a) (i+1))
    exact (atCongr (sndBox _ _) i).trans ih

def bits (a b : Closed) : Nat → Closed
 | 0 => box b (repeatA a)
 | i+1 => box a (bits a b i)

theorem readBits (a b : Closed) (i j : Nat) :
    Beta (atIndex j (bits a b i)) (if i = j then b else a) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact fstBox _ _
    | succ j => exact (atCongr (sndBox _ _) j).trans (readA a j)
  | succ i ih =>
    cases j with
    | zero => exact fstBox _ _
    | succ j =>
      simp only [Nat.succ.injEq]
      exact (atCongr (sndBox _ _) j).trans (ih j)

def probe (a b : Closed) (i : Nat) := lam (var none ·ₗ ren some (bits a b i))

theorem atProbe (a b : Closed) (i m : Nat) (j : Fin m) :
    Beta (read (probe a b i) j) (if i = j.val then b else a) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,plug]
  apply Beta.trans Beta.root
  rw [subAt]
  exact readBits _ _ _ _

theorem unchanged (fa : Fixed F a) (fb : Fixed F b) (i m : Nat) (j : Fin m) :
    Fixed F (read (probe a b i) j) := by
  have e := atProbe a b i m j
  apply Beta.trans (Beta.app .refl e)
  apply Beta.trans _ e.symm
  split
  · exact fb
  · exact fa

theorem plateau (fa : Fixed F a) (fb : Fixed F b) (i m : Nat) :
    Fixed (shell F (packer m)) (shell F (packer m) ·ₗ probe a b i) := by
  apply Beta.trans (after F (probe a b i) m 1)
  apply Beta.trans _ (allInputs F (probe a b i) m).symm
  exact rowCongr (fun j => unchanged fa fb i m j)

theorem persist (fa : Fixed F a) (fb : Fixed F b) (i m k : Nat) (j : Fin m) :
    Beta (read (it (shell F (packer m)) k (probe a b i)) j) (if i = j.val then b else a) := by
  apply Beta.trans (decode _ _ _ _ j)
  induction k with
  | zero => exact atProbe _ _ _ _ j
  | succ k ih =>
    apply Beta.trans (Beta.app .refl ih)
    split
    · exact fb
    · exact fa

theorem separated (fa : Fixed F a) (fb : Fixed F b) (diff : ¬ Beta b a)
    {i j m : Nat} (hi : i < m) (d : i ≠ j) (k l : Nat) :
    ¬ Beta (it (shell F (packer m)) k (probe a b i))
           (it (shell F (packer m)) l (probe a b j)) := by
  intro h
  have left := persist fa fb i m k ⟨i,hi⟩
  have right := persist fa fb j m l ⟨i,hi⟩
  simp only [if_neg (Ne.symm d)] at left right
  exact diff (left.symm.trans ((Beta.app h .refl).trans right))

#print axioms plateau
#print axioms separated
end FrontierResearch.Trays.Audit

```
