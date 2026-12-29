# A normal branch and its contradiction · Lean input

28 December 2026 · [Review](../../reviews/commands28/rigid.md) · [axioms](../../results/commands28/Bits.txt)

The first part is the independent conditional test. The additional context argument refutes its hypotheses on exactly two fixed classes. No claim follows about an arbitrary switch without a recurrent observation. The original source SHA-256 is `bb68a27f4ad7a010d5749a9ba9ec94ac64695ec2eba276f0e7573fb59a8d5258`. Extract Tagged for the original source or Bits for the full check. Obs stops before proving the two Boolean terms distinct. Tags is a failed attempt at that last step. That diagnostic is never imported as evidence.

SHA-256 `93cf6b3450fa92fc51736519b39f1e7ac296af329fd23c2a66aaad4a8e15db90`

```lean
import FrontierResearch.Contexts
import FrontierResearch.Spectrum

namespace J28
open FrontierResearch FrontierResearch.Spectrum
open FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.Injective (box boxCongr subBox fst snd fstBox sndBox project)

local infixl:70 " ·ₗ " => T.app

def ff : Closed := Factor.K ·ₗ Factor.I

def tagged (P F : Closed) : Closed := lam
  (box (ren some P ·ₗ snd (var none)) (ren some F ·ₗ snd (var none)))

theorem taggedApply (P F X : Closed) :
    Beta (tagged P F ·ₗ X) (box (P ·ₗ snd X) (F ·ₗ snd X)) := by
  apply Beta.trans Beta.root
  simp only [sub, subBox, cancel]
  exact .refl

def aTag (A : Closed) : Closed := box Factor.K A
def bTag (B : Closed) : Closed := box ff B

theorem taggedTwo {P F A B : Closed}
    (hf : Two F A B)
    (pA : Beta (P ·ₗ A) Factor.K)
    (pB : Beta (P ·ₗ B) ff)
    (tagNe : ¬ Beta Factor.K ff) :
    Two (tagged P F) (aTag A) (bTag B) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact tagNe ((fstBox Factor.K A).symm.trans
      ((Beta.app h .refl).trans (fstBox ff B)))
  · intro X
    constructor
    · intro h
      have e := h.symm.trans (taggedApply P F X)
      have q : Beta (snd X) (F ·ₗ snd X) :=
        (Beta.app e .refl).trans (sndBox _ _)
      rcases (hf.2 (snd X)).mp q.symm with q | q
      · left
        apply e.trans
        apply boxCongr
        · exact (Beta.app .refl q).trans pA
        · exact (Beta.app .refl q).trans (hf.2 A |>.mpr (.inl .refl))
      · right
        apply e.trans
        apply boxCongr
        · exact (Beta.app .refl q).trans pB
        · exact (Beta.app .refl q).trans (hf.2 B |>.mpr (.inr .refl))
    · intro h
      rcases h with h | h
      · have e := taggedApply P F (aTag A)
        have sa : Beta (snd (aTag A)) A := sndBox _ _
        have pa : Beta (P ·ₗ snd (aTag A)) Factor.K :=
          (Beta.app .refl sa).trans pA
        have fa : Beta (F ·ₗ snd (aTag A)) A :=
          (Beta.app .refl sa).trans (hf.2 A |>.mpr (.inl .refl))
        have ha : Fixed (tagged P F) (aTag A) :=
          e.trans (boxCongr pa fa)
        exact (fixedCongr .refl h).mpr ha
      · have e := taggedApply P F (bTag B)
        have sb : Beta (snd (bTag B)) B := sndBox _ _
        have pb : Beta (P ·ₗ snd (bTag B)) ff :=
          (Beta.app .refl sb).trans pB
        have fb : Beta (F ·ₗ snd (bTag B)) B :=
          (Beta.app .refl sb).trans (hf.2 B |>.mpr (.inr .refl))
        have hb : Fixed (tagged P F) (bTag B) :=
          e.trans (boxCongr pb fb)
        exact (fixedCongr .refl h).mpr hb

def select (H B : Closed) : Closed := lam
  (fst (var none) ·ₗ ren some H ·ₗ ren some (const B))

theorem selectA (H B A : Closed) : Beta (select H B ·ₗ aTag A) H := by
  unfold select aTag
  apply Beta.trans Beta.root
  simp only [sub, cancel]
  apply Beta.trans (Beta.app (Beta.app (fstBox _ _) .refl) .refl)
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem selectB (H B Y : Closed) :
    Beta (select H B ·ₗ bTag Y) (const B) := by
  unfold select bTag
  apply Beta.trans Beta.root
  simp only [sub, cancel]
  apply Beta.trans (Beta.app (Beta.app (fstBox _ _) .refl) .refl)
  have e : Beta (ff ·ₗ H) Factor.I :=
    (Beta.app Beta.root .refl).trans (constApply _ _)
  have ei : Beta (Factor.I ·ₗ const B) (const B) :=
    Beta.root.trans (by simp only [sub, plug]; exact .refl)
  exact (Beta.app e .refl).trans ei

theorem rowsOfSeparator {P F A B : Closed}
    (hf : Two F A B)
    (pA : Beta (P ·ₗ A) Factor.K)
    (pB : Beta (P ·ₗ B) ff)
    (tagNe : ¬ Beta Factor.K ff) :
    Rows (select (tagged P F) (bTag B)) (aTag A) (bTag B) := by
  have ht := taggedTwo hf pA pB tagNe
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact ht.1
    · intro X
      have e := selectA (tagged P F) (bTag B) A
      exact (fixedCongr e .refl).trans (ht.2 X)
  · intro X
    have e := selectB (tagged P F) (bTag B) B
    exact (fixedCongr e .refl).trans ⟨
      (fun h => h.symm.trans (constApply _ _)),
      (fun h => (constApply _ _).trans h.symm)⟩

end J28
/- The Boolean separator hypothesis cannot hold. -/
namespace J28
open FrontierResearch T Spectrum Recurrence Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F A B P X : Closed}

theorem finiteTwo (h : Two F A B) : ¬ Infinite F := by
  rintro ⟨f,v,d⟩
  have third (p : Beta (f 0) A) (q : Beta (f 1) B) : False := by
    rcases (h.2 _).mp (v 2) with t|t
    · exact (by decide : (0 : Nat) ≠ 2) (d _ _ (p.trans t.symm))
    exact (by decide : (1 : Nat) ≠ 2) (d _ _ (q.trans t.symm))
  rcases (h.2 _).mp (v 0) with p|p <;> rcases (h.2 _).mp (v 1) with q|q
  · exact Nat.zero_ne_one (d _ _ (p.trans q.symm))
  · exact third p q
  · rcases (h.2 _).mp (v 2) with t|t
    · exact (by decide : (1 : Nat) ≠ 2) (d _ _ (q.trans t.symm))
    exact (by decide : (0 : Nat) ≠ 2) (d _ _ (p.trans t.symm))
  exact Nat.zero_ne_one (d _ _ (p.trans q.symm))

theorem equalRead (h : Two F A B) (p : Beta (P ·ₗ A) X) (r : Recurrent X) :
    Beta (P ·ₗ B) X := by
  have a : Fixed F A := (h.2 _).mpr (.inl .refl)
  have b : Fixed F B := (h.2 _).mpr (.inr .refl)
  apply Classical.byContradiction
  intro ne
  have s : Contexts.Separates F P :=
    ⟨A,B,a,b,fun e => ne (e.symm.trans p)⟩
  exact finiteTwo h (Contexts.recurrentImage s a p r)

theorem impossible (h : Two F A B) (p : Beta (P ·ₗ A) Factor.K)
    (q : Beta (P ·ₗ B) ff) (d : ¬ Beta Factor.K ff) : False := by
  have r : Recurrent (Factor.K : Closed) := by
    intro x g
    rw [Rigid.eq (normalRigid (by rfl : normal (Factor.K : Closed) = true)) g]
    exact .refl
  exact d ((equalRead h p r).symm.trans q)

end J28
#print axioms J28.rowsOfSeparator
#print axioms J28.equalRead
#print axioms J28.impossible

namespace J28
open FrontierResearch T Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

theorem distinct : ¬ Beta (Factor.K : Closed) ff := by
  intro h
  let f : Closed := lam (lam (var none))
  have p : Beta ff f := Beta.root
  obtain ⟨_,u,v⟩ := churchRosser.mp (h.trans p)
  cases Rigid.eq (normalRigid (by rfl : normal (Factor.K : Closed) = true)) u
  have eq := Rigid.eq (normalRigid (by rfl : normal f = true)) v
  unfold f Factor.K at eq
  cases eq

theorem noBoolean {F A B P : Closed} (h : Spectrum.Two F A B)
    (p : Beta (P ·ₗ A) Factor.K) (q : Beta (P ·ₗ B) ff) : False :=
  impossible h p q distinct

end J28
#print axioms J28.noBoolean
```
