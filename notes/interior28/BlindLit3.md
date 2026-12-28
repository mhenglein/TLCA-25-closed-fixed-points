# An independent illumination test · Lean input

28 December 2026 · [Reproduction](visible-replay.md)

[Review](../../reviews/interior28/visible.md). The cofinality hypothesis here is derived in HaloFinal.

SHA-256 `5281edffc85aa25f471f0b3acae58e5bde68642fdd0327eaeb0d032fbb39b941`

```lean
import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.DuplicationGroups.Chooser
import FrontierResearch.DuplicationGroups.Views
import FrontierResearch.ClosedChoices.Mark
import FrontierResearch.Probes
import FrontierResearch.FiniteTemplates.Mask

namespace FrontierResearch.P28Rise
open T Factor BohmSeed
open WeakHead (Head Path)
open FrontierResearch.FastestPoint.Development (dev)
open Injective (it)
open Bohm (closedIn)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A B : Type} {f : A} {d k : Nat} {x m : T A} {X : Closed}

/- W23 stamps: the carrier is normal when its payload is normal. -/
def turn (x : T A) := lam (var none ·ₗ ren some x)
def mark (x : T A) := lam (var none ·ₗ var none ·ₗ ren some x)
def wrap : Nat → T A → T A
  | 0, x => x
  | k+1, x => turn (wrap k x)
def body (f h : T A) := lam (ren some f ·ₗ (ren some h ·ₗ ren some h ·ₗ turn (var none)))
def delta (f : T A) := lam (body (ren some f) (var none))
def go (f t : T A) := delta f ·ₗ delta f ·ₗ t
def tag (k : Nat) (x : T A) := wrap k (mark x)
def showAt (f : A) (d k : Nat) (x : T A) := it (var f) d (go (var f) (tag k x))

def Seen (m : T A) := ∃ n, Red m n ∧ ((∃ b, n = lam b) ∨ ∃ h, BohmView.Head h n)
inductive Lit : {A : Type} → T A → Prop where
  | nf {A : Type} {m : T A} : normal m = true → Lit m
  | ap {A : Type} {m n : T A} : Lit m → Lit n → Seen (m ·ₗ n) → Lit (m ·ₗ n)
  | abs {A : Type} {m : T (Option A)} : Lit m → Lit (lam m)

def Often (n : T A) := ∀ p, Red n p → ∃ q, Red p q ∧ Lit q

theorem turnSub (σ : A → T B) (t : T A) : sub σ (turn t) = turn (sub σ t) := by
  simp only [turn, sub, BohmSeed.shift, up]

theorem bodySub (σ : A → T B) (f h : T A) :
    sub σ (body f h) = body (sub σ f) (sub σ h) := by
  simp only [body, sub, BohmSeed.shift, turnSub, up]

theorem deltaSub (σ : A → T B) (f : T A) : sub σ (delta f) = delta (sub σ f) := by
  simp only [delta, sub, bodySub, BohmSeed.shift, up]

theorem goSub (σ : A → T B) (f t : T A) :
    sub σ (go f t) = go (sub σ f) (sub σ t) := by
  simp only [go, sub, deltaSub]

theorem openDelta (f : T A) :
    Head (delta f ·ₗ delta f) (body f (delta f)) := by
  have h : Head (delta f ·ₗ delta f)
      (sub (plug (delta f)) (body (ren some f) (var none))) := .root
  rwa [bodySub, cancel] at h

theorem advance (f t : T A) :
    Head (body f (delta f) ·ₗ t) (f ·ₗ go f (turn t)) := by
  let m := ren some f ·ₗ (ren some (delta f) ·ₗ
    ren some (delta f) ·ₗ turn (var none))
  have h : Head (body f (delta f) ·ₗ t) (sub (plug t) m) := .root
  simp only [m, sub, cancel, turnSub] at h
  exact h

theorem grow (f t : T A) : Red (go f t) (f ·ₗ go f (turn t)) :=
  .step (Head.left (openDelta _)).par (.step (advance _ _).par .refl)

theorem normalTurn (h : normal x = true) : normal (turn x) = true := by
  simp only [turn, normal, absHead, normalRen, h]
  rfl

theorem normalMark (h : normal x = true) : normal (mark x) = true := by
  simp only [mark, normal, absHead, normalRen, h]
  rfl

theorem normalWrap (h : normal x = true) : normal (wrap k x) = true := by
  induction k with
  | zero => exact h
  | succ k ih => exact normalTurn ih

theorem normalTag (h : normal x = true) : normal (tag k x) = true := by
  exact normalWrap (normalMark h)

theorem seenDeltaPair (f : A) : Seen (delta (var f) ·ₗ delta (var f)) := by
  refine ⟨_, .step (openDelta (var f)).par .refl, ?_⟩
  exact .inl ⟨_, rfl⟩

theorem seenGo (f : A) (t : T A) : Seen (go (var f) t) := by
  refine ⟨_, grow _ _, ?_⟩
  exact .inr ⟨f, .app .var⟩

theorem litDelta (f : A) : Lit (delta (var f)) := by
  apply Lit.nf
  simp only [delta, body, normal, absHead, normalRen, turn]
  rfl

theorem litDeltaPair (f : A) : Lit (delta (var f) ·ₗ delta (var f)) := by
  exact Lit.ap (litDelta f) (litDelta f) (seenDeltaPair f)

theorem litGo (f : A) (t : T A) (h : normal t = true) :
    Lit (go (var f) t) := by
  exact Lit.ap (litDeltaPair f) (Lit.nf h) (seenGo f t)

theorem litShowAt (h : normal x = true) : Lit (showAt f d k x) := by
  induction d with
  | zero => exact litGo f (tag k x) (normalTag h)
  | succ d ih =>
    exact Lit.ap (Lit.nf rfl) ih ⟨_, .refl, .inr ⟨f, .app .var⟩⟩

theorem normalRedEq (h : normal x = true) (r : Red x m) : m = x := by
  induction r with
  | refl => rfl
  | step p _ ih =>
    have e := normalRigid h p
    have hn := (congrArg normal e).trans h
    exact (ih hn).trans e

/- Explicit interface: this is a hypothesis, not an axiom. -/
def Cofinal := ∀ {A : Type} (f : A) (d k : Nat) (x m : T A),
  Red (showAt f d k x) m →
    ∃ a y, Red m (showAt f (d+a) (k+a) y) ∧ Red x y

theorem oftenShowAt (cof : Cofinal) (h : normal X = true) :
    Often (showAt (A := Option Empty) none d k (closedIn X)) := by
  intro p r
  obtain ⟨a, y, s, t⟩ := cof none d k (closedIn X) p r
  have hc : normal (closedIn X : T (Option Empty)) = true := by
    rw [closedIn, normalRen]
    exact h
  have hy : normal y = true := by
    rw [normalRedEq hc t]
    exact hc
  exact ⟨_, s, litShowAt hy⟩

end FrontierResearch.P28Rise
```
