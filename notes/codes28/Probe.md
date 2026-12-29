# Probe · Lean input

28 December 2026 · [ordinary proof](rigid.md) · [axiom report](../../results/codes28/Probe.txt)

The proof checks the literal reader operator and rigid probe using de Bruijn syntax. The parameters of `noRebuild`, `calibrated` and `delayed` include `Thin`, `Law` and two distinct fixed readers identified by C. The core `single` lemma assumes just one equality. No specific encoder, implementation, default classification or waiting construction is verified here. The size calculation adapts [the earlier input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/example/Two.md).

SHA-256 `dd4152efe3b1d812e8325987b481c6f4c9e3e72b54402cb1a48c28abc78042c3`

```lean
import FrontierResearch.Relevant
import FrontierResearch.Injective

/- Can rebuilding at a single rigid input recover any iterate of T? -/
namespace FrontierResearch.CodeProbe
open T Relevant Injective Factor
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {C R H U V : Closed}

def Z : Closed := mark 0
def f : T (Option Empty) := var none
def e : T (Option Empty) := lam (var (some none) ·ₗ var none)
def Tstep : Closed := lam (lam (var none ·ₗ (var (some none) ·ₗ
    lam (var (some none) ·ₗ var none))))

def row (x : Closed) (n : Nat) := it f n (ren some x ·ₗ e)
def display (x : Closed) : Nat → Closed
  | 0 => x
  | n+1 => lam (row x (n+1))

theorem openAt (x : Closed) :
    Beta (Tstep ·ₗ x) (lam (f ·ₗ (ren some x ·ₗ e))) :=
  Beta.root

theorem alias (x : Closed) (n : Nat) :
    Beta (sub (plug e) (ren (Option.map some) (row x n))) (row x n) := by
  rw [subRen]
  unfold row
  rw [itSub,sub,subRen]
  have eq : (fun a : Empty => plug e (Option.map some (some a))) = (fun a => var (some a)) :=
    funext fun a => nomatch a
  rw [eq]
  have aux : sub (fun a => var (some a)) x = ren some x := by
    simpa only [subId] using (subRen x some var).symm
  rw [aux]
  change Beta (it e n (ren some x ·ₗ lam (ren some e ·ₗ var none)))
    (it f n (ren some x ·ₗ e))
  induction n with
  | zero => exact .app .refl (.lam Beta.root)
  | succ k ih =>
    rw [it,it]
    apply Beta.trans Beta.root
    exact .app .refl ih

theorem shown (x : Closed) (n : Nat) :
    Beta (it Tstep n x) (display x n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply Beta.trans (Beta.app .refl ih)
    apply Beta.trans (openAt _)
    cases n with
    | zero => exact .refl
    | succ k =>
      apply Beta.lam
      apply Beta.app .refl
      rw [display,ren]
      exact Beta.root.trans (alias _ _)

theorem rowRigid (n : Nat) : Rigid (row Z n) := by
  induction n with
  | zero =>
    change Rigid ((mark 0 : T (Option Empty)) ·ₗ e)
    intro _ p
    cases p with
    | app l r => cases markRigid 0 l; cases normalRigid (m := e) rfl r; rfl
  | succ k ih =>
    change Rigid (var none ·ₗ row Z k)
    intro _ p
    cases p with
    | app l r => cases l; cases ih r; rfl

theorem immobile (n : Nat) : Rigid (display Z n) := by
  cases n with
  | zero => exact markRigid _
  | succ k => exact rigidLam (rowRigid _)

-- Size argument from the two-input test of #195.
def sz {A : Type} : T A → Nat
  | var _ => 1
  | app f x => sz f + sz x + 1
  | lam m => sz m + 1

theorem renSize (m : T A) (f : A → B) : sz (ren f m) = sz m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ a b => rw [ren,sz,a,b,sz]
  | lam _ a => rw [ren,sz,a,sz]

theorem agrees (t : T A) (s r : A → T B) (n : Nat)
    (locals : ∀ a, s a = r a ∨ n ≤ sz (s a)) (small : sz (sub s t) < n) :
    sub s t = sub r t := by
  induction t generalizing B with
  | var x => exact (locals x).resolve_right (Nat.not_le.mpr small)
  | app _ _ a b =>
    rw [sub,sz] at small
    rw [sub, sub, a _ _ locals (by omega), b _ _ locals (by omega)]
  | lam _ ih =>
    rw [sub,sz] at small
    rw [sub,sub]
    apply congrArg lam
    apply ih _ _ _ (by omega)
    rintro (_|x)
    · exact .inl rfl
    rcases locals x with e|e
    · exact .inl (by rw [up,up,e])
    · exact .inr (by rw [up,renSize];exact e)


theorem specialize {m n : T A} (red : Red m n) (s : A → T B) :
    Beta (sub s m) (sub s n) := by
  induction red with
  | refl => exact .refl
  | step p _ ih => exact (p.subst (fun x => Par.refl (s x))).sound.trans ih


def top (x : Closed) : Option Empty → Closed := plug x
def under (x : Closed) := up (top x)

theorem exactHole (t : T A) (s : Closed → A → T B) (j : Empty → B)
    (loc : ∀ a, (∀ x, s x a = s Z a) ∨ ∀ x, s x a = ren j x)
    (h : sub (s Z) t = mark 0) :
    (∀ x, sub (s x) t = mark 0) ∨ (∀ x, sub (s x) t = ren j x) := by
  cases t with
  | var a =>
    rcases loc a with p|p
    · exact .inl fun x => (p x).trans h
    · exact .inr p
  | lam => cases h
  | app l r =>
    left
    intro x
    have d : ∀ a, s Z a = s x a ∨ sz (mark 0 : T B) ≤ sz (s Z a) := by
      intro a
      rcases loc a with p|p
      · exact .inl (p x).symm
      · exact .inr (by rw [p,Z,markRen]; exact Nat.le_refl _)
    have b := congrArg sz h
    rw [sub,sz] at b
    rw [sub,← agrees l (s Z) (s x) _ d (by omega),← agrees r (s Z) (s x) _ d (by omega)]
    exact h

theorem leaf (t : T (Option (Option Empty))) (h : sub (under Z) t = row Z 0) :
    (∀ x, sub (under x) t = row Z 0) ∨ (∀ x, sub (under x) t = row x 0) := by
  cases t with
  | var a =>
    rcases a with _|(_|v)
    · cases h
    · cases h
    · nomatch v
  | lam => cases h
  | app l r =>
    have p := app.inj h
    have ok : ∀ a, (∀ x, under x a = under Z a) ∨ ∀ x, under x a = ren some x := by
      rintro (_|(_|v))
      · exact .inl fun _ => rfl
      · exact .inr fun _ => rfl
      · nomatch v
    have tail (x : Closed) : sub (under x) r = e := by
      have loc : ∀ a, under Z a = under x a ∨ 6 ≤ sz (under Z a) := by
        rintro (_|(_|v))
        · exact .inl rfl
        · exact .inr (by decide)
        · nomatch v
      rw [← agrees r _ _ _ loc (by rw [p.2]; decide)]
      exact p.2
    rcases exactHole l under some ok p.1 with b|b
    · left; intro x; rw [sub,b,tail]; rfl
    · right; intro x; rw [sub,b,tail]; rfl

theorem spineScan (t : T (Option (Option Empty))) (n : Nat)
    (h : sub (under Z) t = row Z n) :
    (∀ x, sub (under x) t = row Z n) ∨ (∀ x, sub (under x) t = row x n) := by
  induction n generalizing t with
  | zero => exact leaf t h
  | succ n ih =>
    cases t with
    | var a =>
      rcases a with _|(_|v)
      · cases h
      · cases h
      · nomatch v
    | lam => cases h
    | app l r =>
      have p := app.inj h
      have hd (x : Closed) : sub (under x) l = f := by
        have loc : ∀ a, under Z a = under x a ∨ 6 ≤ sz (under Z a) := by
          rintro (_|(_|v))
          · exact .inl rfl
          · exact .inr (by decide)
          · nomatch v
        rw [← agrees l _ _ _ loc (by rw [p.1]; decide)]
        exact p.1
      rcases ih r p.2 with b|b
      · left; intro x; rw [sub,hd,b]; rfl
      · right; intro x; rw [sub,hd,b]; rfl

theorem renId (x : Closed) : ren id x = x := by
  have a := subRen x id var
  rw [subId] at a
  exact a.trans (subId x)

theorem scan (t : T (Option Empty)) (n : Nat) (h : sub (top Z) t = display Z n) :
    (∀ x, sub (top x) t = display Z n) ∨ (∀ x, sub (top x) t = display x n) := by
  cases n with
  | zero =>
    have loc : ∀ a, (∀ x, top x a = top Z a) ∨ ∀ x, top x a = ren id x := by
      rintro (_|v)
      · exact .inr fun x => (by rw [renId]; rfl)
      · nomatch v
    simpa only [renId,display,Z] using exactHole t top id loc h
  | succ n =>
    cases t with
    | var a => cases a with
      | none => cases h
      | some v => nomatch v
    | app => cases h
    | lam b =>
      rcases spineScan b (n+1) (lam.inj h) with e|e
      · left; intro x; exact congrArg lam (e x)
      · right; intro x; exact congrArg lam (e x)

def plugReader (R C : Closed) : T (Option Empty) := ren some R ·ₗ (ren some C ·ₗ var none)

theorem plugReaderAt (R C x : Closed) :
    sub (top x) (plugReader R C) = R ·ₗ (C ·ₗ x) := by
  rw [plugReader,top,sub,sub,cancel,cancel]; rfl

theorem single (n : Nat) (hit : Beta (R ·ₗ (C ·ₗ Z)) (it Tstep n Z)) :
    (∀ x, Beta (R ·ₗ (C ·ₗ x)) (it Tstep n Z)) ∨
    (∀ x, Beta (R ·ₗ (C ·ₗ x)) (it Tstep n x)) := by
  rw [← plugReaderAt] at hit
  obtain ⟨_,l,r⟩ := churchRosser.mp (hit.trans (shown Z n))
  rw [Rigid.eq (immobile n) r] at l
  have fill : Filling 0 (top Z) := by
    rintro (_|v)
    · exact .inr rfl
    · nomatch v
  obtain ⟨u,d,a⟩ := fill.pull l
  rcases scan u n a with p|p
  · left
    intro x
    have e := specialize d (top x)
    rw [plugReaderAt,p] at e
    exact e.trans (shown Z n).symm
  · right
    intro x
    have e := specialize d (top x)
    rw [plugReaderAt,p] at e
    exact e.trans (shown x n).symm

theorem fixedPower {F X : Closed} (p : Fixed F X) (n : Nat) : Beta (it F n X) X := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans p

theorem collapse (a : Fixed Tstep U) (b : Fixed Tstep V) (ne : ¬ Beta U V)
    (same : Beta (C ·ₗ U) (C ·ₗ V)) (n : Nat)
    (hit : Beta (R ·ₗ (C ·ₗ Z)) (it Tstep n Z)) :
    ∀ x, Beta (R ·ₗ (C ·ₗ x)) (it Tstep n Z) := by
  rcases single n hit with c|c
  · exact c
  · have l := (c U).trans (fixedPower a n)
    have r := (c V).trans (fixedPower b n)
    exact False.elim (ne (l.symm.trans ((Beta.app .refl same).trans r)))

theorem grows (n : Nat) (x : Closed) : sz (row x n) = sz (row x 0) + 2*n := by
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    change 1 + sz (row x n) + 1 = _
    omega

theorem ray {i j : Nat} (h : Beta (it Tstep i Z) (it Tstep j Z)) : i = j := by
  have eq := rigidBeta (immobile i) (immobile j) (((shown Z i).symm.trans h).trans (shown Z j))
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => cases eq
  | succ i =>
    cases j with
    | zero => cases eq
    | succ j =>
      have s := congrArg sz (lam.inj eq)
      rw [grows,grows (j+1)] at s
      omega

def Law (H C : Closed) := ∀ x, Beta (H ·ₗ (C ·ₗ x)) (C ·ₗ (Tstep ·ₗ x))
def Thin (C : Closed) := ∀ x y, Beta (C ·ₗ x) (C ·ₗ y) → Beta x y ∨ Fixed Tstep x
def Live (R C : Closed) := ∃ x y, ¬ Beta (R ·ₗ (C ·ₗ x)) (R ·ₗ (C ·ₗ y))

theorem march (l : Law H C) (n : Nat) (x : Closed) :
    Beta (it H n (C ·ₗ x)) (C ·ₗ (it Tstep n x)) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans (l _)

theorem uniqueRay (u : Thin C) (n : Nat) (y : Closed)
    (h : Beta (C ·ₗ (it Tstep n Z)) (C ·ₗ y)) : Beta (it Tstep n Z) y := by
  rcases u _ _ h with e|e
  · exact e
  · have d : n+1 = n := ray e
    omega

theorem noRebuild (a : Fixed Tstep U) (b : Fixed Tstep V) (ne : ¬ Beta U V)
    (same : Beta (C ·ₗ U) (C ·ₗ V)) (u : Thin C) (l : Law H C)
    (v : Live R C) (n : Nat) : ¬ Beta (it H n (C ·ₗ Z)) (C ·ₗ (R ·ₗ (C ·ₗ Z))) := by
  intro h
  have h' := (uniqueRay u n _ ((march l n Z).symm.trans h)).symm
  have q := collapse a b ne same n h'
  obtain ⟨x,y,d⟩ := v
  exact d ((q x).trans (q y).symm)

theorem codedRay (u : Thin C) (l : Law H C) {i j : Nat}
    (h : Beta (it H i (C ·ₗ Z)) (it H j (C ·ₗ Z))) : i = j :=
  ray (uniqueRay u i _ (((march l i Z).symm.trans h).trans (march l j Z)))

theorem noPeriodic (u : Thin C) (l : Law H C) (n : Nat) :
    ¬ Periodic H (it H n (C ·ₗ Z)) := by
  rintro ⟨k,p⟩
  rw [← itAdd] at p
  have b := codedRay u l p
  omega

-- A reader need only re-encode one input to any periodic class.
theorem calibrated (a : Fixed Tstep U) (b : Fixed Tstep V) (ne : ¬ Beta U V)
    (same : Beta (C ·ₗ U) (C ·ₗ V)) (u : Thin C) (l : Law H C)
    (ok : ∃ w, Periodic H (C ·ₗ (R ·ₗ (C ·ₗ w)))) (n : Nat) :
    ¬ Beta (it H n (C ·ₗ Z)) (C ·ₗ (R ·ₗ (C ·ₗ Z))) := by
  intro h
  have h' := (uniqueRay u n _ ((march l n Z).symm.trans h)).symm
  obtain ⟨w,p⟩ := ok
  have q := collapse a b ne same n h' w
  exact noPeriodic u l n (periodicCongr .refl
    ((Beta.app .refl q).trans (march l n Z).symm) p)

-- A closed expression can use arbitrarily many iterates of its input.
def observe (R H : Closed) (j : Nat) : Closed :=
  lam (ren some R ·ₗ it (ren some H) j (var none))

theorem observeAt (R H : Closed) (j : Nat) (x : Closed) :
    Beta (observe R H j ·ₗ x) (R ·ₗ it H j x) := by
  apply Beta.trans Beta.root
  rw [sub,itSub,cancel,cancel]; exact .refl

theorem delayed (a : Fixed Tstep U) (b : Fixed Tstep V) (ne : ¬ Beta U V)
    (same : Beta (C ·ₗ U) (C ·ₗ V)) (u : Thin C) (l : Law H C)
    (ok : Periodic H (C ·ₗ (R ·ₗ (C ·ₗ U)))) (n j : Nat) :
    ¬ Beta (it H n (C ·ₗ Z)) (C ·ₗ (R ·ₗ it H j (C ·ₗ Z))) := by
  have fx : Fixed H (C ·ₗ U) := (l U).trans (Beta.app .refl a)
  have e := (observeAt R H j (C ·ₗ U)).trans (.app .refl (fixedPower fx j))
  intro h
  have o := periodicCongr .refl (Beta.app (Beta.refl (m := C)) e.symm) ok
  exact calibrated (R := observe R H j) a b ne same u l ⟨U,o⟩ n
    (h.trans (.app .refl (observeAt R H j _).symm))

#print axioms codedRay
#print axioms noPeriodic
#print axioms calibrated
#print axioms delayed

#print axioms shown
#print axioms single
#print axioms collapse
#print axioms ray
#print axioms noRebuild
end FrontierResearch.CodeProbe
```
