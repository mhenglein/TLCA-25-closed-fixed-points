import FrontierResearch.Projection

/-! A sufficient condition for attaining all positive finite counts.
    The row condition is an explicit hypothesis, not a witness. -/
namespace FrontierResearch.Spectrum
open T Projection
open Injective (box fst snd subBox boxCongr fstBox sndBox project it itAdd itSub)
local infixl:70 " ·ₗ " => T.app
variable {A B Q H X Y Z F G P : Closed} {m n d : Nat}

def Two (F A B : Closed) :=
  ¬ Beta A B ∧ ∀ x : Closed, Fixed F x ↔ Beta x A ∨ Beta x B

def Rows (Q A B : Closed) :=
  Two (Q ·ₗ A) A B ∧ ∀ x : Closed, Fixed (Q ·ₗ B) x ↔ Beta x B

theorem fixedCongr (h : Beta F G) (e : Beta X Y) : Fixed F X ↔ Fixed G Y :=
  ⟨fun p => (Beta.app h e).symm.trans (p.trans e),
    fun p => (Beta.app h e).trans (p.trans e.symm)⟩

/-- Read a head x and a tail t. Return the row answer on x, then the
    tail update using x as its parameter. -/
def step (Q H : Closed) : Closed := lam (lam
  (box (ren some (ren some Q) ·ₗ var (some none) ·ₗ fst (var none))
    (ren some (ren some H) ·ₗ fst (var none) ·ₗ snd (var none))))

theorem stepApply (Q H A X : Closed) :
    Beta (step Q H ·ₗ A ·ₗ X) (box (Q ·ₗ A ·ₗ fst X) (H ·ₗ fst X ·ₗ snd X)) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, subBox, up, plug, BohmSeed.shift, cancel]
  apply Beta.trans Beta.root
  simp only [subBox, sub, fst, snd, up, plug, cancel]
  exact .refl

theorem stepIff (Q H A X : Closed) :
    Fixed (step Q H ·ₗ A) X ↔ ∃ x t : Closed,
      Beta X (box x t) ∧ Fixed (Q ·ₗ A) x ∧ Fixed (H ·ₗ x) t := by
  constructor
  · intro h
    have p := h.symm.trans (stepApply Q H A X)
    have l : Beta (fst X) (Q ·ₗ A ·ₗ fst X) := (Beta.app p .refl).trans (fstBox _ _)
    have r : Beta (snd X) (H ·ₗ fst X ·ₗ snd X) := (Beta.app p .refl).trans (sndBox _ _)
    exact ⟨_,_,p.trans (boxCongr l.symm r.symm),l.symm,r.symm⟩
  · rintro ⟨x,t,p,l,r⟩
    apply (fixedCongr .refl p).mpr
    exact (stepApply _ _ _ _).trans (boxCongr
      ((Beta.app .refl (fstBox _ _)).trans l)
      ((Beta.app (.app .refl (fstBox _ _)) (sndBox _ _)).trans r))

def chain (Q : Closed) : Nat → Closed
  | 0 => const (const ident)
  | n+1 => step Q (chain Q n)

theorem empty (Q A X : Closed) :
    Fixed (chain Q 0 ·ₗ A) X ↔ Beta X ident := by
  have h : Beta (chain Q 0 ·ₗ A ·ₗ X) ident :=
    (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  exact ⟨fun e => e.symm.trans h,fun e => h.trans e.symm⟩

def full (B : Closed) : Nat → Closed
  | 0 => ident
  | n+1 => box B (full B n)

theorem stop (r : ∀ x : Closed, Fixed (Q ·ₗ B) x ↔ Beta x B) (n : Nat) (X : Closed) :
    Fixed (chain Q n ·ₗ B) X ↔ Beta X (full B n) := by
  induction n generalizing X with
  | zero => exact empty _ _ _
  | succ n ih =>
    rw [chain,stepIff,full]
    constructor
    · rintro ⟨x,t,p,h,k⟩
      have e := (r x).mp h
      exact p.trans (boxCongr e ((ih t).mp ((fixedCongr (.app .refl e) .refl).mp k)))
    · intro p
      exact ⟨B,_,p,(r B).mpr .refl,(ih _).mpr .refl⟩

/-- An index counts the initial copies of A. All remaining entries are B. -/
def cut (A B : Closed) : (n : Nat) → Fin (n+1) → Closed
  | 0, _ => ident
  | n+1, i => Fin.cases (box B (full B n)) (fun k => box A (cut A B n k)) i

theorem distinct (d : ¬ Beta A B) (n : Nat) (i j : Fin (n+1))
    (e : Beta (cut A B n i) (cut A B n j)) : i = j := by
  induction n with
  | zero => exact Fin.ext (by omega)
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (d (project e).1.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (d (project e).1)
      | succ j => exact congrArg Fin.succ (ih i j (project e).2)

theorem classify (r : Rows Q A B) (n : Nat) (X : Closed) :
    Fixed (chain Q n ·ₗ A) X ↔ ∃ i, Beta X (cut A B n i) := by
  induction n generalizing X with
  | zero =>
    rw [empty]
    exact ⟨fun e => ⟨0,e⟩,fun ⟨_,e⟩ => e⟩
  | succ n ih =>
    rw [chain,stepIff]
    constructor
    · rintro ⟨x,t,p,h,k⟩
      rcases (r.1.2 x).mp h with e | e
      · obtain ⟨i,a⟩ := (ih t).mp ((fixedCongr (.app .refl e) .refl).mp k)
        exact ⟨i.succ,p.trans (boxCongr e a)⟩
      · have b := (stop r.2 n t).mp ((fixedCongr (.app .refl e) .refl).mp k)
        exact ⟨0,p.trans (boxCongr e b)⟩
    · rintro ⟨i,p⟩
      cases i using Fin.cases with
      | zero => exact ⟨B,_,p,(r.1.2 _).mpr (.inr .refl),(stop r.2 n _).mpr .refl⟩
      | succ j => exact ⟨A,_,p,(r.1.2 _).mpr (.inl .refl),(ih _).mpr ⟨j,.refl⟩⟩

theorem every (r : Rows Q A B) (n : Nat) :
    Exactly (Fixed (chain Q n ·ₗ A)) (n+1) :=
  ⟨cut A B n,distinct r.1.1 n,classify r n⟩

theorem onPair (Q H A X Y : Closed) :
    Fixed (step Q H ·ₗ A) (box X Y) ↔ Fixed (Q ·ₗ A) X ∧ Fixed (H ·ₗ X) Y := by
  rw [stepIff]
  constructor
  · rintro ⟨x,t,p,h,k⟩
    obtain ⟨e,f⟩ := project p
    exact ⟨(fixedCongr .refl e).mpr h,(fixedCongr (.app .refl e) f).mpr k⟩
  · exact fun ⟨h,k⟩ => ⟨_,_,.refl,h,k⟩

theorem lengthTwo (Q A x y : Closed) :
    Fixed (chain Q 2 ·ₗ A) (box x (box y ident)) ↔
      Fixed (Q ·ₗ A) x ∧ Fixed (Q ·ₗ x) y := by
  rw [chain,onPair,chain,onPair,empty]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,.refl⟩⟩

/-- Testing which words of length two occur suffices. Here x,y range
    over all closed terms, not just the two letters. -/
def Three (Q A B : Closed) :=
  ¬ Beta A B ∧ ∀ x y : Closed, Fixed (chain Q 2 ·ₗ A) (box x (box y ident)) ↔
    (Beta x A ∧ (Beta y A ∨ Beta y B)) ∨ (Beta x B ∧ Beta y B)

theorem criterion : Rows Q A B ↔ Three Q A B := by
  constructor
  · intro r
    refine ⟨r.1.1,?_⟩
    intro x y
    rw [lengthTwo]
    constructor
    · rintro ⟨f,g⟩
      rcases (r.1.2 x).mp f with e | e
      · exact .inl ⟨e,(r.1.2 y).mp ((fixedCongr (.app .refl e) .refl).mp g)⟩
      · exact .inr ⟨e,(r.2 y).mp ((fixedCongr (.app .refl e) .refl).mp g)⟩
    · rintro (⟨e,u⟩|⟨e,v⟩)
      · exact ⟨(r.1.2 x).mpr (.inl e),(fixedCongr (.app .refl e) .refl).mpr ((r.1.2 y).mpr u)⟩
      · exact ⟨(r.1.2 x).mpr (.inr e),(fixedCongr (.app .refl e) .refl).mpr ((r.2 y).mpr v)⟩
  · rintro ⟨d,h⟩
    have eqs (x y : Closed) := (lengthTwo Q A x y).symm.trans (h x y)
    have first (x : Closed) : Fixed (Q ·ₗ A) x ↔ Beta x A ∨ Beta x B := by
      constructor
      · intro p
        rcases (eqs _ _).mp ⟨p,pointFixed _⟩ with e|e
        · exact .inl e.1
        · exact .inr e.1
      · rintro (e|e)
        · exact ((eqs x B).mpr (.inl ⟨e,.inr .refl⟩)).1
        · exact ((eqs x B).mpr (.inr ⟨e,.refl⟩)).1
    refine ⟨⟨d,first⟩,?_⟩
    intro y
    constructor
    · intro p
      rcases (eqs B y).mp ⟨(first B).mpr (.inr .refl),p⟩ with e|e
      · exact False.elim (d e.1.symm)
      · exact e.2
    · exact fun e => ((eqs B y).mpr (.inr ⟨.refl,e⟩)).2

/-- In the first orientation a row is an iterate. In the second it
    is constant after a delay. Both equations range over all closed X. -/
def Delay (P F A B : Closed) (d n : Nat) :=
  (∀ X, Beta (P ·ₗ A ·ₗ X) (it F d X)) ∧
  (∀ X, Beta (P ·ₗ B ·ₗ it F n X) B)

def atDepth (P F : Closed) (t : Nat) : Closed := lam (lam
  (ren some (ren some P) ·ₗ var (some none) ·ₗ it (ren some (ren some F)) t (var none)))

theorem depthApply (P F a x : Closed) (t : Nat) :
    Beta (atDepth P F t ·ₗ a ·ₗ x) (P ·ₗ a ·ₗ it F t x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, itSub, up, plug, BohmSeed.shift, cancel]
  apply Beta.trans Beta.root
  simp only [sub, itSub, plug, cancel]
  exact .refl

theorem depthIff (h : Delay P F A B d n) (t : Nat) (l : n ≤ t) :
    Rows (atDepth P F t) A B ↔
      ¬ Beta A B ∧ ∀ X, Beta (it F (t+d) X) X ↔ Beta X A ∨ Beta X B := by
  have a (x : Closed) : Beta (atDepth P F t ·ₗ A ·ₗ x) (it F (t+d) x) := by
    rw [itAdd]
    exact (depthApply _ _ _ _ _).trans (h.1 _)
  have b (x : Closed) : Beta (atDepth P F t ·ₗ B ·ₗ x) B := by
    apply (depthApply _ _ _ _ _).trans
    rw [← Nat.sub_add_cancel l, itAdd]
    exact h.2 _
  constructor
  · intro r
    exact ⟨r.1.1,fun x => ⟨fun p => (r.1.2 x).mp ((a x).trans p),
      fun p => (a x).symm.trans ((r.1.2 x).mpr p)⟩⟩
  · rintro ⟨e,r⟩
    exact ⟨⟨e,fun x => ⟨fun p => (r x).mp ((a x).symm.trans p),
      fun p => (a x).trans ((r x).mpr p)⟩⟩,
      fun x => ⟨fun p => p.symm.trans (b x),fun p => (b x).trans p.symm⟩⟩

theorem odd (c : ∀ X, Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X)) (m : Nat) (X : Closed) :
    Beta (it F (m+m+1) X) (F ·ₗ X) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    rw [show m+1+(m+1)+1 = m+m+1+2 by omega]
    exact (Beta.app .refl (.app .refl ih)).trans (c X)

theorem fromCube (r : Two F A B) (h : Delay P F A B d n)
    (c : ∀ X, Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X)) :
    Rows (atDepth P F (n+n+d+1)) A B := by
  apply (depthIff h _ (by omega)).mpr
  refine ⟨r.1,fun X => ?_⟩
  rw [show n+n+d+1+d = (n+d)+(n+d)+1 by omega]
  have e := odd c (n+d) X
  exact ⟨fun f => (r.2 _).mp (e.symm.trans f),fun p => e.trans ((r.2 _).mpr p)⟩

theorem reversal {C R : Closed} (r : SwapLabels.Realizes 1 C) (h : Retracts C R)
    (p : Delay P (after R) (pointAt C (0 : Fin 2)) (pointAt C (1 : Fin 2)) d n)
    (m : Nat) : ∃ G, Exactly (Fixed G) (m+1) := by
  have f : Two (after R) (pointAt C (0 : Fin 2)) (pointAt C (1 : Fin 2)) := by
    refine ⟨fun e => (by decide : (0 : Fin 2) ≠ 1) (pointAtDistinct r _ _ e),?_⟩
    intro X
    rw [afterIff h,restrictedIff r]
    constructor
    · rintro ⟨i,e⟩
      have split : i = 0 ∨ i = 1 := by
        have e : i.val = 0 ∨ i.val = 1 := by omega
        exact e.imp (fun p => Fin.ext p) (fun p => Fin.ext p)
      rcases split with rfl|rfl
      · exact .inl e
      · exact .inr e
    · rintro (e|e)
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
  exact ⟨_,every (fromCube f p (cube h)) m⟩

/-- A singleton pointing the other way can be used if a closed
    map exchanges the two parameters. -/
def change (Q H : Closed) : Closed :=
  lam (ren some Q ·ₗ (ren some H ·ₗ var none))

theorem changeApply (Q H X : Closed) :
    Beta (change Q H ·ₗ X) (Q ·ₗ (H ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .refl

theorem otherWay (u : Two (Q ·ₗ A) A B)
    (v : ∀ x : Closed, Fixed (Q ·ₗ B) x ↔ Beta x A)
    (a : Beta (H ·ₗ A) B) (b : Beta (H ·ₗ B) A) : Rows (change Q H) B A := by
  have l := (changeApply Q H B).trans (.app .refl b)
  have r := (changeApply Q H A).trans (.app .refl a)
  refine ⟨⟨fun e => u.1 e.symm,fun x => ?_⟩,fun x => (fixedCongr r .refl).trans (v x)⟩
  exact (fixedCongr l .refl).trans ((u.2 x).trans or_comm)

theorem infiniteHead (h : Infinite (Q ·ₗ A)) (m : Nat) :
    Infinite (chain Q (m+1) ·ₗ A) := by
  obtain ⟨f,u,d⟩ := h
  refine ⟨fun i => box (f i) (point (chain Q m ·ₗ f i)),?_,?_⟩
  · exact fun i => (onPair _ _ _ _ _).mpr ⟨u i,pointFixed _⟩
  · exact fun i j e => d i j (project e).1

/-- On the two Church selectors this has the OR table. Its first
    row also fixes every other closed term. -/
def selector : Closed := lam (var none ·ₗ Factor.K)

theorem rowAll : Beta (selector ·ₗ const ident) ident :=
  Beta.root.trans (constApply _ _)

theorem rowOne (x : Closed) :
    Fixed (selector ·ₗ Factor.K) x ↔ Beta x Factor.K := by
  have e : Beta (selector ·ₗ Factor.K) (const Factor.K) := Beta.root.trans Beta.root
  have p := (Beta.app e (Beta.refl (m := x))).trans (constApply _ _)
  exact ⟨fun h => h.symm.trans p,fun h => p.trans h.symm⟩

theorem parameters : ¬ Beta (const ident) Factor.K := by
  intro h
  have a : Beta (const ident ·ₗ witness 0 ·ₗ witness 1) (witness 1) :=
    (Beta.app (constApply _ _) .refl).trans Beta.root
  have b : Beta (Factor.K ·ₗ witness 0 ·ₗ witness 1) (witness 0) :=
    (Beta.app Beta.root .refl).trans (constApply _ _)
  exact Nat.zero_ne_one (witnessDistinct 0 1
    (b.symm.trans ((Beta.app (.app h.symm .refl) .refl).trans a)))

theorem tableControl (m : Nat) :
    Factor.normal selector = true ∧
    (∀ x : Closed, Fixed (selector ·ₗ const ident) x) ∧
    (∀ x : Closed, Fixed (chain selector m ·ₗ Factor.K) x ↔ Beta x (full Factor.K m)) ∧
    Infinite (chain selector (m+1) ·ₗ const ident) := by
  have a (x : Closed) : Fixed (selector ·ₗ const ident) x :=
    (Beta.app rowAll .refl).trans Beta.root
  exact ⟨rfl,a,stop rowOne m,infiniteHead ⟨witness,fun i => a _,witnessDistinct⟩ m⟩

end FrontierResearch.Spectrum
