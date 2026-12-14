import FrontierResearch.FiniteReturn.Late

/-! Attach a pair which becomes symmetric exactly when the input is
fixed. Arbitrary nonterminating waits need no reversal equation. -/
namespace FrontierResearch.FiniteReturn.Selective
open T Stages LiteralReturn Table Kernel SwapLabels Projection
open Injective (box)
open Wait (Zero)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {r : Rows} {G t X u v x y : Closed} {j : Fin 2} {i n : Nat}

theorem exactIffE (s : ListData c r) (w : Covers c) (h : Compatible r) :
    Realizes 1 (op c 0) := by
  have d : Respects r (PairRel 1) := ⟨fun g => g,flipE,transE,pairRelReverse,h⟩
  intro u v x y
  exact ⟨Descent.reflects s d,fun p =>
    (labels c _ _).trans ((preserves w p).trans (labels c _ _).symm)⟩

theorem spare (s : ListData c r) (h : Compatible r) (b : ∀ i, Spare.Blank r (2*i+1)) :
    Infinite (candidate c) ∧ ∀ i, ¬ InRange (op c 0) (escape c (2*i+1)) := by
  have incl : Spare.Incl r (Both r) := fun x => .inl x
  let w := Spare.widen s incl
  exact ⟨Spare.infinite w h b,fun i => Spare.off w h (b i)⟩

def first (G : Closed) := G ·ₗ witness 0
def second (G : Closed) (j : Fin 2) := G ·ₗ const (witness j.val) ·ₗ witness 1

theorem active (e : Beta G ident) (j : Fin 2) :
    Beta (first G) (witness 0) ∧ Beta (second G j) (witness j.val) :=
  ⟨(Beta.app e .refl).trans (identFixed _),
    (Beta.app ((Beta.app e .refl).trans (identFixed _)) .refl).trans (constApply _ _)⟩

theorem inactive (e : Zero G) (j : Fin 2) :
    Zero (first G) ∧ Zero (second G j) ∧ ¬ Beta (first G) (second G j) := by
  have z := Wait.zeroApp e (const (witness j.val))
  refine ⟨Wait.zeroApp e _,Wait.zeroApp z _,?_⟩
  intro h
  obtain ⟨_,l,k⟩ := churchRosser.mp h
  obtain ⟨_,p⟩ := Directed.Budget.count l
  obtain ⟨_,q⟩ := Directed.Budget.count k
  obtain ⟨_,_,rfl,_,b⟩ := Directed.Budget.inertApp p (fun d => e _ d)
  obtain ⟨_,_,f,_,m⟩ := Directed.Budget.inertApp q (fun d => z _ d)
  cases (app.inj f).2
  exact witnessNe (by decide) ((Directed.Budget.erase b).sound.trans
    (Directed.Budget.erase m).sound.symm)

theorem symmetric (e : Beta G ident) (j : Fin 2) :
    PairRel 1 (first G) (second G j) (second G j) (first G) := by
  obtain ⟨l,k⟩ := active e j
  exact transE (.inl ⟨l,k⟩) (transE (pairRelSwapSelf j) (.inl ⟨k.symm,l.symm⟩))

theorem neverFixed (c : Data) (t : Closed) (e : Zero G) :
    ¬ Fixed (candidate c) (Wait.input c G t) := by
  intro f
  have b := f.symm.trans (candidateApply c _)
  obtain ⟨_,l,k⟩ := churchRosser.mp (b.trans (Slots.unroll _ _).sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder k
  exact Wait.zero c t e _ l

/-- The same assignment relation contains every E-presentation of its
entry. This gives the local condition needed in the descent. -/
def rows (g : Nat → Closed) (b : Nat → Fin 2) : Rows :=
  fun i u v => ∃ n, i = 2*n ∧ PairRel 1 u v (first (g n)) (second (g n) (b n))

variable {g : Nat → Closed} {b : Nat → Fin 2}

theorem compatible (g : Nat → Closed) (b : Nat → Fin 2) : Compatible (rows g b) := by
  rintro _ _ _ _ _ ⟨n,rfl,p⟩ ⟨m,h,q⟩
  have d : n = m := by omega
  cases d
  exact transE p (flipE q)

theorem odd (g : Nat → Closed) (b : Nat → Fin 2) (i : Nat) :
    Spare.Blank (rows g b) (2*i+1) := by
  rintro _ _ ⟨n,h,_⟩
  omega

theorem allowed (c : Data) (g : Nat → Closed) (b : Nat → Fin 2) (n : Nat)
    (a : Beta G (g n)) (k : Beta t (witness (2*n)))
    (e : Beta (g n) ident ∨ Zero (g n)) :
    Node c (rows g b) (Wait.input c G t) (first (g n)) (second (g n) (b n)) := by
  have p : Beta G ident ∨ Zero G := e.imp (a.trans ·) (Late.zeroBeta a)
  refine .call (Wait.call c k p) ⟨n,rfl,.inl ⟨.refl,.refl⟩⟩ ?_
  intro f
  rcases e with z|z
  · exact ⟨n,rfl,flipE (symmetric z (b n))⟩
  · exact (neverFixed c t (Late.zeroBeta a z) f).elim

def Answers (c : Data) (G t : Closed) (j : Fin 2) :=
  Beta (op c 1 ·ₗ Wait.input c G t) (label (op c 0) (first G) (second G j)) ∧
  Beta (op c 2 ·ₗ Wait.input c G t) (label (op c 0) (second G j) (first G))

theorem eventual (w : Covers c) (p : Answers c G t j) (e : Beta G ident) :
    Beta (Wait.input c G t) (pointAt (op c 0) j) := by
  obtain ⟨z,_,h⟩ := forced w (Wait.fixed c t e) p.1 p.2
  obtain ⟨a,d⟩ := active e j
  have f : Beta (label (op c 0) (first G) (second G j)) (rep (op c 0) j) :=
    .app .refl (Injective.boxCongr a d)
  exact z.trans (Slots.encCongr f (h.symm.trans f))

theorem outcome (w : Covers c) (p : Answers c G t j) (e : Beta G ident ∨ Zero G) :
    (Fixed (candidate c) (Wait.input c G t) ↔ Beta G ident) ∧
    (InRange (op c 0) (Wait.input c G t) ↔ Beta G ident) := by
  refine ⟨⟨?_,Wait.fixed c t⟩,?_,?_⟩
  · intro f
    exact e.resolve_right (fun z => neverFixed c t z f)
  · intro z
    exact e.resolve_right (fun f => Wait.absent c t f z)
  · intro z
    exact rangeIff.mpr ⟨_,_,(forced w (Wait.fixed c t z) p.1 p.2).1⟩

end FrontierResearch.FiniteReturn.Selective
