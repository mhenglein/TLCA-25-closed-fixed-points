import FrontierResearch

/-! Every closed fixed-set problem occurs for a simply typable normal combinator.
    Only the input combinator receives a simple type. Fixed points use pure β. -/
namespace FrontierResearch.Factor
open T
variable {A B : Type}

local infixl:70 " ·ₗ " => T.app

def I : T A := lam (var none)
def K : T A := lam (lam (var (some none)))
def S : T A := lam (lam (lam
  (var (some (some none)) ·ₗ var none ·ₗ (var (some none) ·ₗ var none))))
def J : T A := lam (lam (var (some none) ·ₗ var none))

/-- Combinatory syntax with variables. -/
inductive Tree (A : Type) where
  | leaf (x : A)
  | s | k | i
  | node (l r : Tree A)

def eval : Tree A → T A
  | .leaf x => var x
  | .s => S
  | .k => K
  | .i => I
  | .node l r => eval l ·ₗ eval r

def bracket : Tree (Option A) → Tree A
  | .leaf none => .i
  | .leaf (some x) => .node .k (.leaf x)
  | .s => .node .k .s
  | .k => .node .k .k
  | .i => .node .k .i
  | .node l r => .node (.node .s (bracket l)) (bracket r)

def compile {A : Type} : T A → Tree A
  | var x => .leaf x
  | lam b => bracket (compile b)
  | app l r => .node (compile l) (compile r)

theorem weaken {m n : T A} (h : Beta m n) (r : A → B) :
    Beta (ren r m) (ren r n) := by
  obtain ⟨_, a, b⟩ := churchRosser.mp h
  exact churchRosser.mpr ⟨_, a.map (fun x => x.rename r), b.map (fun x => x.rename r)⟩

theorem openBinder {m : T A} {b : T (Option A)} (h : Beta m (lam b)) :
    Beta (ren some m ·ₗ var none) b := by
  apply Beta.trans (Beta.app (weaken h some) .refl)
  rw [ren]
  apply Beta.trans Beta.root
  rw [subRen]
  have e : (fun x : Option A => plug (var none) (Option.map some x)) = var := by
    funext x
    cases x <;> rfl
  rw [e, subId]
  exact .refl

theorem applyS (a b : T A) :
    Beta (S ·ₗ a ·ₗ b)
      (lam (ren some a ·ₗ var none ·ₗ (ren some b ·ₗ var none))) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, up, plug]
  apply Beta.trans Beta.root
  simp only [sub, up]
  have eq : sub (up (plug b)) (ren some (ren some a)) = ren some a := by
    rw [subRen, subRen]
    exact (subRen a some var).symm.trans (subId _)
  rw [eq]
  exact .refl

theorem bracketSound (e : Tree (Option A)) : Beta (eval (bracket e)) (lam (eval e)) := by
  induction e with
  | leaf x => cases x with
    | none => exact .refl
    | some => exact .root
  | s | k | i => exact .root
  | node l r ih jh =>
    exact (applyS _ _).trans (.lam (.app (openBinder ih) (openBinder jh)))

theorem compileSound (m : T A) : Beta (eval (compile m)) m := by
  induction m with
  | var => exact .refl
  | app _ _ l r => exact .app l r
  | lam _ ih => exact (bracketSound _).trans (.lam ih)

abbrev Program := Tree Empty

def fold (a s k i : T A) : Program → T A
  | .leaf x => nomatch x
  | .s => s
  | .k => k
  | .i => i
  | .node l r => a ·ₗ fold a s k i l ·ₗ fold a s k i r

theorem subFold (σ : A → T B) (a s k i : T A) (e : Program) :
    sub σ (fold a s k i e) = fold (sub σ a) (sub σ s) (sub σ k) (sub σ i) e := by
  induction e with
  | leaf x => nomatch x
  | node l r ih jh => simp only [fold, sub, ih, jh]
  | _ => rfl

theorem foldEval (e : Program) : Beta (fold J S K I e) (eval e) := by
  induction e with
  | leaf x => nomatch x
  | s | k | i => exact .refl
  | node _ _ l r =>
    apply Beta.trans (Beta.app (Beta.app .refl l) r)
    apply Beta.trans (Beta.app Beta.root .refl)
    simp only [sub, up]
    apply Beta.trans Beta.root
    rw [sub, cancel]
    exact .refl

/-- Church encoding λa s k i. fold a s k i e. -/
def dataTerm (e : Program) : T A :=
  lam (lam (lam (lam (fold (var (some (some (some none))))
    (var (some (some none))) (var (some none)) (var none) e))))

theorem decode (e : Program) : Beta (dataTerm e ·ₗ J ·ₗ S ·ₗ K ·ₗ I) (eval e) := by
  apply Beta.trans (Beta.app (Beta.app (Beta.app Beta.root .refl) .refl) .refl)
  simp only [sub, subFold, up, plug]
  apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
  simp only [sub, subFold, up]
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, subFold, up]
  apply Beta.trans Beta.root
  rw [subFold]
  exact foldEval e

/-- P = λz q. q J S K I z, independent of the program. -/
def run : T A :=
  lam (lam (var none ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ var (some none)))

/-- G = λx y. y (x P Q). -/
def later (e : Program) : Closed :=
  lam (lam (var none ·ₗ (var (some none) ·ₗ run ·ₗ dataTerm e)))

def pack (z : Closed) : Closed := lam (var none ·ₗ ren some z)
def read (e : Program) (x : Closed) : Closed := x ·ₗ run ·ₗ dataTerm e

theorem packCongr {x y : Closed} (h : Beta x y) : Beta (pack x) (pack y) :=
  .lam (.app .refl (weaken h some))

theorem readCongr (e : Program) {x y : Closed} (h : Beta x y) :
    Beta (read e x) (read e y) := .app (.app h .refl) .refl

theorem renFold (ρ : A → B) (a s k i : T A) (e : Program) :
    ren ρ (fold a s k i e) = fold (ren ρ a) (ren ρ s) (ren ρ k) (ren ρ i) e := by
  induction e with
  | leaf x => nomatch x
  | node l r ih jh => simp only [fold, ren, ih, jh]
  | _ => rfl

theorem packRead (e : Program) (x : Closed) :
    Beta (pack (read e x)) (later e ·ₗ x) := by
  apply Beta.symm
  apply Beta.trans Beta.root
  simp only [pack, read, sub, up, ren, dataTerm, subFold, renFold]
  exact .refl

theorem readPack (F z : Closed) :
    Beta (read (compile F) (pack z)) (F ·ₗ z) := by
  unfold read pack
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub, cancel]
  change Beta (run ·ₗ z ·ₗ _) _
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, up]
  apply Beta.trans Beta.root
  simp only [sub, cancel]
  exact .app ((decode _).trans (compileSound F)) .refl

theorem packFixed {F z : Closed} (h : Fixed F z) :
    Fixed (later (compile F)) (pack z) :=
  (packRead _ _).symm.trans (packCongr ((readPack _ _).trans h))

theorem readFixed {F x : Closed} (h : Fixed (later (compile F)) x) :
    Fixed F (read (compile F) x) :=
  (readPack _ _).symm.trans (readCongr _ ((packRead _ _).trans h))

/-- A bijection, given by explicit two-sided inverse maps. -/
structure Iso (U V : Type 1) where
  toFun : U → V
  fromFun : V → U
  left : ∀ u, fromFun (toFun u) = u
  right : ∀ v, toFun (fromFun v) = v

def classMap {F G : Closed} (f : Closed → Closed)
    (hf : ∀ {x}, Fixed F x → Fixed G (f x))
    (he : ∀ {x y}, Beta x y → Beta (f x) (f y)) :
    Classes F → Classes G :=
  Quotient.lift (fun x => cls G (f x.val) (hf x.property))
    (fun _ _ h => Quotient.sound (he h))

def fixedIso (F : Closed) : Iso (Classes F) (Classes (later (compile F))) where
  toFun := classMap pack packFixed packCongr
  fromFun := classMap (read (compile F)) readFixed (readCongr _)
  left := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound ((readPack F z).trans h)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound ((packRead _ z).trans h)

/-- True exactly when no application has an abstraction on its left,
    recursively including applications under binders. -/
def absHead : T A → Bool
  | lam _ => true
  | _ => false

def normal {A : Type} : T A → Bool
  | var _ => true
  | app m n => !absHead m && normal m && normal n
  | lam m => normal m

theorem foldNormal (a s k i : A) (e : Program) :
    normal (fold (var a) (var s) (var k) (var i) e) = true := by
  induction e with
  | leaf x => nomatch x
  | node _ _ l r => simp only [fold, normal, absHead, l, r]; rfl
  | _ => rfl

theorem laterNormal (e : Program) : normal (later e) = true := by
  change (true && normal (fold _ _ _ _ e)) = true
  rw [foldNormal]
  rfl

/-- Simple arrows over a single ground type. -/
inductive Ty where
  | o
  | arr : Ty → Ty → Ty
open Ty
local infixr:61 " ⇒ₜ " => Ty.arr

def extend (Γ : A → Ty) (t : Ty) : Option A → Ty
  | none => t
  | some x => Γ x

inductive Typed : {A : Type} → (A → Ty) → T A → Ty → Prop where
  | var {A : Type} {Γ : A → Ty} (x : A) : Typed Γ (var x) (Γ x)
  | app {A : Type} {Γ : A → Ty} {a b : T A} {s t : Ty} :
      Typed Γ a (s ⇒ₜ t) → Typed Γ b s → Typed Γ (app a b) t
  | lam {A : Type} {Γ : A → Ty} {b : T (Option A)} {s t : Ty} :
      Typed (extend Γ s) b t → Typed Γ (lam b) (s ⇒ₜ t)

def iTy := o ⇒ₜ o
def kTy := o ⇒ₜ o ⇒ₜ o
def sTy := kTy ⇒ₜ iTy ⇒ₜ o ⇒ₜ o
def jTy := iTy ⇒ₜ o ⇒ₜ o
def dataTy := kTy ⇒ₜ o ⇒ₜ o ⇒ₜ o ⇒ₜ o
def runTy := o ⇒ₜ (jTy ⇒ₜ sTy ⇒ₜ kTy ⇒ₜ iTy ⇒ₜ o ⇒ₜ o) ⇒ₜ o
def laterTy := (runTy ⇒ₜ dataTy ⇒ₜ o) ⇒ₜ iTy ⇒ₜ o

variable {Γ : A → Ty}

theorem typedI : Typed Γ I iTy := .lam (.var _)
theorem typedK : Typed Γ K kTy := .lam (.lam (.var _))
theorem typedS : Typed Γ S sTy :=
  .lam (.lam (.lam (.app (.app (.var _) (.var _)) (.app (.var _) (.var _)))))
theorem typedJ : Typed Γ J jTy := .lam (.lam (.app (.var _) (.var _)))

theorem typedData (e : Program) : Typed Γ (dataTerm e) dataTy := by
  refine .lam (.lam (.lam (.lam ?_)))
  induction e with
  | leaf x => nomatch x
  | s | k | i => exact .var _
  | node _ _ ih jh => exact .app (.app (.var _) ih) jh

theorem typedRun : Typed Γ run runTy :=
  .lam (.lam (.app (.app (.app (.app (.app (.var _) typedJ) typedS) typedK) typedI) (.var _)))

theorem typedLater (e : Program) : Typed Empty.elim (later e) laterTy :=
  .lam (.lam (.app (.var _) (.app (.app (.var _) typedRun) (typedData _))))


/-- Every fixed-set cardinality is realized by this one normal form schema. -/
theorem representation (F : Closed) :
    ∃ e : Program, normal (later e) = true ∧ Typed Empty.elim (later e) laterTy ∧
      Nonempty (Iso (Classes F) (Classes (later e))) :=
  ⟨compile F, laterNormal _, typedLater _, ⟨fixedIso F⟩⟩

theorem uniqueBack {F : Closed} (h : Unique (later (compile F))) : Unique F := by
  obtain ⟨x, hx, only⟩ := h
  refine ⟨_, readFixed hx, ?_⟩
  intro y hy
  exact ((readPack F y).trans hy).symm.trans (readCongr _ (only _ (packFixed hy)))

theorem infiniteBack {F : Closed} (h : Infinite (later (compile F))) : Infinite F := by
  obtain ⟨u, hu, sep⟩ := h
  refine ⟨fun i => read (compile F) (u i), fun i => readFixed (hu i), ?_⟩
  intro i j eq
  have inv (l : Nat) := (packRead _ (u l)).trans (hu l)
  exact sep i j ((inv i).symm.trans ((packCongr eq).trans (inv j)))

theorem dichotomyIff : Dichotomy ↔ ∀ e : Program, Unique (later e) ∨ Infinite (later e) := by
  constructor
  · exact fun h e => h (later e)
  · intro h F
    exact (h (compile F)).imp uniqueBack infiniteBack

/-- The identity and the constant identity separate the two possible endpoints.
    The normal form schema supports both at exactly the same simple type. -/
theorem identityCase : Infinite (later (compile ident)) := by
  refine ⟨fun i => pack (witness i), fun i => packFixed (identFixed _), ?_⟩
  intro i j eq
  have inv (l : Nat) := (readPack ident (witness l)).trans (identFixed _)
  exact witnessDistinct i j ((inv i).symm.trans
    ((readCongr (compile ident) eq).trans (inv j)))

theorem constantCase (M : Closed) : Unique (later (compile (const M))) := by
  refine ⟨pack M, packFixed (constApply M M), ?_⟩
  intro x hx
  have eq := (Beta.symm (readFixed hx)).trans (constApply M _)
  exact ((packRead _ x).trans hx).symm.trans (packCongr eq)

/-- The maps need not be inverse away from the fixed points. -/
theorem outside :
    ¬ Beta (read (compile (const ident)) (pack (witness 1))) (witness 1) := by
  intro eq
  exact negativeControl ((readPack (const ident) _).symm.trans eq)

def self : Closed := lam (var none ·ₗ var none)
def omegaTerm := self ·ₗ self

theorem omegaControl :
    normal omegaTerm = false ∧ (∀ y, Red omegaTerm y → y = omegaTerm) ∧
    normal (later (compile omegaTerm)) = true := by
  have d : Rigid self := rigidLam (rigidSpine none 1)
  have w : Rigid omegaTerm := by
    intro n h
    cases h with
    | app l r => rw [d l, d r]; rfl
    | root l r =>
      cases d r
      cases rigidSpine none 1 l
      rfl
  exact ⟨rfl, fun _ h => w.eq h, laterNormal _⟩

/-- Witness the position of a β-redex, even if the contraction would
    reproduce exactly the same syntax. -/
inductive HasRedex : {A : Type} → T A → Prop where
  | root {A : Type} (m : T (Option A)) (n : T A) : HasRedex (app (lam m) n)
  | left {A : Type} {m n : T A} : HasRedex m → HasRedex (app m n)
  | right {A : Type} {m n : T A} : HasRedex n → HasRedex (app m n)
  | body {A : Type} {b : T (Option A)} : HasRedex b → HasRedex (lam b)

theorem noRedex {m : T A} (h : normal m = true) : ¬ HasRedex m := by
  intro d
  induction d with
  | root _ _ => contradiction
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp h).2
  | body _ ih => exact ih h

theorem normalIff (m : T A) : normal m = true ↔ ¬ HasRedex m := by
  refine ⟨noRedex, ?_⟩
  induction m with
  | var _ => intro; rfl
  | lam _ ih => exact fun h => ih fun d => h (.body d)
  | app a b l r =>
    intro h
    have f : absHead a = false := by
      cases a with
      | lam u => exact (h (.root u b)).elim
      | _ => rfl
    rw [normal, f, l (fun d => h (.left d)), r (fun d => h (.right d))]
    rfl

theorem normalRigid {m : T A} (h : normal m = true) : Rigid m := by
  intro n p
  induction p with
  | var _ => rfl
  | lam _ ih => exact congrArg lam (ih h)
  | app _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rw [l (Bool.and_eq_true_iff.mp hl).2, r hr]
  | root _ _ => exact (noRedex h (.root _ _)).elim

/-- Packing Ω leaves a redex under the binder, with no way to remove it. -/
theorem packOmegaRigid : Rigid (pack omegaTerm) := by
  apply rigidLam
  intro _ k
  cases k with
  | app a b =>
    cases a
    have d : Rigid (ren (some : Empty → Option Empty) self) :=
      rigidLam (rigidSpine none 1)
    cases b with
    | app l r => rw [d l, d r]; rfl
    | root l r =>
      cases d r
      cases rigidSpine none 1 l
      rfl

/-- The normal combinator encoding the constant Ω has exactly one fixed
    class. Even that class has no representative in normal form. -/
theorem noNormalPoint :
    let G := later (compile (const omegaTerm))
    normal G = true ∧ Unique G ∧ ∀ x, Fixed G x → normal x ≠ true := by
  refine ⟨laterNormal _, constantCase _, ?_⟩
  intro x hx hn
  have hb := packFixed (constApply omegaTerm omegaTerm)
  obtain ⟨_, _, only⟩ := constantCase omegaTerm
  have eq := rigidBeta (normalRigid hn) packOmegaRigid
    ((only _ hx).trans (only _ hb).symm)
  rw [eq] at hn
  contradiction

end FrontierResearch.Factor
