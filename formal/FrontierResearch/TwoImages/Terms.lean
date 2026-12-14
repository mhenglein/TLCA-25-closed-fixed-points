import FrontierResearch.LiteralReturn.Range
import FrontierResearch.TwoClasses.Gate

/-! One link, repeated. The starting index is a Church pair.
    The second address exchanges its children. -/
namespace FrontierResearch.TwoImages.Terms
open T Stages WeakHead
open Injective (box subBox boxCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α β : Type} {X : Closed}

def exchange : Closed := lam (lam (box (var none) (var (some none))))
def swapIndex : Closed := lam (var none ·ₗ ren some exchange)
def book (t : Closed) : Data := ⟨ident,ident,swapIndex,t⟩

theorem leftPath (a b : Closed) (k : Nat) :
    Path (index (book (box a b)) k) (box a b) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact .step .root ih

theorem firstPath (a b : Closed) (k : Nat) :
    Path (entry (book (box a b)) k) (box a b) := .step .root (leftPath _ _ _)

theorem secondPath (a b : Closed) (k : Nat) :
    Path (twice (book (box a b)) k) (box b a) := by
  let t := index (book (box a b)) k
  have h : Path (swapIndex ·ₗ t) (box b a) := by
    apply Path.step .root
    rw [sub,cancel]
    apply (Stages.left (leftPath a b k) exchange).trans
    apply Path.step .root
    rw [sub,sub,cancel,cancel]
    apply Path.step (.left .root)
    simp only [sub,subBox,up,plug]
    apply Path.step .root
    rw [subBox,cancel]
    exact .refl
  exact .step .root h

theorem through {M : Closed} {b d : Body} (p : Path M (lam b)) (r : Red M (lam d)) :
    Red (lam b) (lam d) := by
  generalize eq : lam b = v at *
  induction p with
  | refl => exact r
  | step h _ ih =>
    rcases Shorten.expose h r with w|w
    · cases w with | lam => cases h
    exact ih w eq

def liftBody (m : Body) : T (Option α) := ren (Option.map Empty.elim) m

theorem liftSub (ρ : α → T β) (m : Body) :
    sub (up ρ) (liftBody m) = liftBody m := by
  rw [liftBody,subRen,liftBody,BohmSeed.renAsSub]
  congr 1
  funext x
  cases x with
  | none => rfl
  | some x => nomatch x

theorem liftSelf (m : Body) : (liftBody m : Body) = m := by
  rw [liftBody,BohmSeed.renAsSub]
  have e : (fun x => var (Option.map (Empty.elim : Empty → Empty) x)) = @var (Option Empty) := by
    funext x
    cases x with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]

def label (t u : T α) : T α :=
  lam (liftBody (Stages.F (book ident)) ·ₗ ren some t ·ₗ (var none ·ₗ ren some u) ·ₗ
    (liftBody (Stages.G (book ident)) ·ₗ ren some t))

theorem labelSub (ρ : α → T β) (t u : T α) :
    sub ρ (label t u) = label (sub ρ t) (sub ρ u) := by
  simp only [label,sub,liftSub,BohmSeed.shift,up]

theorem literal (t u : Closed) : label t u = LiteralReturn.J (book t) u := by
  rw [label,liftSelf,liftSelf,LiteralReturn.J,outBody]
  rfl

def data (t x y : T α) : T α := box (label t (box x y)) (label t (box y x))
theorem dataSub (ρ : α → T β) (t x y : T α) :
    sub ρ (data t x y) = data (sub ρ t) (sub ρ x) (sub ρ y) := by
  simp only [data,subBox,labelSub]

def core (p q u t : T α) : T α := data (box (u ·ₗ p) (u ·ₗ q)) (u ·ₗ p) (u ·ₗ t)
def bodyAt (p q u : T α) : T α := lam (core (ren some p) (ren some q) (ren some u) (var none))
def half (p q : Closed) := lam (bodyAt (ren some p) (ren some q) (var none ·ₗ var none))
def rootAt (p q : Closed) := half p q ·ₗ half p q
def state (p q t : Closed) := rootAt p q ·ₗ t
abbrev A (p q : Closed) := state p q p
abbrev B (p q : Closed) := state p q q
abbrev seed (p q : Closed) := box (A p q) (B p q)
def output (p q t : Closed) := data (seed p q) (A p q) (state p q t)

theorem coreSub (ρ : α → T β) (p q u t : T α) :
    sub ρ (core p q u t) = core (sub ρ p) (sub ρ q) (sub ρ u) (sub ρ t) := by
  simp only [core,dataSub,subBox,sub]

theorem stepOne (p q : Closed) :
    WeakHead.Head (rootAt p q) (bodyAt p q (rootAt p q)) := by
  apply Stages.fire
  simp only [bodyAt,sub,coreSub,BohmSeed.shift,cancel]
  rfl

theorem stepTwo (p q t : Closed) :
    WeakHead.Head (bodyAt p q (rootAt p q) ·ₗ t) (output p q t) := by
  apply Stages.fire
  rw [coreSub,cancel,cancel,cancel]
  rfl

theorem opens (p q t : Closed) : Red (state p q t) (output p q t) :=
  .step (WeakHead.Head.left (x := t) (stepOne p q)).par (.step (stepTwo p q t).par .refl)

theorem casesAt {p q t : Closed} (h : Red (state p q t) X) :
    TwoClasses.Gate.Pending t X ∨ Red (output p q t) X := by
  rcases Shorten.expose (.left (stepOne p q)) h with v|v
  · exact .inl (TwoClasses.Gate.pending v)
  exact (Shorten.expose (stepTwo p q t) v).imp TwoClasses.Gate.pending id

end FrontierResearch.TwoImages.Terms
