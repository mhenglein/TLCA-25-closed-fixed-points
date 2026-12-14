import FrontierResearch.VisibleRecursion.Main
import FrontierResearch.Slots
import FrontierResearch.Directed.Delay

/-! Two finite programs with different layer times. Their arguments are
    arbitrary closed terms and may themselves diverge. -/
namespace FrontierResearch.VisibleRecursion.Layers
open T BohmView BohmSeed Bohm Directed.Budget Time Factor Slots
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {A : Type} {a b c : Closed}

def layers : Nat → View Empty
  | 0 => .hole
  | n+1 => packedView (layers n)

theorem packTime (d : Within p X v) : Within p (pack X) (packedView v) := by
  obtain ⟨q,e,u⟩ := d
  have a : See none some (ren some q) v := by
    rw [renAsSub]
    exact u.instantiate (fun _ => rfl)
  refine ⟨pack q,Directed.Budget.map pack
    (fun t => .lam (.app (.var _) (t.rename some))) e, .abs ?_⟩
  have eq : Option.map (@id Empty) = id := by funext x; cases x <;> rfl
  rw [eq]
  exact .ap (.sym _) .sym ((seeMap _ _ _).mpr a)

theorem stripTime (d : Within p (pack X) (packedView v)) : Within p X v := by
  obtain ⟨q,e,u⟩ := d
  generalize eq : pack X = x at e
  induction e generalizing X with
  | done =>
    cases eq
    cases u with
    | abs z =>
      have eq : Option.map (@id Empty) = id := by funext x; cases x <;> rfl
      rw [eq] at z
      cases z with
      | ap _ _ t =>
        have r := ((seeMap v some _).mp t).instantiate (s := plug ident) (g := id)
          (fun x => nomatch x)
        rw [cancel] at r
        exact ⟨_,.done,r⟩
  | more t _ ih =>
    cases eq
    obtain ⟨_,a,rfl⟩ := Recurrence.packStep X t
    obtain ⟨_,r,s⟩ := ih u rfl
    exact ⟨_,.more a r,s⟩

def fastHalf : Closed :=
  lam (lam (wrap (var none ·ₗ var (some none) ·ₗ var none)))

def fast (a : Closed) := fastHalf ·ₗ a ·ₗ fastHalf

theorem fastUnfold (a : Closed) : Rounds 2 (fast a) (pack (fast a)) := by
  apply Steps.more (Par.app (Par.root (.refl _) (.refl _)) (.refl _))
  simp only [sub,wrapSub,plug,up]
  apply Steps.more (Par.root (.refl _) (.refl _))
  simp only [wrapSub,sub,plug,cancel]
  exact .done

theorem quick (a : Closed) (n : Nat) : Within (2*n) (fast a) (layers n) := by
  induction n with
  | zero => exact ⟨_,.done,.skip⟩
  | succ n ih =>
    rw [layers,Nat.mul_succ]
    exact prepend (packTime ih) (fastUnfold a)

def lastHalf (a b : T A) :=
  lam (wrap (var none ·ₗ ren some a ·ₗ ren some b ·ₗ var none))

def middleHalf (a : T A) := lam (lastHalf (ren some a) (var none))
def slowHalf : Closed := lam (middleHalf (var none))
def slow (a b : Closed) := slowHalf ·ₗ a ·ₗ b ·ₗ slowHalf

theorem finalSub (a b : T A) {B : Type} (f : A → T B) :
    sub f (lastHalf a b) = lastHalf (sub f a) (sub f b) := by
  simp only [lastHalf,sub,wrapSub,shift]; rfl

theorem middleSub (a : T A) {B : Type} (f : A → T B) :
    sub f (middleHalf a) = middleHalf (sub f a) := by
  rw [middleHalf,sub,finalSub,shift]; rfl

theorem slowUnfold (a b : Closed) : Rounds 3 (slow a b) (pack (slow a b)) := by
  apply Steps.more (Par.app (.app (Par.root (.refl _) (.refl _)) (.refl _)) (.refl _))
  rw [middleSub]
  apply Steps.more (Par.app (Par.root (.refl _) (.refl _)) (.refl _))
  rw [finalSub,cancel]
  apply Steps.more (Par.root (.refl _) (.refl _))
  simp only [wrapSub,sub,cancel,plug]
  exact .done


open Directed.Delay (Tick)

theorem headStep {m : T (Option Empty)} {a : Closed}
    (b : normal m = true) (c : normal a = true) : Tick (lam m ·ₗ a) (sub (plug a) m) := by
  refine ⟨rfl,?_⟩
  intro q d
  cases d with
  | app l r =>
    rw [normalRigid (m := lam m) b l,normalRigid c r]
    exact .inl rfl
  | root l r =>
    rw [normalRigid b l,normalRigid c r]
    exact .inr rfl

theorem firstTick : Tick (slow ident ident) (middleHalf ident ·ₗ ident ·ₗ slowHalf) := by
  have w := headStep (m := middleHalf (var none)) (a := ident) rfl rfl
  rw [middleSub] at w
  exact (w.arg (p := ident) rfl).arg (p := slowHalf) rfl

theorem secondTick : Tick (middleHalf ident ·ₗ ident ·ₗ slowHalf)
    (lastHalf ident ident ·ₗ slowHalf) := by
  have w := headStep (m := lastHalf (ren some ident) (var none)) (a := ident) rfl rfl
  rw [finalSub,cancel] at w
  exact w.arg (p := slowHalf) rfl

theorem thirdTick : Tick (lastHalf ident ident ·ₗ slowHalf) (pack (slow ident ident)) := by
  have w := headStep (m := wrap
    (var none ·ₗ ren some ident ·ₗ ren some ident ·ₗ var none)) (a := slowHalf) rfl rfl
  simp only [wrapSub,sub,cancel,plug] at w
  exact w

theorem useTick (a : Tick X Y) (b : Within p X (packedView v)) :
    ∃ j, p = j+1 ∧ Within j Y (packedView v) := by
  obtain ⟨_,d,s⟩ := b
  cases s with
  | abs b =>
    obtain ⟨_,e,r⟩ := a.spend d
    exact ⟨_,e,_,r,.abs b⟩

theorem lower (d : Within p (slow ident ident) (layers n)) : 3*n ≤ p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,g,d⟩ := useTick firstTick d
    obtain ⟨_,f,d⟩ := useTick secondTick d
    obtain ⟨_,e,d⟩ := useTick thirdTick d
    have := ih (stripTime d)
    omega

def holder : Closed := lam (ren some slowHalf ·ₗ var none ·ₗ var none ·ₗ ren some slowHalf)

theorem held (x : Closed) : Par (holder ·ₗ x) (slow x x) := by
  have e : sub (plug x) (ren some slowHalf ·ₗ var none ·ₗ var none ·ₗ ren some slowHalf)
      = slow x x := by simp only [sub,plug,cancel]; rfl
  exact e ▸ Par.root (.refl _) (.refl _)

theorem many (a b : Closed) (n : Nat) : Within (3*n) (slow a b) (layers n) := by
  induction n with
  | zero => exact ⟨_,.done,.skip⟩
  | succ n ih =>
    rw [layers,Nat.mul_succ]
    exact prepend (packTime ih) (slowUnfold a b)

theorem delayed (d : Within p (slow a a) (layers n)) : 3*n ≤ p+1 := by
  have o := eventual (prepend (many Probes.loopZero Probes.loopZero n)
    (.more (held Probes.loopZero) .done))
  have z := Rigidity.equalTime (F := ident) (k := 0) (X := a) (H := holder) o
    (prepend d (.more (held a) .done)) ident
  exact lower (faster z (.step (held ident) .refl))


theorem boxed {x : Closed} (d : Red x (pack x)) : Fixed Slots.L x := by
  apply Beta.trans Beta.root
  rw [wrapSub]
  exact d.sound.symm

theorem fastFixed (a : Closed) : Fixed Slots.L (fast a) :=
  boxed (erase (fastUnfold a))

theorem slowFixed (a b : Closed) : Fixed Slots.L (slow a b) :=
  boxed (erase (slowUnfold a b))

theorem transport (d : Compare i X Y) (u : Within p Y v) : Within (p+i) X v := by
  obtain ⟨_,l,r⟩ := d
  exact prepend (faster u r) l

theorem gap (x : Beta (H ·ₗ X) (fast a)) (y : Beta (H ·ₗ Y) (slow b b)) :
    Main.Gap X Y := by
  obtain ⟨i,c⟩ := compareIff.mp x
  obtain ⟨j,e⟩ := compareIff.mp y.symm
  refine ⟨3,fun r => ?_⟩
  let n := 4*i+r+3*j+4
  refine ⟨H,layers n,_,transport c (quick a n),?_⟩
  intro q u
  have z := delayed (transport e u)
  unfold n at *
  omega

theorem distinct (a b : Closed) : ¬ Beta (fast a) (slow b b) :=
  Main.different (gap (identFixed (fast a)) (identFixed (slow b b)))

/-- Neither the observer nor either output need be invertible. -/
theorem detects (u : Injective.Periodic F X) (w : Injective.Periodic F Y)
    (x : Beta (H ·ₗ X) (fast a)) (y : Beta (H ·ₗ Y) (slow b b)) : Infinite F :=
  Main.separation u w (gap x y)

theorem excludes (u : Fixed F (fast a)) (w : Fixed F (slow b b)) : Infinite F :=
  Main.fixedSeparation u w (gap (identFixed _) (identFixed _))

end FrontierResearch.VisibleRecursion.Layers
