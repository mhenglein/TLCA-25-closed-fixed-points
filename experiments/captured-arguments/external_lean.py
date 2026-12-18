"""Check universal erasure, opposite expansions and exact retention on Lean stdin."""
print(r"""import FrontierResearch.FiniteSections.Live
import FrontierResearch.Order
import FrontierResearch.OpenLabels.Fill
import FrontierResearch.JoinCost.Expose
open FrontierResearch FrontierResearch.T FrontierResearch.BohmView
open FrontierResearch.Recurrence FrontierResearch.Bohm FrontierResearch.Factor
set_option autoImplicit false
namespace External
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {x : A} {v w m : T A}

-- One undifferentiated eraser works at every actual arity.
def D : T A := lam (lam (var (some none) ·ₗ var (some none)))
def forever : T A := D ·ₗ D

theorem eat (t : T A) : Beta (forever ·ₗ t) forever := by
  apply Beta.trans (.app Beta.root .refl)
  apply Beta.trans Beta.root
  exact .refl

theorem spine {s : A → T C} (e : s x = forever) (h : Head x m) :
    Beta (sub s m) forever := by
  induction h with
  | var => rw [sub,e]; exact .refl
  | app _ ih => exact (Beta.app ih .refl).trans (eat _)

theorem insensitive {f : B → A} {s t : A → T C} (z : T B)
    (a : Mask x m (ren f z)) (g : s x = forever) (h : t x = forever)
    (p : ∀ j, s (f j) = t (f j)) : Beta (sub s m) (sub t m) := by
  induction m generalizing B C with
  | var i =>
    cases z with
    | var j =>
      rw [ren] at a
      cases a with
      | hide d => exact (spine g d).trans (spine h d).symm
      | var => rw [sub,sub,p]; exact .refl
    | app | lam =>
      rw [ren] at a
      cases a with | hide d => exact (spine g d).trans (spine h d).symm
  | lam _ ih =>
    obtain ⟨_,u⟩ := maskLam a
    apply Beta.lam
    refine ih _ u ?_ ?_ ?_
    · rw [up,g]; rfl
    · rw [up,h]; rfl
    · rintro (_|j)
      · rfl
      · simp only [Option.map_some,up,p]
  | app m1 m2 ih jh =>
    by_cases b : Head x (m1 ·ₗ m2)
    · exact (spine g b).trans (spine h b).symm
    obtain ⟨_,_,u,d⟩ := maskApp b a
    exact .app (ih _ u g h p) (jh _ d g h p)

theorem extreme {l k : T Bool} {X : Closed} {s t : Bool → T C}
    (mask : Mask false l k) (loss : Beta k (closedIn X))
    (g : s false = forever) (h : t false = forever) :
    Beta (sub s l) (sub t l) := by
  obtain ⟨_,r,U,a⟩ := pullClosed mask loss
  exact (Probes.subRed s r).sound.trans
    ((insensitive U a g h (fun i => nomatch i)).trans (Probes.subRed t r).sound.symm)

-- Lists may have coincident entries. The side steps are genuine open equations.
variable {L R P : Nat → T A}

def gap (L R : Nat → T A) (i : Nat) (v : T A) := R (i+1) ·ₗ (L (i+1) ·ₗ v)

def leftLaw (L R : Nat → T A) :=
  ∀ i (x : T A), Beta (L i ·ₗ x) (L i ·ₗ gap L R i x)
def rightLaw (L R P : Nat → T A) :=
  ∀ i (x : T A), Beta (R i ·ₗ x) (gap L R i (P i ·ₗ (R i ·ₗ x)))

theorem allLeft (h : leftLaw L R) (d i : Nat) (x : T A) :
    Beta (L i ·ₗ x) (L i ·ₗ gap L R (i+d) x) := by
  induction d generalizing i x with
  | zero => exact h i x
  | succ d ih =>
    rw [Nat.add_succ,← Nat.succ_add]
    exact (h i _).trans ((Beta.app .refl (.app .refl (ih (i+1) x))).trans (h i _).symm)

theorem allRight (h : rightLaw L R P) (d i : Nat) (x : T A) :
    Beta (R i ·ₗ x) (gap L R (i+d) (P (i+d) ·ₗ (R i ·ₗ x))) := by
  induction d generalizing i x with
  | zero => exact h i x
  | succ d ih =>
    rw [Nat.add_succ,← Nat.succ_add]
    exact (h i _).trans ((ih (i+1) _).trans
      (.app .refl (.app .refl (.app .refl (h i x).symm))))

theorem absorb (a : leftLaw L R) (b : rightLaw L R P) (i : Nat) (x : T A) :
    Beta (L 0 ·ₗ (P i ·ₗ (R 0 ·ₗ x))) (L 0 ·ₗ (R 0 ·ₗ x)) := by
  have u := allLeft a i 0 (P i ·ₗ (R 0 ·ₗ x))
  have v := allRight b i 0 x
  rw [Nat.zero_add] at u v
  exact u.trans (.app .refl v.symm)

open Relevant Directed.Budget FastestPoint.Development FrontierResearch.BohmSeed
def live (v : T Unit) := ∀ X : Closed, ¬Beta v (closedIn X)
def inert (v : T Unit) := ∀ b, ¬Red v (lam b)

theorem absent (u : T A) (r : A → B) (y : B) (e : ∀ x, y ≠ r x) :
    ¬Uses y (ren r u) := by
  induction u generalizing B with
  | var x => exact e x
  | app _ _ l k => exact fun d => Or.elim d (l r y e) (k r y e)
  | lam _ ih =>
    apply ih (Option.map r) (some y)
    rintro (_|x)
    · simp
    · exact fun h => e x (Option.some.inj h)

theorem hasName (h : ∀ W : Closed, ¬Beta m (closedIn W)) : ∃ x, Uses x m := by
  apply Classical.byContradiction
  intro d
  apply h (sub (fun _ => I) m)
  rw [closedIn,renSub]
  have e := Order.subAgree (s:=var) (t:=fun _ => ren Empty.elim (I : Closed))
    (m:=m) (fun x w => False.elim (d ⟨x,w⟩))
  rw [subId] at e
  exact e ▸ Beta.refl

theorem reductions (x : T A) {f g : A → T B} (p : ∀ i, Red (f i) (g i)) :
    Red (sub f x) (sub g x) := by
  induction x generalizing B with
  | var => exact p _
  | app _ _ a b => exact .app (a p) (b p)
  | lam _ ih =>
    apply Red.lam
    apply ih
    rintro (_|i)
    · exact .refl
    · exact Red.map (f:=ren some) (fun h => h.rename _) (p i)

variable {u t : T Unit}

theorem strictCost (a : live u) (b : live t) (z : inert t) (i : Nat) (X : Closed) :
    ¬Rounds i (sub (fun _ => t) u) (closedIn X) := by
  intro r
  induction i generalizing X t u with
  | zero =>
    have e : sub (fun _ => t) u = closedIn X := by
      generalize h : sub (fun _ => t) u = m at r
      cases r
      rfl
    obtain ⟨j,v⟩ := hasName a
    obtain ⟨_,w⟩ := hasName b
    have q := v.subst (s:=fun _ => t) w
    rw [e] at q
    exact absent X Empty.elim _ (fun i => nomatch i) q
  | succ i ih =>
    cases r with
    | more c d =>
      obtain ⟨_,r,q⟩ := rectangle d (Red.step (finish c) .refl)
      obtain ⟨Y,_,rfl⟩ := unrename X q
      have k : ∀ _ : Unit, absHead t = false := by
        intro _
        cases t with
        | var | app => rfl
        | lam => exact (z _ .refl).elim
      rw [JoinCost.Expose.commute k] at r
      exact ih (fun _ e => a _ ((all _).sound.trans e))
        (fun _ e => b _ ((all _).sound.trans e)) (fun _ e => z _ (.step (all _) e)) Y r

theorem strict (p : Closed) (a : live (closedIn p ·ₗ var ())) (b : live t) (z : inert t) :
    live (closedIn p ·ₗ t) := by
  intro W e
  obtain ⟨_,r,q⟩ := churchRosser.mp e
  obtain ⟨Y,_,rfl⟩ := unrename W q
  obtain ⟨n,c⟩ := count r
  have w := strictCost a b z n Y
  rw [sub,closedSub,sub] at w
  exact w c

theorem safeBeta (e : Beta u t) (a : live t ∧ inert t) : live u ∧ inert u := by
  refine ⟨fun _ h => a.1 _ (e.symm.trans h), ?_⟩
  intro b r
  obtain ⟨_,l,k⟩ := churchRosser.mp (e.symm.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder k
  exact a.2 _ l

theorem base (z : inert u) (b : live t) : live (u ·ₗ t) ∧ inert (u ·ₗ t) := by
  have shape {m : T Unit} (r : Red (u ·ₗ t) m) :
      ∃ l y, m = l ·ₗ y ∧ Red t y := by
    generalize e : u ·ₗ t = v at r
    induction r generalizing u t with
    | refl => exact ⟨_,_,e.symm,.refl⟩
    | step a _ ih =>
      cases e
      cases a with
      | app c d =>
        obtain ⟨_,_,rfl,r⟩ := ih (fun _ h => z _ (.step c h))
          (fun _ h => b _ (d.sound.trans h)) rfl
        exact ⟨_,_,rfl,.step d r⟩
      | root => exact (z _ .refl).elim
  constructor
  · intro W e
    obtain ⟨_,r,q⟩ := churchRosser.mp e
    obtain ⟨Y,_,rfl⟩ := unrename W q
    obtain ⟨_,_,d,w⟩ := shape r
    cases Y with
    | var i => cases i
    | lam => cases d
    | app a c =>
      change closedIn a ·ₗ closedIn c = _ at d
      cases d
      exact b c w.sound
  · intro d r
    obtain ⟨_,_,w,_⟩ := shape r
    cases w

-- A full development exposes a layer. The residual power test uses
-- fresh row variables and a separate protected state, even under binders.
abbrev Index := Option Bool
def env (f : Bool → T Unit) : Index → T Unit
  | none => var ()
  | some b => f b

def run (f : Bool → T Unit) (m : T Index) := sub (env f) m
def round (q : Bool → T Index) : Index → T Index
  | none => var none
  | some b => q b

def approx (q : Bool → T Index) (z : Bool → Closed) : Nat → Bool → T Unit
  | 0, b => closedIn (z b)
  | n+1, b => run (approx q z n) (q b)

def needed (q : Bool → T Index) (z : Bool → Closed) (m : T Index) :=
  ∀ n, live (run (approx q z n) m)

variable {q : Bool → T Index} {z : Bool → Closed} {f : Bool → T Unit} {c : T Index}

theorem zeroRound (g : needed q z c) (W : Closed) (e : run f c = closedIn W) : False := by
  have x : ¬Uses none c := by
    intro h
    have a := h.subst (s:=env f) (y:=()) rfl
    rw [← show run f c = sub (env f) c from rfl,e] at a
    exact absent W Empty.elim _ (fun j => nomatch j) a
  let k : Index → Closed := fun i => z (i.getD false)
  apply g 0 (sub k c)
  rw [closedIn,renSub,run]
  have h := Order.subAgree (s:=env (approx q z 0))
    (t:=fun i => ren Empty.elim (k i)) (m:=c) (by
      rintro (_|b) u
      · exact (x u).elim
      · rfl)
  rw [h]
  exact .refl

theorem shiftLive (g : needed q z c) : needed q z (sub (round q) (dev c)) := by
  intro n W e
  have x : (fun i => run (approx q z n) (round q i)) = env (approx q z (n+1)) := by
    funext i; cases i <;> rfl
  rw [run,subSub] at e
  unfold run at x
  rw [x] at e
  exact g (n+1) W ((Probes.subRed _ (.step (all c) .refl)).sound.trans e)

def fires (q : Bool → T Index) (f : Bool → T Unit) :=
  (∀ b, absHead (f b) = false) ∧ ∀ b, Red (dev (f b)) (run f (q b))

theorem wave (h : fires q f) (c : T Index) :
    Red (dev (run f c)) (run f (sub (round q) (dev c))) := by
  have x : ∀ i, absHead (env f i) = false := by
    rintro (_|i)
    · rfl
    · exact h.1 i
  rw [run,JoinCost.Expose.commute x,run,subSub]
  apply reductions
  rintro (_|i)
  · exact .refl
  · exact h.2 i

theorem liftCost (h : fires q f) (g : needed q z c) (n : Nat) (W : Closed) :
    ¬Rounds n (run f c) (closedIn W) := by
  intro t
  induction n generalizing c W with
  | zero =>
    apply zeroRound g (f:=f) W
    generalize x : run f c = k at t
    cases t
    rfl
  | succ _ ih =>
    cases t with
    | more a b =>
      obtain ⟨_,u,v⟩ := rectangle b (.step (finish a) (wave h c))
      obtain ⟨X,_,rfl⟩ := unrename W v
      exact ih (shiftLive g) X u

theorem liftLive (h : fires q f) (g : needed q z c) : live (run f c) := by
  intro W e
  obtain ⟨_,r,s⟩ := churchRosser.mp e
  obtain ⟨Y,_,rfl⟩ := unrename W s
  obtain ⟨n,u⟩ := count r
  exact liftCost h g n Y u

-- The executable layers specialize on the given numerals. No assumption
-- that evaluating a printed program normalizes.
def row (a : Bool → T Unit) (n : Nat → Closed) (b : Bool) (i : Nat) :=
  a b ·ₗ closedIn (n i)

def keeps (a : Bool → T Unit) (n : Nat → Closed) :=
  ∀ b i t, live t → live (row a n b i ·ₗ t) ∧ inert (row a n b i ·ₗ t)

def acts (q : Bool → T Index) (n p : Nat → Closed) :=
  ∀ (a : Bool → T Unit) (i : Nat) (x : T Unit),
    let l := row a n false
    let r := row a n true
    let y := row (fun b => run a (q b)) n
    Beta (y false i ·ₗ x) (l i ·ₗ gap l r i x) ∧
    Beta (y true i ·ₗ x) (gap l r i (closedIn (p i) ·ₗ (r i ·ₗ x)))

variable {n p : Nat → Closed}

theorem everyLayer (d : acts q n p) (a : ∀ i, live (closedIn (p i) ·ₗ var ()))
    (b : ∀ k i, inert (row (approx q z 0) n k i))
    (j : Nat) : keeps (approx q z j) n := by
  induction j with
  | zero => exact fun k i _ l => base (b k i) l
  | succ j ih =>
    intro k i t l
    have r := d (approx q z j) i t
    cases k with
    | false =>
      exact safeBeta r.1 (ih false i _ (ih true (i+1) _ (ih false (i+1) _ l).1).1)
    | true =>
      have s := ih true i _ l
      have w := strict _ (a i) s.1 s.2
      exact safeBeta r.2 (ih true (i+1) _ (ih false (i+1) _ w).1)

def evalRow (n : Nat → Closed) (b : Bool) (i : Nat) : T Index :=
  var (some b) ·ₗ closedIn (n i) ·ₗ var none

theorem stateNeeded (h : fires q f) (d : acts q n p)
    (a : ∀ i, live (closedIn (p i) ·ₗ var ()))
    (b : ∀ k i, inert (row (approx q z 0) n k i))
    (k : Bool) (i : Nat) : live (row f n k i ·ₗ var ()) := by
  have e (u : Bool → T Unit) : run u (evalRow n k i) = row u n k i ·ₗ var () := by
    simp only [run,evalRow,sub,closedSub]; rfl
  rw [← e]
  apply liftLive h (z:=z)
  intro j
  rw [e]
  exact (everyLayer d a b j k i _ (fun _ g => Probes.closedNotVar _ _ g.symm)).1

theorem unfoldPair (h : fires q f) (d : acts q n p) :
    leftLaw (row f n false) (row f n true) ∧
    rightLaw (row f n false) (row f n true) (fun i => closedIn (p i)) := by
  have e (k : Bool) : Beta (f k) (run f (q k)) :=
    (all _).sound.trans (h.2 k).sound
  exact ⟨fun i x => (Beta.app (.app (e false) .refl) .refl).trans (d f i x).1,
         fun i x => (Beta.app (.app (e true) .refl) .refl).trans (d f i x).2⟩

def word (n : Nat → Closed) : List Bool → T Index
  | [] => var none
  | b::bs => var (some b) ·ₗ closedIn (n 0) ·ₗ word n bs

theorem everyWord (h : fires q f) (d : acts q n p)
    (a : ∀ i, live (closedIn (p i) ·ₗ var ()))
    (b : ∀ k i, inert (row (approx q z 0) n k i))
    (l : List Bool) : live (run f (word n l)) := by
  apply liftLive h (z:=z)
  intro j
  induction l with
  | nil => exact fun _ g => Probes.closedNotVar _ _ g.symm
  | cons k l ih =>
    simp only [run,word,sub,closedSub]
    exact (everyLayer d a b j k 0 _ ih).1

theorem allEqualAndNeeded (h : fires q f) (d : acts q n p)
    (a : ∀ i, live (closedIn (p i) ·ₗ var ()))
    (b : ∀ k i, inert (row (approx q z 0) n k i)) (i : Nat) :
    let l := row f n false 0
    let r := row f n true 0
    Beta (l ·ₗ (closedIn (p i) ·ₗ (r ·ₗ var ()))) (l ·ₗ (r ·ₗ var ())) ∧
    live (l ·ₗ (closedIn (p i) ·ₗ (r ·ₗ var ()))) := by
  have e := unfoldPair h d
  have k := absorb e.1 e.2 i (var ())
  have w := everyWord h d a b [false,true]
  simp only [run,word,sub,closedSub] at w
  exact ⟨k,fun U g => w U (k.symm.trans g)⟩


namespace Concrete
open Generator (fire)

def sel : Bool → T A
  | false => lam (lam (var (some none)))
  | true => lam (lam (var none))

def succ (t : T A) := lam (lam (var (some none) ·ₗ ren some (ren some t)))
def num : Nat → Closed
  | 0 => sel true
  | i+1 => succ (num i)
def value (Q : Closed) (i : Nat) := Q ·ₗ I ·ₗ num i

def body (b : Bool) (l r g t y : T A) :=
  let d := fun x => r ·ₗ succ t ·ₗ (l ·ₗ succ t ·ₗ x)
  match b with
  | false => l ·ₗ t ·ₗ d y
  | true => d (g ·ₗ I ·ₗ t ·ₗ (r ·ₗ t ·ₗ y))

def kernel (b : Bool) (l r g : T A) :=
  lam (lam (body b (ren some (ren some l)) (ren some (ren some r))
    (ren some (ren some g)) (var (some none)) (var none)))

def call (d : T A) (b : Bool) := d ·ₗ d ·ₗ sel b

def arm (b : Bool) (d : T A) :=
  lam (kernel b (call (ren some d) false) (call (ren some d) true) (var none))

def V (Q : Closed) : T A :=
  lam (lam (var none ·ₗ arm false (var (some none)) ·ₗ arm true (var (some none)) ·ₗ closedIn Q))

def Qrows (Q : Closed) (b : Bool) :=
  kernel b (var (some false)) (var (some true)) (closedIn Q)

def rows (Q : Closed) (b : Bool) := call (V Q : T Unit) b

theorem subSucc (t : T A) (s : A → T B) :
    sub s (succ t) = succ (sub s t) := by
  simp only [succ,sub,BohmSeed.shift]; rfl

theorem subBody (b : Bool) (l r g t y : T A) (s : A → T B) :
    sub s (body b l r g t y) =
      body b (sub s l) (sub s r) (sub s g) (sub s t) (sub s y) := by
  cases b <;> simp only [body,sub,subSucc] <;> rfl

theorem subKernel (b : Bool) (l r g : T A) (s : A → T B) :
    sub s (kernel b l r g) = kernel b (sub s l) (sub s r) (sub s g) := by
  simp only [kernel,sub,subBody,BohmSeed.shift]; rfl

theorem subArm (b : Bool) (d : T A) (s : A → T B) :
    sub s (arm b d) = arm b (sub s d) := by
  simp only [arm,sub,subKernel,call,BohmSeed.shift,sel]; rfl

theorem applyKernel (b : Bool) (l r g t y : T A) :
    Red (kernel b l r g ·ₗ t ·ₗ y) (body b l r g t y) := by
  apply Red.trans (Red.app fire .refl)
  rw [sub]
  apply Red.trans fire
  simp only [subBody,BohmSeed.shift,cancel,sub,up,plug]
  exact .refl

theorem applyArm (b : Bool) (d g : T A) :
    Red (arm b d ·ₗ g) (kernel b (call d false) (call d true) g) := by
  apply Red.trans fire
  simp only [subKernel,call,sel,sub,cancel]
  exact .refl

theorem chosen (b : Bool) (x y : T A) :
    Red (sel b ·ₗ x ·ₗ y) (if b then y else x) := by
  cases b <;> apply Red.trans (Red.app fire .refl) <;> rw [sub] <;>
    apply Red.trans fire
  · change Red (sub (plug y) (ren some x)) x
    rw [cancel]
    exact .refl
  · exact .refl

theorem normalV {Q : Closed} (h : normal Q = true) : normal (V Q : T A) = true := by
  simp only [V,normal,closedIn,normalRen,h]; rfl

theorem ready {Q : Closed} (h : normal Q = true) : fires (Qrows Q) (rows Q) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro b
  let d : T Unit := V Q
  have u : dev (V Q : T Unit) = V Q := normalRigid (normalV h) (all _)
  have k : dev (sel b : T Unit) = sel b := by cases b <;> rfl
  have t : dev (rows Q b) =
      sub (plug d) (lam (var none ·ₗ arm false (var (some none)) ·ₗ
        arm true (var (some none)) ·ₗ closedIn Q)) ·ₗ sel b := by
    have w := T.lam.inj (show lam _ = _ from u)
    change sub (plug (dev d)) (dev _) ·ₗ dev (sel b) = _
    rw [w,k]
    change sub (plug (dev (V Q))) _ ·ₗ _ = _
    rw [u]
  rw [t,sub]
  apply Red.trans fire
  simp only [sub,subArm,closedSub,up,plug,cancel]
  apply Red.trans (Red.app (chosen _ _ _) .refl)
  simp only [run,Qrows,subKernel,closedSub,sub]
  cases b <;> exact applyArm _ _ _

theorem inc (x : Closed) : (closedIn (succ x) : T A) = succ (closedIn x) := by
  simp only [succ,closedIn,ren,renRen]
  congr 4

theorem computes (Q : Closed) : acts (Qrows Q) num (value Q) := by
  intro a i x
  simp only [row,run,Qrows,subKernel,sub,closedSub,gap,num,inc]
  constructor
  · exact (applyKernel false (a false) (a true) (closedIn Q) (closedIn (num i)) x).sound
  · exact (applyKernel true (a false) (a true) (closedIn Q) (closedIn (num i)) x).sound

theorem terminal {Q : Closed} (k : Bool) (i : Nat) :
    inert (row (approx (Qrows Q) (fun _ => omegaTerm) 0) num k i) := by
  intro b r
  change Red (closedIn (omegaTerm ·ₗ num i)) (lam b) at r
  obtain ⟨_,s,w⟩ := unrename _ r
  have z : OpenLabels.Wait.Zero omegaTerm := by
    intro t d
    cases omegaControl.2.1 _ d
  obtain ⟨_,_,rfl,_,_⟩ := OpenLabels.Wait.finalArg z s
  cases w

theorem programmed {Q : Closed} (h : normal Q = true)
    (a : ∀ i, live (closedIn (value Q i) ·ₗ var ())) (i : Nat) :
    let l := row (rows Q) num false 0
    let r := row (rows Q) num true 0
    Beta (l ·ₗ (closedIn (value Q i) ·ₗ (r ·ₗ var ()))) (l ·ₗ (r ·ₗ var ())) ∧
    live (l ·ₗ (closedIn (value Q i) ·ₗ (r ·ₗ var ()))) :=
  allEqualAndNeeded (z:=fun _ => omegaTerm) (ready h) (computes Q) a (terminal (Q:=Q)) i

def fn (Q : Closed) (b : Bool) (i : Nat) : Closed := call (V Q) b ·ₗ num i

theorem fnEq (Q : Closed) (b : Bool) (i : Nat) :
    closedIn (fn Q b i) = row (rows Q) num b i := by
  have eq : ren (Empty.elim : Empty → Unit) (V Q) = V Q := by
    simp only [V,ren,OpenLabels.Fill.renClosed]
    rfl
  change ren Empty.elim (call (V Q) b ·ₗ num i) = _
  rw [call,ren,ren,ren,eq]
  cases b <;> rfl

theorem needIff {Q : Closed} (h : normal Q = true) :
    live (closedIn (fn Q true 0) ·ₗ var ()) ↔ ∀ i, live (closedIn (value Q i) ·ₗ var ()) := by
  constructor
  · intro g i M w
    have e := unfoldPair (ready h) (computes Q)
    have k := allRight e.2 i 0 (var ())
    rw [Nat.zero_add] at k
    have a := Slots.instantiate w (fun _ => row (rows Q) num true 0 ·ₗ var ())
    rw [sub,closedSub,closedSub,sub] at a
    apply g (fn Q true (i+1) ·ₗ (fn Q false (i+1) ·ₗ M))
    change Beta _ (closedIn (fn Q true (i+1)) ·ₗ (closedIn (fn Q false (i+1)) ·ₗ closedIn M))
    rw [fnEq,fnEq,fnEq]
    exact k.trans (.app .refl (.app .refl a))
  · intro g
    rw [fnEq]
    exact stateNeeded (z:=fun _ => omegaTerm) (ready h) (computes Q) g (terminal (Q:=Q)) _ _

end Concrete

end External
#print axioms External.eat
#print axioms External.spine
#print axioms External.insensitive
#print axioms External.extreme
#print axioms External.allLeft
#print axioms External.allRight
#print axioms External.absorb
#print axioms External.strictCost
#print axioms External.strict
#print axioms External.base
#print axioms External.zeroRound
#print axioms External.shiftLive
#print axioms External.wave
#print axioms External.liftCost
#print axioms External.liftLive
#print axioms External.everyLayer
#print axioms External.stateNeeded
#print axioms External.unfoldPair
#print axioms External.everyWord
#print axioms External.allEqualAndNeeded
#print axioms External.Concrete.normalV
#print axioms External.Concrete.ready
#print axioms External.Concrete.computes
#print axioms External.Concrete.terminal
#print axioms External.Concrete.programmed
#print axioms External.Concrete.fnEq
#print axioms External.Concrete.needIff
""")
