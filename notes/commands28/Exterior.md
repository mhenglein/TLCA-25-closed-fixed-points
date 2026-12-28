# A direct proof of the exterior on the actual C021 terms · Lean input

28 December 2026 · [Reproduction](finite-replay.md)

Append to the [Positive input](Positive.md) as in the [runner](../../experiments/commands28/rankchecks.py). [Argument](front.md).

SHA-256 `214cf5fb75999dcf7fbcc162a8e245e705b0a97900d324f142e73715e1f3fd09`

```lean
namespace FrontierResearch.Depth28.Barrier.RawLoops
open T WeakHead Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def liftX {A : Type} (z : T (Option A)) :
    T (Option (Option (Option (Option A)))) :=
  ren (fun q => match q with
    | none => some (some none)
    | some a => some (some (some (some a)))) z

def body {A : Type} (i₁ p₀ i₂ t₀ : T (Option A)) :
    T (Option (Option (Option (Option A)))) :=
  let f := var (some (some (some none)))
  let u := var (some none)
  let v := var none
  f ·ₗ liftX i₁ ·ₗ liftX p₀ ·ₗ (f ·ₗ liftX i₂ ·ₗ u ·ₗ liftX t₀ ·ₗ v)

def K {A : Type} (i₁ p₀ i₂ t₀ : T (Option A)) : T A :=
  lam (lam (lam (lam (body i₁ p₀ i₂ t₀))))

def RawHead {A : Type} (h : T A) : Prop :=
  ∃ (i U : T A) (i₁ p₀ i₂ t₀ : T (Option A)),
    h = Stages.Y ·ₗ K i₁ p₀ i₂ t₀ ·ₗ i ·ₗ U

def postBody {A : Type} (f i u : T A)
    (i₁ p₀ i₂ t₀ : T (Option A)) : T (Option A) :=
  sub (up (plug u)) (sub (up (up (plug i))) (sub (up (up (up (plug f))))
    (body i₁ p₀ i₂ t₀)))

theorem kPath {A : Type} (f i u : T A)
    (i₁ p₀ i₂ t₀ : T (Option A)) :
    Path (K i₁ p₀ i₂ t₀ ·ₗ f ·ₗ i ·ₗ u)
      (lam (postBody f i u i₁ p₀ i₂ t₀)) := by
  unfold K
  apply Path.step (.left (.left .root))
  apply Path.step (.left .root)
  apply Path.step .root
  exact .refl

theorem postBody_apply {A : Type} (f i u r : T A)
    (i₁ p₀ i₂ t₀ : T (Option A)) :
    sub (plug r) (postBody f i u i₁ p₀ i₂ t₀) =
      f ·ₗ sub (plug i) i₁ ·ₗ sub (plug i) p₀ ·ₗ
        (f ·ₗ sub (plug i) i₂ ·ₗ u ·ₗ sub (plug i) t₀ ·ₗ r) := by
  have slice {z : T (Option A)} :
      sub (plug r) (sub (up (plug u)) (sub (up (up (plug i)))
        (sub (up (up (up (plug f)))) (liftX z)))) = sub (plug i) z := by
    unfold liftX
    simp only [subSub,subRen]
    congr 1
    funext y
    cases y with
    | none =>
      simp only [up,plug,sub,ren]
      rw [subRen,subRen]
      exact subId i
    | some => rfl
  simp only [postBody, body, sub, slice]
  have shift {B E : Type} (s : B → T E) (x : T B) :
      sub (up s) (ren some x) = ren some (sub s x) := by
    rw [subRen,renSub]
    rfl
  simp only [up,plug,sub,shift,cancel]

end FrontierResearch.Depth28.Barrier.RawLoops

namespace FrontierResearch.Depth28.Barrier.Raw
open T WeakHead Stages Factor Bohm
open Depth28.Call (Last Tight)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n x y z u v w k g : T A} {t : Closed}
    {i j : Nat} {b : Flag} {s : Word}

def fee : Flag → Nat
  | none => 0
  | some _ => 1

theorem fee_add (l : Flag) (s : Word) : (mark l s).length = fee l + s.length := by
  cases l <;> simp [fee,mark,Nat.add_comm]

theorem fee_split (a : false ∉ mark b s) : b ≠ some false ∧ false ∉ s := by
  cases b with
  | none => exact ⟨by decide,a⟩
  | some v => cases v <;> simp [mark] at a ⊢ <;> assumption

theorem fee_join (l : b ≠ some false) (q : false ∉ s) : false ∉ mark b s := by
  cases b with
  | none => exact q
  | some v => cases v <;> simp_all [mark]

variable [e : Trap28.Target]

omit e in theorem inertAdvance (h : Inert x) (q : Red x y) : Inert y :=
  fun p => h (q.trans p)

theorem stayApp (h : Inert x) (q : Pulse b (x ·ₗ y) z) :
    ∃ a c, z = a ·ₗ c ∧ Pulse b x a ∧ Pulse b y c := by
  cases q with
  | app l r => exact ⟨_,_,rfl,l,r⟩
  | root => exact (h .refl).elim

theorem takeApp (h : Pulse b (x ·ₗ y ·ₗ u) z) :
    ∃ a c, z = a ·ₗ c ∧ Pulse b (x ·ₗ y) a ∧ Pulse b u c := by
  cases h with | app l r => exact ⟨_,_,rfl,l,r⟩

theorem takeLam {d : T (Option A)} (h : Pulse b (lam d) z) :
    ∃ a, z = lam a ∧ Pulse b d a := by
  cases h with | lam u => exact ⟨_,rfl,u⟩

theorem takeVar {v : A} (h : Pulse b (var v ·ₗ x) z) :
    ∃ c, z = var v ·ₗ c ∧ Pulse b x c := by
  cases h with | app l r => cases l; exact ⟨_,rfl,r⟩

theorem unlift (f : A → B) (d : B → T A) (inv : ∀ a, d (f a) = var a)
    {z : T B} (h : Pulse b (ren f x) z) : ∃ t, z = ren f t ∧ Pulse b x t := by
  obtain ⟨t,_,rfl⟩ := Recurrence.unrenameStep _ h.forget
  have a := h.subst (fun x => Pulse.refl (b := b) (d x))
  have g : (fun x => d (f x)) = var := funext inv
  rw [subRen,subRen,g,subId,subId] at a
  exact ⟨t,rfl,a⟩

/-- Only the single positive flag can open this Y. After it we may finish the
    opening even if the actual parallel round left the two halves in place. -/
theorem yStep (a : b ≠ some false) (q : Pulse b (Stages.Y : T A) x) (v : T A) :
    (b = none ∧ x = Stages.Y) ∨ (b = some true ∧ Red (x ·ₗ v) (v ·ₗ (Stages.Y ·ₗ v))) := by
  have nd : normal (Stages.D : T A) = true := by
    simp [Stages.D, normal, absHead]
  cases q with
  | app l r =>
    cases normalRigid nd l.forget
    cases normalRigid nd r.forget
    cases b with
    | none => exact .inl ⟨rfl,rfl⟩
    | some c =>
      cases c
      · exact (a rfl).elim
      exact .inr ⟨rfl,(fixedUnroll _).red⟩
  | root g l r =>
    have nod : ¬ Safe (Stages.D : T A) := by
      intro h
      exact Delivery.neverD h (fun _ => Factor.I) .refl
    have d : b = some true := by
      rcases g with h|h|h
      · exact h
      · exact (a h.1).elim
      exact (nod h.2).elim
    have r' := normalRigid nd r.forget
    have l' := normalRigid nd (.lam l.forget)
    cases lam.inj l'
    cases r'
    exact .inr ⟨d,.step (.root (.refl _) (.refl _)) .refl⟩


def Small (i : Nat) (m : T A) : Prop :=
  ∀ {s z}, false ∉ s → Rounds s m z → ¬ Tall (i + s.length + 1) z

omit e in theorem down (h : Tall j x) (q : i ≤ j) : Tall i x := by
  induction i generalizing x j with
  | zero => trivial
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases x with
      | var | lam => cases h
      | app a b =>
        rw [Tall] at h
        exact ⟨h.1,ih h.2 (by omega)⟩

theorem Small.grow (h : Small i x) (d : i ≤ j) : Small j x := by
  intro s z c u t
  exact h c u (down t (by omega))

theorem Small.next (h : Small i x) (l : b ≠ some false) (q : Pulse b x y) :
    Small (i + fee b) y := by
  intro s z c u t
  apply h (fee_join l c) (.more q u)
  rw [fee_add,← Nat.add_assoc]
  exact t

theorem Small.cell (h : Inert x) (a : Small i y) : Small (i+1) (x ·ₗ y) := by
  intro s z c u t
  obtain ⟨_,_,rfl,_,v⟩ := inertApp u (fun d => h d)
  rw [show i+1+s.length+1 = i+s.length+1+1 by omega,Tall] at t
  exact a c v t.2

def inst (l : T (Option (Option A))) (f i : T A) :=
  sub (plug i) (sub (up (plug f)) l)

def stable (l : T (Option (Option A))) :=
  ∀ f i : T A, Inert (inst l f i)

def cap (l q : T (Option (Option A))) : T A :=
  lam (lam (l ·ₗ (var (some none) ·ₗ q)))

def Good (k : T A) :=
  ∃ l q, k = cap l q ∧ stable l

variable {l q : T (Option (Option A))}

omit e in theorem stable.no (d : stable l) :
    ∀ x, l = lam x → False := by
  rintro x rfl
  exact d Stages.D Stages.D .refl

theorem stable.advance (d : stable l) (h : Pulse b l q) : stable q := by
  intro f i
  apply inertAdvance (d f i)
  apply Red.step _ Red.refl
  exact ((h.forget.subst (fun a => Par.refl (up (plug f) a))).subst
    (fun a => Par.refl (plug i a)))

theorem Good.next (g : Good k) (p : Pulse b k z) : Good z := by
  obtain ⟨l,q,rfl,d⟩ := g
  obtain ⟨_,rfl,o⟩ := takeLam p
  obtain ⟨_,rfl,ot⟩ := takeLam o
  cases ot with
  | root => exact (d.no _ rfl).elim
  | app a r =>
    obtain ⟨_,rfl,_⟩ := takeVar r
    exact ⟨_,_,rfl,d.advance a⟩

omit e in theorem Good.first (g : Good k) : ¬ Inert (Stages.Y ·ₗ k) := by
  obtain ⟨l,q,rfl,d⟩ := g
  intro m
  exact m ((fixedUnroll _).red.trans (.step (.root (.refl _) (.refl _)) .refl))

omit e in theorem Good.fire (g : Good k) (a : T A) :
    ∃ r t, Inert r ∧ Red (k ·ₗ (Stages.Y ·ₗ k) ·ₗ a)
      (r ·ₗ (Stages.Y ·ₗ k ·ₗ t)) := by
  obtain ⟨l,q,rfl,d⟩ := g
  refine ⟨_,inst q (Stages.Y ·ₗ cap l q) a,d (Stages.Y ·ₗ cap l q) a,
    .step (.app (.root (.refl _) (.refl _)) (.refl _))
    (.step (.root (.refl _) (.refl _)) ?_)⟩
  simp only [inst,sub,up,plug,cancel]
  exact .refl

inductive Tape : Nat → T A → Prop where
  | base {k v : T A} : Good k → Tape 0 (Stages.Y ·ₗ k ·ₗ v)
  | cell {l r : T A} {n : Nat} : Inert l → Tape n r → Tape (n+1) (l ·ₗ r)

omit e in theorem Tape.short (u : Tape i m) : ¬ Tall (i+1) m := by
  induction u with
  | base a => intro h; rw [Tall] at h; exact a.first h.1
  | cell _ _ ih => intro h; rw [Tall] at h; exact ih h.2


theorem Tape.one (u : Tape i m) (l : b ≠ some false) (a : Pulse b m z) :
    ∃ y, Red z y ∧ Tape (i + fee b) y := by
  induction u generalizing z with
  | base g =>
    obtain ⟨_,c,rfl,d,_⟩ := takeApp a
    obtain ⟨_,k,rfl,h,hk⟩ := takeApp d
    have e' := g.next hk
    rcases yStep l h k with ⟨rfl,rfl⟩ | ⟨rfl,v⟩
    · exact ⟨_,.refl,.base e'⟩
    obtain ⟨_,_,s,h⟩ := e'.fire c
    exact ⟨_,(Red.app v .refl).trans h,.cell s (.base e')⟩
  | cell g _ ih =>
    obtain ⟨_,_,rfl,d,f⟩ := stayApp g a
    obtain ⟨_,h,t⟩ := ih f
    rw [Nat.add_right_comm]
    exact ⟨_,Red.app .refl h,.cell (inertAdvance g (.step d.forget .refl)) t⟩

theorem tapeBound (h : Rounds s x y) (a : false ∉ s) (d : Red x z) (u : Tape i z) :
    ∃ w, Red y w ∧ Tape (i + s.length) w := by
  induction h generalizing i z with
  | done => exact ⟨_,d,u⟩
  | @more b v x y p f _ ih =>
    obtain ⟨l,c⟩ := fee_split a
    obtain ⟨_,q,r⟩ := strip f d
    obtain ⟨_,h,g⟩ := u.one l q
    rw [fee_add,← Nat.add_assoc]
    exact ih c (r.trans h) g

theorem Good.small (u : Good k) : Small 0 (Stages.Y ·ₗ k ·ₗ v) := by
  intro s z c h t
  obtain ⟨_,r,g⟩ := tapeBound h c .refl (.base u)
  exact g.short (t.forward r)

open RawLoops (RawHead liftX K)

def Core (i : Nat) (k : T A) :=
  ∃ a c d r, k = K a c d r ∧ ∀ x : T A, Small i (sub (plug x) r)

theorem Core.raw (h : Core i k) (x u : T A) : RawHead (Stages.Y ·ₗ k ·ₗ x ·ₗ u) := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  exact ⟨_,_,_,_,_,_,rfl⟩

theorem Core.grow (h : Core i k) (d : i ≤ j) : Core j k := by
  obtain ⟨_,_,_,_,rfl,a⟩ := h
  exact ⟨_,_,_,_,rfl,fun x => Small.grow (a x) d⟩

theorem sliceK {v : T (Option A)} {n : T (Option (Option (Option (Option A))))}
    (h : Pulse b (liftX v) n) :
    ∃ z, n = liftX z ∧ Pulse b v z := by
  let d : Option (Option (Option (Option A))) → T (Option A) :=
    fun a => var (match a with
      | some (some (some (some x))) => some x
      | _ => none)
  apply unlift _ d _ h
  intro a
  cases a <;> rfl

theorem Core.step (h : Core i k) (a : b ≠ some false) (q : Pulse b k z) :
    Core (i + fee b) z := by
  obtain ⟨_,_,_,_,rfl,t⟩ := h
  obtain ⟨_,rfl,p1⟩ := takeLam q
  obtain ⟨_,rfl,p2⟩ := takeLam p1
  obtain ⟨_,rfl,p3⟩ := takeLam p2
  obtain ⟨_,rfl,p4⟩ := takeLam p3
  obtain ⟨_,_,rfl,l1,r1⟩ := takeApp p4
  obtain ⟨_,_,rfl,l2,x2⟩ := takeApp l1
  obtain ⟨_,rfl,x1⟩ := takeVar l2
  obtain ⟨_,_,rfl,r2,f⟩ := takeApp r1
  obtain ⟨_,_,rfl,r3,w⟩ := takeApp r2
  obtain ⟨_,_,rfl,r4,g⟩ := takeApp r3
  obtain ⟨_,rfl,x3⟩ := takeVar r4
  cases f
  cases g
  obtain ⟨_,rfl,_⟩ := sliceK x1
  obtain ⟨_,rfl,_⟩ := sliceK x2
  obtain ⟨_,rfl,_⟩ := sliceK x3
  obtain ⟨_,rfl,sw⟩ := sliceK w
  exact ⟨_,_,_,_,rfl,fun o => Small.next (t o) a (sw.subst (fun x => .refl (plug o x)))⟩

def start (k x u v : T A) := Stages.Y ·ₗ k ·ₗ x ·ₗ u ·ₗ v

/-- Only the equation for the chosen abstraction K, at arbitrary raw fields. -/
def Turn (A : Type) : Prop :=
  ∀ (a c d v : T (Option A)) (f x u r : T A),
    Red (K a c d v ·ₗ f ·ₗ x ·ₗ u ·ₗ r)
      (f ·ₗ sub (plug x) a ·ₗ sub (plug x) c ·ₗ
      (f ·ₗ sub (plug x) d ·ₗ u ·ₗ sub (plug x) v ·ₗ r))

theorem frontStep (step : Turn A) (h : Core i k) (p : b ≠ some false)
    (a : Pulse b (start k x u v) z) :
    ∃ k' u' v', Core (i + fee b) k' ∧ Pulse b u u' ∧ Pulse b v v' ∧
    ((b = none ∧ ∃ x', z = start k' x' u' v') ∨
     (b = some true ∧ ∃ x' y' d' t', Small (i + fee b) t' ∧
       Red z (start k' x' y' (start k' d' u' t' ·ₗ v')))) := by
  obtain ⟨_,v',rfl,h1,hv⟩ := takeApp a
  obtain ⟨_,u',rfl,h2,hu⟩ := takeApp h1
  obtain ⟨_,x',rfl,h3,_⟩ := takeApp h2
  obtain ⟨_,k',rfl,hy,hk⟩ := takeApp h3
  have g := h.step p hk
  refine ⟨_,_,_,g,hu,hv,?_⟩
  rcases yStep p hy k' with ⟨rfl,rfl⟩|⟨rfl,t⟩
  · exact .inl ⟨rfl,_,rfl⟩
  obtain ⟨d,f,j,o,rfl,g⟩ := g
  exact .inr ⟨rfl,_,_,_,_,g x',
    (((t.app .refl).app .refl).app .refl).trans (step d f j o _ _ _ _)⟩

def Finish (A : Type) := Turn A ∧ Loops (RawHead (A := A))

def Face (i j : Nat) (m : T A) :=
  ∃ k x u v, m = start k x u v ∧ Core i k ∧ Small j v

theorem Face.more {p r : Nat} (h : Face i j m) (b : i ≤ p) (a : j ≤ r) :
    Face p r m := by
  obtain ⟨k,x,u,v,rfl,h,t⟩ := h
  exact ⟨_,_,_,_,rfl,h.grow b,Small.grow t a⟩

theorem Face.step (op : Finish A) (h : Face i j m)
    (p : b ≠ some false) (q : Pulse b m z) :
    ∃ y, Red z y ∧ Face (i + fee b) (j + 2 * fee b) y := by
  obtain ⟨k,x,u,v,rfl,h,t⟩ := h
  obtain ⟨k',u',v',a,_,hv,d⟩ := frontStep op.1 h p q
  have r : Small (j + fee b) v' := Small.next t p hv
  rcases d with ⟨rfl,_,rfl⟩|⟨rfl,x',y',d',t',_,l⟩
  · exact ⟨_,.refl,_,_,_,_,rfl,a,r⟩
  exact ⟨_,l,_,_,_,_,rfl,a,Small.cell (op.2.inert (a.raw d' u') t') r⟩

theorem Face.chain (op : Finish A) (q : Rounds s x y)
    (p : false ∉ s) (g : Red x z) (h : Face i j z) :
    ∃ u, Red y u ∧ Face (i + s.length) (j + 2*s.length) u := by
  induction q generalizing i j z with
  | done => exact ⟨_,g,h⟩
  | more a _ ih =>
    obtain ⟨l,c⟩ := fee_split p
    obtain ⟨_,q,r⟩ := strip a g
    obtain ⟨_,t,d⟩ := h.step op l q
    rw [fee_add,Nat.mul_add,← Nat.add_assoc,← Nat.add_assoc]
    exact ih c (r.trans t) d

theorem Face.short (u : Face i j x) : ¬ Long (j+1) x := by
  obtain ⟨_,_,_,_,rfl,_,h⟩ := u
  rintro ⟨_,_,a,v⟩
  cases a
  exact h (s := []) (by simp) .done v

theorem paidPath (p : Directed.Budget.Rounds i m n) :
    Rounds (List.replicate i true) m n := by
  induction p with
  | done => exact .done
  | more a _ ih =>
    rw [List.replicate_succ]
    exact .more (paid a) ih

/-- Bool true follows a stage. False follows cells in the tail down to a stage.
    i is the bound for unmarked subterms. j counts edges plus one. -/
inductive Follow (L : T A → Prop) (i : Nat) : Bool → Nat → T A → Prop where
  | here {j : Nat} {k x u v : T A} :
      Core i k → L u → Small i v → Follow L i true (j+1) (start k x u v)
  | deep {j : Nat} {k x u v : T A} :
      Core i k → Follow L i false j v → Follow L i true (j+1) (start k x u v)
  | left {j : Nat} {x y : T A} :
      Inert x → Follow L i true j x → Small i y → Follow L i false (j+1) (x ·ₗ y)
  | right {j : Nat} {x y : T A} :
      Inert x → Follow L i false j y → Follow L i false (j+1) (x ·ₗ y)

variable {L Q : T A → Prop} {d : Bool} {h p : Nat}

theorem Follow.width (a : Follow L i d j m) :
    if d then Face i (i+j) m else Small (i+j) m := by
  induction a with
  | here k _ u => exact ⟨_,_,_,_,rfl,k,Small.grow u (by omega)⟩
  | deep k _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte] at ih
    exact ⟨_,_,_,_,rfl,k,Small.grow ih (by omega)⟩
  | left z _ u _ => exact Small.grow (Small.cell z u) (by omega)
  | right z _ ih =>
    simp only [Bool.false_eq_true,↓reduceIte] at ih
    exact Small.grow (Small.cell z ih) (by omega)

theorem Follow.up (a : Follow L i d j m) (g : i ≤ h) (r : j ≤ p) (eL : ∀ x, L x → Q x) :
    Follow Q h d p m := by
  induction a generalizing p with
  | here k l u =>
    cases p with
    | zero => omega
    | succ p => exact .here (k.grow g) (eL _ l) (Small.grow u g)
  | deep k _ ih =>
    cases p with
    | zero => omega
    | succ p => exact .deep (k.grow g) (ih (by omega))
  | left z _ u ih =>
    cases p with
    | zero => omega
    | succ p => exact .left z (ih (by omega)) (Small.grow u g)
  | right z _ ih =>
    cases p with
    | zero => omega
    | succ p => exact .right z (ih (by omega))

theorem Follow.longer (a : Follow L i d j m) (r : j ≤ p) :
    Follow L i d p m := a.up (Nat.le_refl _) r (fun _ q => q)

def hop (b : Flag) (j : Nat) : Nat := j + (j+1)*fee b

omit e in theorem hopLe (b : Flag) (j : Nat) : hop b j + 1 ≤ hop b (j+1) := by
  cases b <;> simp only [hop,fee,Nat.mul_zero,Nat.mul_one] <;> omega

theorem Follow.step (op : Finish A) (f : Follow L i d j m)
    (l : b ≠ some false) (q : Pulse b m z)
    (keep : ∀ x y, L x → Pulse b x y → Q y) :
    ∃ r, Red z r ∧ Follow Q (i + fee b) d (hop b j) r := by
  induction f generalizing z with
  | here k g v =>
    obtain ⟨k',u',v',a,hu,hv,cs⟩ := frontStep op.1 k l q
    have r : Small (i + fee b) v' := Small.next v l hv
    have c := keep _ _ g hu
    rcases cs with ⟨rfl,_,rfl⟩|⟨rfl,x',y',d',t',s,hz⟩
    · exact ⟨_,.refl,.here a c r⟩
    simp only [hop,fee,Nat.mul_one,Nat.succ_add]
    exact ⟨_,hz,.deep a (.left (op.2.inert (a.raw d' u') t') (.here a c s) r)⟩
  | deep k _ ih =>
    obtain ⟨k',u',v',a,_,hv,cs⟩ := frontStep op.1 k l q
    obtain ⟨_,rd,c⟩ := ih hv
    rcases cs with ⟨rfl,_,rfl⟩|⟨rfl,x',y',d',t',_,hz⟩
    · exact ⟨_,Red.app .refl rd,.deep a c⟩
    simp only [hop,fee,Nat.mul_one,Nat.succ_add] at c ⊢
    exact ⟨_,hz.trans (Red.app .refl (Red.app .refl rd)),
      .deep a (.right (op.2.inert (a.raw d' u') t') c)⟩
  | left g _ v ih =>
    obtain ⟨_,_,rfl,a,r⟩ := stayApp g q
    obtain ⟨_,p,c⟩ := ih a
    exact ⟨_,p.app .refl,Follow.longer
      (.left (inertAdvance g (.step a.forget p)) c (Small.next v l r)) (hopLe _ _)⟩
  | right g _ ih =>
    obtain ⟨_,_,rfl,a,r⟩ := stayApp g q
    obtain ⟨_,p,c⟩ := ih r
    exact ⟨_,Red.app .refl p,Follow.longer
      (.right (inertAdvance g (.step a.forget .refl)) c) (hopLe _ _)⟩

omit e in theorem finish : Finish A := by
  constructor
  · intro a c d v f x u r
    have q := Stages.left (RawLoops.kPath f x u a c d v) r
    exact q.red.trans (.step (.root (.refl _) (.refl _))
      (RawLoops.postBody_apply f x u r a c d v ▸ .refl))
  · rintro _ ⟨x,u,a,c,d,v,rfl⟩
    let f := Stages.Y ·ₗ K a c d v
    have o := Stages.left (Stages.left (fixedUnroll (K a c d v)) x) u
    refine ⟨_,o.trans (RawLoops.kPath f x u a c d v),?_⟩
    intro r
    exact ⟨f ·ₗ sub (plug x) a ·ₗ sub (plug x) c,
      f ·ₗ sub (plug x) d ·ₗ u,sub (plug x) v,
      ⟨_,_,_,_,_,_,rfl⟩,⟨_,_,_,_,_,_,rfl⟩,
      RawLoops.postBody_apply f x u r a c d v⟩

/-- An upper bound, not an exact path length. Simultaneous openings can
    increase the depth at more than one front in the old path. -/
def bound : Nat → Nat → Nat
  | 0, j => j
  | n+1, j => bound n (hop (some true) j)

omit e in theorem bound.inc (i : Nat) (a : j ≤ h) : bound i j ≤ bound i h := by
  induction i generalizing j h with
  | zero => exact a
  | succ i ih =>
    rw [bound,bound]
    apply ih
    simp only [hop,fee,Nat.mul_one]
    omega

omit e in theorem bound.more (d : i ≤ j) (p : Nat) : bound i p ≤ bound j p := by
  induction d with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [bound]
    apply Nat.le_trans ih
    exact bound.inc _ (Nat.le_add_right _ _)

omit e in theorem bound.move (l : b ≠ some false) (j : Nat) (w : Word) :
    bound (mark b w).length j = bound w.length (hop b j) := by
  cases b with
  | none => rfl
  | some d => cases d; exact (l rfl).elim; rfl

variable {F : Closed}

/-- Each t has its own gate. The terminal of a path is a literal wrapper. -/
def Contain (F : Closed) (p : Nat) (d : Bool) (j : Nat) (t : Closed) (m : Body) :=
  @Follow _ (Trap28.Call.protect F t) (Label F p t) p d j m

omit e in theorem showFace {m : Body} (a : Contain F p true j t m) :
    @Face _ (Trap28.Call.protect F t) p (p+j) m := by
  letI := Trap28.Call.protect F t
  exact Follow.width a

omit e in theorem frontGrowth :
    Growth (Contain F p true j) := by
  apply finish.2.growth
  intro t m a
  letI := Trap28.Call.protect F t
  obtain ⟨_,_,_,_,rfl,h,_⟩ := showFace a
  exact ⟨_,_,rfl,h.raw _ _⟩

omit e in theorem frontCeiling :
    Ceiling (Contain F p true j) := by
  intro r
  refine ⟨p+j+2*r+1,?_⟩
  intro t m a z d
  letI := Trap28.Call.protect F t
  obtain ⟨w,h,f⟩ := Face.chain finish (paidPath d) (by simp) .refl (showFace a)
  refine ⟨w,h,?_⟩
  rw [List.length_replicate] at f
  exact f.short

omit e in theorem pathPattern (F : Closed) (p j : Nat) (d : Bool) :
    Pattern (Label F p) (Contain F p d j) := by
  induction j generalizing d with
  | zero =>
    have h : Contain F p d 0 = (fun _ _ => False) := by
      funext t m
      exact propext ⟨(fun a => by cases a),False.elim⟩
    rw [h]
    exact .empty
  | succ j ih =>
    cases d
    · apply Pattern.cell (ih true) (ih false)
      intro t m a
      cases a with
      | left b q _ => exact ⟨_,_,rfl,b,.inl q⟩
      | right b q => exact ⟨_,_,rfl,b,.inr q⟩
    · apply Pattern.front Pattern.payload (ih false) frontGrowth frontCeiling
      intro t m a
      cases a with
      | here _ q _ => exact ⟨_,_,_,rfl,.inl q⟩
      | deep _ q => exact ⟨_,_,_,rfl,.inr q⟩

def Track (F t : Closed) (s : Word) (m : Body) :=
  ∃ x u : Closed, m = Stages.a ·ₗ Stages.w x ∧ Beta u t ∧
    @Rounds Empty (Trap28.Call.protect F t) s (Trap28.Call.X F u) x

omit e in theorem Track.step {m n : Body} (v : Track F t s m)
    (q : @Pulse (Trap28.Call.protect F t) b _ m n) :
    Track F t (s ++ mark b []) n := by
  letI := Trap28.Call.protect F t
  obtain ⟨x,u,rfl,t,h⟩ := v
  obtain ⟨_,rfl,d⟩ := takeVar q
  obtain ⟨_,rfl,c⟩ := unlift some (plug Factor.I) (fun _ => rfl) d
  exact ⟨_,u,rfl,t,append h (.more c .done)⟩

omit e in theorem Track.label {m : Body} (a : Last p s) (h : Track F t s m) :
    Label F p t m := by
  obtain ⟨x,u,rfl,t,g⟩ := h
  exact ⟨x,rfl,u,u,s,t,t,a,x,g,.refl⟩

def Way (F t : Closed) (s : Word) (j : Nat) (m : Body) :=
  @Follow _ (Trap28.Call.protect F t) (Track F t s) s.length true j m

omit e in theorem nextWord (b : Flag) (s v : Word) :
    s ++ mark b v = (s ++ mark b []) ++ v := by
  cases b <;> simp [mark]

omit e in theorem followTrack {m n z : Body} {w : Word}
    (c : @Rounds _ (Trap28.Call.protect F t) s m n) (p : false ∉ s)
    (q : Red m z) (r : Way F t w j z) :
    ∃ a, Red n a ∧ Way F t (w ++ s) (bound s.length j) a := by
  letI := Trap28.Call.protect F t
  induction c generalizing j z w with
  | done =>
    rw [List.append_nil]
    exact ⟨_,q,r⟩
  | @more b s m x y a _ ih =>
    obtain ⟨l,d⟩ := fee_split p
    obtain ⟨_,b1,g⟩ := strip a q
    obtain ⟨v,h,f⟩ := Follow.step finish r l b1
      (Q := Track F t (w ++ mark b [])) (fun _ _ => Track.step)
    have r' : Way F t (w ++ mark b []) (hop b j) v := by
      unfold Way
      rw [List.length_append,fee_add]
      exact f
    rw [nextWord, bound.move l]
    exact ih d (g.trans h) r'

omit e in theorem gather {m n z : Body} (p' : Last p s)
    (c : @Rounds _ (Trap28.Call.protect F t) s m n)
    (q : Red m z) (r : Way F t [] 1 z) :
    ∃ a, Contain F p true (bound p 1) t a ∧ Red n a := by
  letI := Trap28.Call.protect F t
  obtain ⟨w,d,h⟩ := followTrack c p'.1 q r
  rw [List.nil_append] at h
  exact ⟨w,Follow.up h p'.2 (bound.more p'.2 1) (fun _ => Track.label p'),d⟩

def field (a e s g : T A) : T A :=
  K (var none)
    (Stages.w a ·ₗ (Stages.w e ·ₗ var none))
    (Stages.w s ·ₗ var none)
    (Stages.w g ·ₗ (Stages.w s ·ₗ var none))

omit e in theorem openA (a e s f g : T A) :
    Red (auxA a e s ·ₗ f ·ₗ g)
      (lam (a3 (Stages.w a) (Stages.w e) (Stages.w s)
        (Stages.w f) (Stages.w g) (var none))) := by
  unfold auxA
  apply Red.step (.app (.root (.refl _) (.refl _)) (.refl _))
  simp only [sub,a3Sub,Stages.w,BohmSeed.shift,up,plug,cancel]
  apply Red.step (.root (.refl _) (.refl _))
  simp only [sub,a3Sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

omit e in theorem shrinkA (a E s g : T A) :
    Red (fixF (auxA a E s) g) (Stages.Y ·ₗ field a E s g) := by
  apply Red.app .refl
  apply Red.lam
  have h := openA (Stages.w a) (Stages.w E) (Stages.w s) (var none) (Stages.w g)
  simp only [auxA,a3,Stages.w,RawLoops.body,liftX,ren,renRen] at h ⊢
  exact h

omit e in theorem rawInert (a E s g i x y : T A) :
    Inert (fixF (auxA a E s) g ·ₗ i ·ₗ x ·ₗ y) :=
  Inert.before (finish.2.inert ⟨_,_,_,_,_,_,rfl⟩ y)
    ((((shrinkA a E s g).app .refl).app .refl).app .refl)

omit e in theorem subFixF (r : A → T B) (a g : T A) :
    sub r (fixF a g) = fixF (sub r a) (sub r g) := by
  simp only [fixF,Stages.Y,Stages.D,Stages.w,sub,BohmSeed.shift,up,ren]

omit e in theorem formB (a E s d : T A) :
    ∃ k, Red (fixG (auxA a E s) (auxB a E s d)) (Stages.Y ·ₗ k) ∧ Good k := by
  let f := fixF (Stages.w (auxA a E s)) (var none)
  refine ⟨lam (b2 (Stages.w a) (Stages.w E) (Stages.w s) (Stages.w d)
    f (var none)),.app .refl (.lam ?_),?_⟩
  · have h := (pathB (Stages.w a) (Stages.w E) (Stages.w s) (Stages.w d)
      f (var none)).red
    simp only [auxB,b2,Stages.w,ren,renRen] at h ⊢
    exact h
  · refine ⟨_,_,rfl,?_⟩
    intro g i
    simp only [inst,Stages.w,sub,BohmSeed.shift,cancel,up,plug,subFixF,f]
    exact rawInert _ _ _ _ _ _ _

theorem goodField (a E s : T A) (h : Good k) :
    Core 0 (field a E s (Stages.Y ·ₗ k)) := by
  refine ⟨_,_,_,_,rfl,?_⟩
  intro x
  simp only [Stages.w,sub,cancel,plug]
  exact h.small

omit e in theorem rightField (x : T A) (r : Red m n) :
    Red (fixF x m) (fixF x n) := by
  exact Red.app .refl (.lam (.app .refl (r.map (fun d => d.rename some))))

omit e in theorem initial (c : Stages.Data) (F : Closed) {u t : Closed} (d : Beta u t) :
    ∃ z, Red (item c 0 (Trap28.Call.X F u)) z ∧ Way F t [] 1 z := by
  letI := Trap28.Call.protect F t
  obtain ⟨k,g,a⟩ := formB Stages.a (Stages.w c.e) (Stages.w c.s) (Stages.w c.d)
  have f := (rightField (fstAux c) g).trans
    (shrinkA Stages.a (Stages.w c.e) (Stages.w c.s) (Stages.Y ·ₗ k))
  exact ⟨_,(((f.app .refl).app .refl).app (g.app .refl)),
    .here (goodField _ _ _ a) ⟨_,_,rfl,d,.done⟩ a.small⟩

omit e in theorem exteriorAll (c : Stages.Data) (F : Closed) :
    Exterior c F := by
  intro p
  refine ⟨_,pathPattern F p (bound p 1) true,?_⟩
  intro t u d s l z b
  obtain ⟨_,q,h⟩ := initial c F d
  exact gather l b q h

open Depth28.Call (Listable Program Spectrum)
open Trap28.Call.Mark (operator)
open Meter28.Deliver (installAt)

omit e in theorem unboundedRaw {L : Nat → Closed × FrontierResearch.Data.D} {code : Closed → Nat}
    {b : Bool} {K : Closed} (d : Listable L) (r : Program code b K L) :
    Spectrum (installAt code K) (operator b (installAt code K)) :=
  Depth28.Call.unbounded d r (exteriorAll _ _)

#print axioms finish
#print axioms exteriorAll
#print axioms unboundedRaw

open Depth28.Call (Below Bill Major Few Bottom)
open Trap28.Call.Mark (menu)

omit e in theorem tightAny (b : Bool) (c : Stages.Data) :
    Bottom (operator b c) :=
  bottom (menu b c).1 (exteriorAll c _)

omit e in theorem estimate {L : Nat → Closed × FrontierResearch.Data.D} {code : Closed → Nat}
    {b : Bool} {K : Closed} (d : Listable L) (r : Program code b K L) :
    let c := installAt code K
    let F := operator b c
    ∀ P, Bill F P → ∀ i, Few (Major c F P i) ∧ (∀ t, Below F c i t → Major c F P i t) := by
  intro c F P w i
  have g := (menu b c).1
  exact Depth28.Call.majorant (Depth28.Call.frame g) (Depth28.Call.install d r).ramp w (tightAny b c) i

#print axioms tightAny
#print axioms estimate

end FrontierResearch.Depth28.Barrier.Raw
```
