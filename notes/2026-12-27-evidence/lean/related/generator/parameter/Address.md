# Address.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/-! Private continuation after Cycles and Cuts. Test an observer fixing p.
    Can an occurrence of p swallow a whole positive-level child, an
    unfinished operator, or a stack with arbitrary non-normal operands?
    At an initial stage covering the whole body, what becomes of the
    argument carried by the marked copy? -/
namespace FrontierResearch.Address
open T Cuts Bohm WeakHead
open Stages (w)
open BohmView (Head)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {P I₀ : Closed}
variable {m n o v w₁ u i t X : T A} {c : Env A} {x y : A}

def Returns (P I₀ : Closed) : Prop :=
  ∀ {A : Type} (V : T A), ∃ (c : Env A) (X : T A),
    Beta (closedIn P ·ₗ V) (item c (closedIn I₀) X) ∧ c.a = V

theorem headRed (h : Head x n) (r : Red n m) : Head x m := by
  induction r with
  | refl => exact h
  | step a _ ih => exact ih (h.par a)

theorem HeadZero (h : Head x n) : Zero n := by
  rintro ⟨_,r⟩
  cases headRed h r

theorem oneEdge (r : Red (stage c i X t) n) :
    ∃ a b, n = a ·ₗ b ∧ Live a := by
  obtain ⟨_,u⟩ := Directed.Budget.count r
  obtain ⟨_,_,_,_,_,e,y,_⟩ := stageCases u
  exact ⟨_,_,e,viewLive y⟩

theorem againstHead (h : Head x n) (r : Beta (stage c i X t) n) : False := by
  obtain ⟨_,l,j⟩ := churchRosser.mp r
  obtain ⟨_,_,rfl,u⟩ := oneEdge l
  cases headRed h j with
  | app e => exact HeadZero e u

theorem Returns.off (s : Returns P I₀) (h : Head x n)
    (r : Beta (closedIn P ·ₗ v) n) : False := by
  obtain ⟨_,_,w,_⟩ := s v
  exact againstHead h (w.symm.trans r)

theorem Returns.bare (s : Returns P I₀) (h : Head x n)
    (r : Beta (closedIn P) n) : False :=
  s.off (.app h) (.app r (.refl (m := n)))

theorem Returns.zero (s : Returns P I₀) (V : T A) : Zero (closedIn P ·ₗ V) := by
  obtain ⟨_,_,w,_⟩ := s V
  exact zeroBeta (noStage _ _ _ _) w.symm

theorem Returns.live (s : Returns P I₀) : Live (closedIn P : T A) := by
  apply Classical.byContradiction
  intro e
  have h : Zero (closedIn P : T A) := e
  obtain ⟨_,_,w,_⟩ := s (Cycles.I : T A)
  obtain ⟨_,l,r⟩ := churchRosser.mp w
  obtain ⟨_,_,rfl,g,_⟩ := expose h l
  obtain ⟨_,_,f,y⟩ := oneEdge r
  cases f
  exact zeroBeta h g.sound y

theorem Returns.split (s : Returns P I₀) (h : Zero m)
    (r : Beta (closedIn P ·ₗ v) (m ·ₗ n)) : False := by
  obtain ⟨_,_,w,_⟩ := s v
  obtain ⟨_,l,k⟩ := churchRosser.mp (w.symm.trans r)
  obtain ⟨_,_,rfl,g,_⟩ := expose h k
  obtain ⟨_,_,e,y⟩ := oneEdge l
  cases e
  exact zeroBeta h g.sound y

theorem Returns.stage (s : Returns P I₀) (d : Ends c i none t)
    (r : Beta (closedIn P ·ₗ v) (stage c i X t)) :
    Beta i (closedIn I₀) ∧ Beta v c.a := by
  obtain ⟨_,_,w,k⟩ := s v
  obtain ⟨_,g,f⟩ := heads d (.start rfl) (r.symm.trans w)
  rw [← k]
  exact ⟨g,f.symm⟩

theorem Returns.op (s : Returns P I₀) (x : A) (r : Beta (closedIn P) (op c i X)) : False := by
  obtain ⟨_,_,w,_⟩ := s (var x)
  obtain ⟨e,_⟩ := heads (.name rfl) (.start rfl) ((Beta.app r.symm .refl).trans w)
  cases e

theorem splitG (c : Env A) (i : T A) :
    Beta (G c ·ₗ i) (item c (c.s ·ₗ i) (dnAt c i) ·ₗ (G c ·ₗ i)) :=
  ((Stages.left (pathG c) i).trans (.step (Stages.fire (backSupply c i)) .refl)).red.sound

theorem Returns.rear (s : Returns P I₀) (r : Beta (closedIn P) (G c)) : False :=
  s.split (noStage _ _ _ _) ((Beta.app r .refl).trans (splitG c c.a))

theorem Returns.terminal (s : Returns P I₀) (r : Beta (closedIn P ·ₗ v) (G c ·ₗ i)) :
    False := s.split (noStage _ _ _ _) (r.trans (splitG c i))


def liftSet (K : A → Prop) : Option A → Prop
  | none => False
  | some y => K y

variable {K : A → Prop} {L : B → Prop}

inductive Paint (P : Closed) : {A : Type} → (A → Prop) → T A → T A → Prop where
  | port {A : Type} {K : A → Prop} {x : A} {m : T A} :
      K x → Beta (closedIn P) m → Paint P K (var x) m
  | supply {A : Type} {K : A → Prop} {x : A} {a b v : T A} :
      K x → Paint P K a b → Beta (closedIn P ·ₗ b) v → Paint P K (var x ·ₗ a) v
  | name {A : Type} {K : A → Prop} {x : A} :
      ¬K x → Paint P K (var x) (var x)
  | app {A : Type} {K : A → Prop} {m n o v : T A} :
      Paint P K m n → Paint P K o v → Paint P K (m ·ₗ o) (n ·ₗ v)
  | lam {A : Type} {K : A → Prop} {m n : T (Option A)} :
      Paint P (liftSet K) m n → Paint P K (lam m) (lam n)

theorem cr (P : Closed) (f : A → B) : ren f (closedIn P) = closedIn P := by
  rw [BohmSeed.renAsSub,closedSub]

theorem br (h : Beta m n) (f : A → B) : Beta (ren f m) (ren f n) := by
  rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
  exact Cycles.subBeta _ h

theorem Paint.rename (h : Paint P K m n) (f : A → B) (k : ∀ x, K x ↔ L (f x)) :
    Paint P L (ren f m) (ren f n) := by
  induction h generalizing B with
  | port a b =>
    apply Paint.port ((k _).mp a)
    simpa only [cr] using br b f
  | supply a b c ih =>
    refine .supply ((k _).mp a) (ih f k) ?_
    simpa only [ren,cr] using br c f
  | name a => exact .name (fun p => a ((k _).mpr p))
  | app _ _ ih jh => exact .app (ih f k) (jh f k)
  | lam _ ih =>
    apply Paint.lam
    apply ih
    intro x; cases x with
    | none => exact Iff.rfl
    | some => exact k _

theorem Paint.substitute (h : Paint P K m n) {σ τ : A → T B}
    (l : ∀ x, K x → ∃ y, σ x = var y ∧ L y)
    (u : ∀ x, ¬K x → Paint P L (σ x) (τ x)) :
    Paint P L (sub σ m) (sub τ n) := by
  induction h generalizing B with
  | port a b =>
    obtain ⟨_,e,g⟩ := l _ a
    rw [sub,e]
    apply Paint.port g
    simpa only [closedSub] using Cycles.subBeta τ b
  | supply a b c ih =>
    obtain ⟨_,e,g⟩ := l _ a
    rw [sub,sub,e]
    refine .supply g (ih l u) ?_
    simpa only [sub,closedSub] using Cycles.subBeta τ c
  | name a => exact u _ a
  | app _ _ ih jh => exact .app (ih l u) (jh l u)
  | lam _ ih =>
    apply Paint.lam
    apply ih
    · intro x a
      cases x with
      | none => cases a
      | some x =>
        obtain ⟨y,e,g⟩ := l x a
        exact ⟨some y, congrArg (ren some) e, g⟩
    · intro x a
      cases x with
      | none => exact .name (fun e => e)
      | some x => exact (u x a).rename some (fun _ => Iff.rfl)

theorem Paint.subPlug {a b : T (Option A)} (h : Paint P (liftSet K) a b)
    (g : Paint P K m n) : Paint P K (sub (plug m) a) (sub (plug n) b) := by
  apply h.substitute
  · intro x t
    cases x with
    | none => cases t
    | some x => exact ⟨x,rfl,t⟩
  · intro x t
    cases x with
    | none => exact g
    | some => exact .name t

theorem Paint.pullStep (s : Returns P I₀) (h : Paint P K m n) (e : Par n v) :
    ∃ a, Par m a ∧ Paint P K a v := by
  induction e with
  | var =>
    exact ⟨_,.refl _,h⟩
  | lam g ih =>
    cases h with
    | port u v => exact ⟨_,.refl _,.port u (v.trans (Par.lam g).sound)⟩
    | supply u v w => exact (zeroBeta (s.zero _) w ⟨_,.refl⟩).elim
    | lam a =>
      obtain ⟨_,l,t⟩ := ih a
      exact ⟨_,.lam l,.lam t⟩
  | app u v ih jh =>
    cases h with
    | port d w => exact ⟨_,.refl _,.port d (w.trans (Par.app u v).sound)⟩
    | supply d y w => exact ⟨_,.refl _,.supply d y (w.trans (Par.app u v).sound)⟩
    | app a b =>
      obtain ⟨_,l,t⟩ := ih a
      obtain ⟨_,r,f⟩ := jh b
      exact ⟨_,.app l r,.app t f⟩
  | root u v ih jh =>
    cases h with
    | port d w => exact ⟨_,.refl _,.port d (w.trans (Par.root u v).sound)⟩
    | supply d y w => exact ⟨_,.refl _,.supply d y (w.trans (Par.root u v).sound)⟩
    | app a b =>
      cases a with
      | port d w =>
        exact ⟨_,.refl _,.supply d b ((Beta.app w .refl).trans (Par.root u v).sound)⟩
      | supply _ _ w => exact (zeroBeta (s.zero _) w ⟨_,.refl⟩).elim
      | lam a =>
        obtain ⟨_,l,t⟩ := ih a
        obtain ⟨_,r,f⟩ := jh b
        exact ⟨_,.root l r,t.subPlug f⟩

theorem Paint.pull (s : Returns P I₀) (h : Paint P K m n) (e : Red n v) :
    ∃ a, Red m a ∧ Paint P K a v := by
  induction e generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,j,k⟩ := h.pullStep s a
    obtain ⟨_,w,f⟩ := ih k
    exact ⟨_,.step j w,f⟩


open Cycles (Hnf feed)

theorem Paint.leftName (s : Returns P I₀) (h : Paint P K m (var y)) :
    m = var y ∧ ¬K y := by
  cases h with
  | port _ g => exact (s.bare .var g).elim
  | supply _ _ g => exact (s.off .var g).elim
  | name b => exact ⟨rfl,b⟩

theorem Paint.bare (s : Returns P I₀) (h : Paint P K m n) (r : Beta n (var y)) :
    Red m (var y) ∧ ¬K y := by
  obtain ⟨_,l,j⟩ := churchRosser.mp r
  have f : Rigid (var y) := by intro _ g; cases g; rfl
  rw [Rigid.eq f j] at l
  obtain ⟨_,d,t⟩ := h.pull s l
  obtain ⟨rfl,w⟩ := t.leftName s
  exact ⟨d,w⟩

theorem zeroLam (s : Returns P I₀) {b : T (Option A)} :
    ¬Beta (closedIn P ·ₗ v) (lam b) :=
  fun h => zeroBeta (s.zero _) h ⟨_,.refl⟩

theorem offHnf (s : Returns P I₀) (h : Hnf n) (r : Beta (closedIn P ·ₗ v) n) :
    False := by
  cases h with
  | head f => exact s.off f r
  | lam => exact zeroLam s r

theorem offBare (s : Returns P I₀) (h : Hnf n) (r : Beta (closedIn P) n) :
    False := by
  cases h with
  | head f => exact s.bare f r
  | @lam _ b f =>
    have e := br r some
    rw [cr,ren] at e
    have q : sub (plug (var none)) (ren (Option.map some) b) = b := by
      rw [subRen]
      have g : (fun i : Option A => plug (var none) (Option.map some i)) = T.var := by
        funext i; cases i <;> rfl
      rw [g,subId]
    exact offHnf s f ((Beta.app e (.refl (m := var none))).trans (Stages.fire q).par.sound)

theorem Paint.appHead (s : Returns P I₀) (h : Paint P K m (n ·ₗ o)) (g : Head x n) :
    ∃ a b, m = a ·ₗ b ∧ Paint P K a n ∧ Paint P K b o := by
  cases h with
  | port _ b => exact (s.bare (.app g) b).elim
  | supply _ _ b => exact (s.off (.app g) b).elim
  | app a b => exact ⟨_,_,rfl,a,b⟩

theorem Paint.bindHead (s : Returns P I₀) {b : T (Option A)}
    (h : Paint P K m (T.lam b)) (g : Hnf b) :
    ∃ a, m = T.lam a ∧ Paint P (liftSet K) a b := by
  cases h with
  | port _ b => exact (offBare s (.lam g) b).elim
  | supply _ _ b => exact (zeroLam s b).elim
  | lam a => exact ⟨_,rfl,a⟩

inductive Normal : {A : Type} → T A → Prop where
  | name {A : Type} {x : A} : Normal (var x)
  | bind {A : Type} {b : T (Option A)} : Normal b → Normal (lam b)
  | app {A : Type} {x : A} {m n : T A} :
      BohmView.Head x m → Normal m → Normal n → Normal (m ·ₗ n)

theorem Normal.hnf (h : Normal n) : Hnf n := by
  induction h with
  | name => exact .head .var
  | bind _ h => exact .lam h
  | app a => exact .head (.app a)

theorem Paint.normal (s : Returns P I₀) (h : Paint P K m n) (g : Normal n) : m = n := by
  induction g with
  | name => exact (h.leftName s).1
  | bind a ih =>
    obtain ⟨_,rfl,l⟩ := h.bindHead s a.hnf
    rw [ih l]
  | app a _ _ ih jh =>
    obtain ⟨_,_,rfl,l,j⟩ := h.appHead s a
    rw [ih l,jh j]


theorem leftLive (h : Live (m ·ₗ n)) : Live m := by
  apply Classical.byContradiction
  intro z
  obtain ⟨_,r⟩ := h
  obtain ⟨_,_,u,_⟩ := expose z r
  cases u

theorem Paint.opLive (s : Returns P I₀) (h : Paint P K m (n ·ₗ o))
    (y : Live (n ·ₗ o ·ₗ v)) :
    ∃ a b, m = a ·ₗ b ∧ Paint P K a n ∧ Paint P K b o := by
  cases h with
  | port _ b => exact (zeroBeta (s.zero _) (Beta.app b .refl) y).elim
  | supply _ _ b => exact (zeroBeta (s.zero _) b (leftLive y)).elim
  | app a b => exact ⟨_,_,rfl,a,b⟩

theorem Paint.spine (s : Returns P I₀) {ts : List (T A)} (h : Paint P K m (feed n ts))
    (g : Normal n) (u : ∀ a ∈ ts, Normal a)
    (l : Live (feed n ts ·ₗ v)) : m = feed n ts := by
  generalize eq : ts.reverse = ys
  have e : ts = ys.reverse := by rw [← eq, List.reverse_reverse]
  subst ts
  clear eq
  induction ys generalizing m v with
  | nil => exact h.normal s g
  | cons a ys ih =>
    rw [List.reverse_cons] at u
    rw [List.reverse_cons,Cycles.feedAppend,Cycles.feed,Cycles.feed] at h l ⊢
    obtain ⟨_,_,rfl,f,d⟩ := h.opLive s l
    rw [d.normal s (u a (by simp)),ih f (by intro b r; exact u b (by simp [r])) (leftLive l)]

structure Data (c : Env A) : Prop where
  speed : c.r = 0
  r : Normal (Cycles.R c.r : T A)
  q : Normal (Cycles.Q c.r : T A)
  e : Normal c.e
  s : Normal c.s
  d : Normal c.d
  a : Normal c.a

theorem Paint.front (s : Returns P I₀) (g : Data c) (u : Normal i)
    (h : Paint P K m (F c i)) : m = F c i := by
  have t : Live (F c i ·ₗ i) := ⟨_,(pathOp c i i).red⟩
  apply h.spine s _ _ t
  · have r := g.r
    rw [g.speed] at r ⊢
    exact r
  · intro a e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g.r
    · exact g.q
    · exact .bind .name
    · exact g.e
    · exact g.s
    · exact g.d
    · exact g.a
    · exact u

theorem Paint.back (s : Returns P I₀) (g : Data c) (h : Paint P K m (G c)) : m = G c := by
  change Paint P K m (prior c ·ₗ c.a) at h
  have l : Live (G c) := ⟨_,(pathG c).red⟩
  cases h with
  | port _ b => exact (s.rear b).elim
  | supply _ _ b => exact (zeroBeta (s.zero _) b l).elim
  | app a b =>
    change _ = _ ·ₗ c.a
    rw [b.normal s g.a,a.spine s g.q _ l]
    · rfl
    intro a e
    simp only [rearArgs,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g.r
    · exact g.q
    · exact .bind .name
    · exact g.e
    · exact g.s
    · exact g.d

theorem Paint.frontOp (s : Returns P I₀) (z : A) (g : Data c) (u : Normal i)
    (h : Paint P K m (op c i X)) :
    ∃ Y, m = op c i Y ∧ Paint P K Y X := by
  change Paint P K m (F c i ·ₗ X) at h
  cases h with
  | port _ b => exact (s.op z b).elim
  | supply _ _ b => exact (zeroBeta (s.zero _) b ⟨_,(pathOp c i X).red⟩).elim
  | app a b =>
    rw [a.front s g u]
    exact ⟨_,rfl,b⟩


def Closes (P : Closed) (K : A → Prop) (σ : A → T A) : Prop :=
  (∀ x, K x → σ x = closedIn P) ∧ (∀ x, ¬K x → σ x = var x)

theorem Closes.lift {σ : A → T A} (h : Closes P K σ) :
    Closes P (liftSet K) (up σ) := by
  constructor
  · intro x g
    cases x with
    | none => cases g
    | some x =>
      change ren some (σ x) = _
      rw [h.1 x g,cr]
  · intro x g
    cases x with
    | none => rfl
    | some x =>
      change ren some (σ x) = _
      rw [h.2 x g]
      rfl

theorem Paint.special {σ : A → T A} (g : Closes P K σ) (m : T A) :
    Paint P K m (sub σ m) := by
  induction m with
  | var x =>
    rw [sub]
    by_cases h : K x
    · rw [g.1 x h]; exact .port h .refl
    · rw [g.2 x h]; exact .name h
  | app _ _ ih jh => exact .app (ih g) (jh g)
  | lam _ ih => exact .lam (ih g.lift)

theorem Paint.read {σ : A → T A} (h : Paint P K m n) (g : Closes P K σ) :
    Beta (sub σ m) n := by
  induction h with
  | port h l =>
    rw [sub,g.1 _ h]; exact l
  | supply h _ u ih =>
    rw [sub,sub,g.1 _ h]; exact (Beta.app .refl (ih g)).trans u
  | name h => rw [sub,g.2 _ h]; exact .refl
  | app _ _ ih jh => exact .app (ih g) (jh g)
  | lam _ ih => exact .lam (ih g.lift)

def Good (P : Closed) (K : A → Prop) (m : T A) :=
  ∀ σ, Closes P K σ → Beta (sub σ m) (closedIn P)

variable {j : Nat} {b : Bool} {ι : Nat → T A} {H : T (Option A) → Prop}
def packet (U V : T (Option A)) := lam (var none ·ₗ U ·ₗ V)

inductive Forest (c : Env A) (ι : Nat → T A) (H : T (Option A) → Prop) :
    Bool → Nat → T A → Prop where
  | last {j : Nat} : Forest c ι H true j (G c ·ₗ ι j)
  | extra {j : Nat} {n t : T A} :
      Forest c ι H false (j+1) n → Forest c ι H true j t →
      Forest c ι H true j (n ·ₗ t)
  | entry {j : Nat} {U V : T (Option A)} {t : T A} :
      H U → H V → Forest c ι H true j t →
      Forest c ι H false j (stage c (ι j) (c.a ·ₗ packet U V) t)

theorem Forest.zero (h : Forest c ι H false j n) : Zero n := by
  cases h with
  | entry => exact noStage _ _ _ _

theorem Forest.ends (h : Forest c ι H true j n) : Ends c (ι j) none n := by
  generalize e : true = b at h
  induction h with
  | last => exact .start rfl
  | extra h _ _ ih => exact .step h.zero (ih rfl)
  | entry => cases e

theorem zeroApp (z : Zero m) : Zero (m ·ₗ n) := fun h => z (leftLive h)

theorem Paint.wrap (s : Returns P I₀) {U V : T (Option A)} {z : A}
    (h : Paint P K m (var z ·ₗ packet U V)) :
    ∃ B C, m = var z ·ₗ packet B C ∧ Paint P (liftSet K) B U ∧ Paint P (liftSet K) C V := by
  obtain ⟨_,_,rfl,u,g⟩ := h.appHead s .var
  obtain ⟨rfl,_⟩ := u.leftName s
  obtain ⟨_,rfl,l⟩ := g.bindHead s (.head (.app (.app .var)))
  obtain ⟨_,_,rfl,u,t⟩ := l.appHead s (.app .var)
  obtain ⟨_,_,rfl,d,k⟩ := u.appHead s .var
  obtain ⟨rfl,_⟩ := d.leftName s
  exact ⟨_,_,rfl,k,t⟩


def Ready (P : Closed) (n : T A) := Beta n (closedIn P)

structure Installed (I₀ : Closed) (c : Env A) (ι : Nat → T A) (z : A) : Prop where
  data : Data c
  all : ∀ j, Normal (ι j)
  start : ∀ j, Beta (ι j) (closedIn I₀) → j = 0
  a : c.a = var z

theorem Forest.read (s : Returns P I₀) {z : A} (g : Installed I₀ c ι z)
    (y : Forest c ι (Ready P) b j n) (h : Paint P K m n) :
    Forest c ι (Good P (liftSet K)) b j m ∨
    b = false ∧ j = 0 ∧ ∃ x, K x ∧ Red m (var x ·ₗ var z) := by
  induction y generalizing m with
  | @last j =>
    cases h with
    | port _ u =>
      exact (zeroBeta (zeroApp (noStage _ _ _ _)) (splitG c (ι j)).symm
        (liveBeta s.live u)).elim
    | supply _ _ u => exact (s.terminal u).elim
    | app a b =>
      rw [a.back s g.data,b.normal s (g.all _)]
      exact .inl .last
  | @extra j n t u _ ih jh =>
    cases h with
    | port _ p => exact (zeroApp u.zero (liveBeta s.live p)).elim
    | supply _ _ p => exact (s.split u.zero p).elim
    | app a b =>
      rcases ih a with v | ⟨_,e,_⟩
      · rcases jh b with w | ⟨e,_⟩
        · exact .inl (.extra v w)
        · cases e
      · cases e
  | @entry j U V t l r d ih =>
    change Paint P K m (op c (ι j) (c.a ·ₗ packet U V) ·ₗ t) at h
    cases h with
    | port _ p => exact (noStage c _ _ _ (liveBeta s.live p)).elim
    | supply k a p =>
      obtain ⟨u,v⟩ := s.stage d.ends p
      rw [g.a] at v
      exact .inr ⟨rfl,g.start j u,_,k,.app .refl (a.bare s v).1⟩
    | app a b =>
      obtain ⟨_,rfl,u⟩ := a.frontOp s z g.data (g.all j)
      rw [g.a] at u
      obtain ⟨B,C,rfl,p,q⟩ := u.wrap s
      rcases ih b with v | ⟨e,_⟩
      · rw [← g.a]
        exact .inl (.entry (fun _ f => (p.read f).trans l) (fun _ f => (q.read f).trans r) v)
      · cases e

def etaPort (x : A) := lam (var (some x) ·ₗ var none)

theorem readRoot (s : Returns P I₀) {c : Env (Option A)} {ι : Nat → T (Option A)}
    {t : T (Option A)} {σ : A → T A} (g : Installed I₀ c ι none)
    (y : Forest c ι (Ready P) false 0 t) (u : Closes P K σ)
    (r : Red (sub σ m) (lam t)) :
    (∃ x, K x ∧ (Red m (var x) ∨ Red m (etaPort x))) ∨
    ∃ a, Red m (lam a) ∧ Forest c ι (Good P (liftSet (liftSet K))) false 0 a := by
  obtain ⟨_,v,h⟩ := (Paint.special u m).pull s r
  cases h with
  | port k => exact .inl ⟨_,k,.inl v⟩
  | supply _ _ p => exact (zeroLam s p).elim
  | lam d =>
    rcases y.read s g d with f | ⟨_,_,x,k,t⟩
    · exact .inr ⟨_,v,f⟩
    cases x with
    | none => cases k
    | some x => exact .inl ⟨_,k,.inr (v.trans (.lam t))⟩

#print axioms Paint.pull
#print axioms Paint.read
#print axioms Forest.read
#print axioms readRoot
end FrontierResearch.Address


```
