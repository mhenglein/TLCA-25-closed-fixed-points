"""Emit the separation and single-cut tests for Lean stdin. No library changes."""

print(r"""import FrontierResearch.Stages
import FrontierResearch.FastestPoint.Development

/- Can a conversion between two of the actual closed calls hide both
   different continuation lengths under the root loop? -/
namespace FrontierResearch.Isolated
open T Factor Recurrence WeakHead FastestPoint.Development
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}
def w (t : T A) := ren some t
def z : T (Option A) := var none
def p (t : T A) := lam (z ·ₗ w t)
def box (a s b g : T A) :=
  lam (w g ·ₗ w g ·ₗ p (z ·ₗ w a ·ₗ w s ·ₗ w b))
def put (a s b : T A) := lam (box (w a) (w s) (w b) z)
def give (s b : T A) := lam (z ·ₗ put z (w s) (w b))
def enterB (r s : T A) := lam (w s ·ₗ (z ·ₗ give (w s) z) ·ₗ w r)
def enterW (r : T A) := lam (enterB (w r) z)
def D : Closed := lam (enterW z)
def G : Closed := lam (lam (w z ·ₗ w z ·ₗ z))
def R : Closed := lam (z ·ₗ w G ·ₗ w D)

def arg (n : Nat) (r : T A) : T A :=
  match n with
  | 0 => r
  | n+1 => p (arg n r)
def send : {A : Type} → Nat → T A → T A
  | _, 0, f => lam (w f ·ₗ z)
  | _, n+1, f => lam (z ·ₗ send n (w f))
def W (n : Nat) : Closed := lam (lam (w z ·ₗ arg n z))
def Bn (n : Nat) : Closed := lam (send n z)
def X (n : Nat) := D ·ₗ R ·ₗ W n ·ₗ Bn n
def H (t : Closed) := G ·ₗ G ·ₗ p t
def F : Closed := lam (w G ·ₗ w G ·ₗ p z)
def target (n : Nat) : Nat → Closed
  | 0 => X n
  | j+1 => H (target n j)

theorem subP (ρ : A → T B) (x : T A) :
    sub ρ (p x) = p (sub ρ x) := by
  simp only [p,z,w,sub,up,BohmSeed.shift]

theorem subBox (ρ : A → T B) (a s b g : T A) :
    sub ρ (box a s b g) = box (sub ρ a) (sub ρ s) (sub ρ b) (sub ρ g) := by
  simp only [box,subP,z,w,sub,up,BohmSeed.shift]

theorem subPut (ρ : A → T B) (a s b : T A) :
    sub ρ (put a s b) = put (sub ρ a) (sub ρ s) (sub ρ b) := by
  simp only [put,subBox,z,w,sub,up,BohmSeed.shift]

theorem subGive (ρ : A → T B) (s b : T A) :
    sub ρ (give s b) = give (sub ρ s) (sub ρ b) := by
  simp only [give,subPut,z,w,sub,up,BohmSeed.shift]

theorem subB (ρ : A → T B) (r s : T A) :
    sub ρ (enterB r s) = enterB (sub ρ r) (sub ρ s) := by
  simp only [enterB,subGive,z,w,sub,up,BohmSeed.shift]

theorem subW (ρ : A → T B) (r : T A) :
    sub ρ (enterW r) = enterW (sub ρ r) := by
  simp only [enterW,subB,z,w,sub,up,BohmSeed.shift]

theorem subArg (ρ : A → T B) (n : Nat) (r : T A) :
    sub ρ (arg n r) = arg n (sub ρ r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [arg,subP,ih,arg]

theorem subSend (ρ : A → T B) (n : Nat) (f : T A) :
    sub ρ (send n f) = send n (sub ρ f) := by
  induction n generalizing A B with
  | zero => simp only [send,z,w,sub,up,BohmSeed.shift]
  | succ n ih => simp only [send,z,w,sub,up,BohmSeed.shift,ih]

theorem rigidVar (a : A) : Rigid (var a) := by
  intro t h; cases h; rfl

theorem rigidV (a : A) {t : T A} (h : Rigid t) : Rigid (var a ·ₗ t) := by
  intro u p
  cases p with | app l r => cases l; rw [h r]

theorem rigidArg (n : Nat) {r : T A} (h : Rigid r) : Rigid (arg n r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply rigidLam
    apply rigidV
    intro z k
    obtain ⟨_,s,e⟩ := unrenameStep _ k
    rw [e,ih s]; rfl

theorem rigidSend (n : Nat) (a : A) : Rigid (send n (var a)) := by
  induction n generalizing A with
  | zero => exact rigidLam (rigidV _ (rigidVar _))
  | succ n ih => exact rigidLam (rigidV _ (ih _))

theorem rigidW (n : Nat) : Rigid (W n) :=
  rigidLam (rigidLam (rigidV _ (rigidArg n (rigidVar _))))

theorem rigidBn (n : Nat) : Rigid (Bn n) := rigidLam (rigidSend _ _)

theorem sendSize (n : Nat) (a : A) : nodes (send n (var a)) = 3*n+4 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [send]
    simp only [nodes,z,w,ren,ih]
    omega

theorem bInj {m n : Nat} (h : Bn n = Bn m) : n = m := by
  have e := congrArg nodes (lam.inj h)
  simp only [z,sendSize] at e
  omega

theorem extend {x y v : T A} (h : Rigid (x ·ₗ y)) (k : Rigid v) :
    Rigid (x ·ₗ y ·ₗ v) := by
  intro u l
  cases l with | app l r => rw [h l,k r]

theorem rigidD : Rigid D := by
  unfold D enterW enterB give put box p z w
  simp only [ren]
  repeat' first | apply rigidLam | apply extend | apply rigidV | apply rigidVar

theorem rigidG : Rigid G :=
  rigidLam (rigidLam (extend (rigidV _ (rigidVar _)) (rigidVar _)))

theorem rigidShift {x : T A} (h : Rigid x) : Rigid (w x) := by
  intro v k
  obtain ⟨_,s,e⟩ := unrenameStep _ k
  rw [e,h s]; rfl

theorem rigidR : Rigid R :=
  rigidLam (extend (rigidV _ (rigidShift rigidG)) (rigidShift rigidD))

variable {n m j : Nat} {u v x y t : Closed}

def Stop (n : Nat) (x : Closed) := ∀ m j, Below x (target m j) → n = m
def Safe (x : Closed) := ∀ r s, ¬ Red x (p (r ·ₗ s))

theorem onlyArg {b : T (Option Empty)} : Stop n (lam b ·ₗ u) := by
  intro m j h
  cases j <;> cases h with | app l _ => cases l

theorem twoArg {b : T (Option Empty)} (g : Safe v) : Stop n (lam b ·ₗ u ·ₗ v) := by
  intro m j h
  cases j with
  | zero =>
    cases h with | app a _ =>
      cases a with | app l _ => cases l
  | succ k =>
    cases h with | app _ r =>
      cases k <;> exact (g _ _ r).elim

theorem safeBn : Safe (Bn m) := by
  intro r s h
  have e := Rigid.eq (rigidBn m) h
  cases m <;> cases (lam.inj e)

theorem safeR : Safe R := by
  intro r s h
  have e := rigidR.eq h
  cases (app.inj (lam.inj e)).1

theorem safeD : Safe D := by
  intro r s h
  have e := rigidD.eq h
  cases lam.inj e

theorem safeArg : Safe (arg m R) := by
  cases m with
  | zero => exact safeR
  | succ m =>
    intro r s h
    have e := (app.inj (lam.inj (Rigid.eq (rigidArg (m+1) rigidR) h))).2
    cases m <;> cases e

theorem initStop : Stop n (X n) := by
  intro m j h
  cases j with
  | zero =>
    cases h with | app _ v => exact bInj (Rigid.eq (rigidBn _) v).symm
  | succ k =>
    cases h with | app a _ =>
      cases a with | app l _ => cases l

/-- Carry the finite stop test through head steps. -/
structure Seq (n : Nat) (a b : Closed) : Prop where
  path : Path a b
  cut : ∀ {m j}, Red a (target m j) → n = m ∨ Red b (target m j)

theorem Seq.id : Seq n u u := ⟨.refl, fun h => .inr h⟩

theorem Seq.go (s : Stop n u) (a : WeakHead.Head u v) (r : Seq n v x) :
    Seq n u x := by
  refine ⟨.step a r.path,?_⟩
  intro m j e
  rcases Shorten.expose a e with b | d
  · exact .inl (s m j b)
  · exact r.cut d

theorem Seq.trans (l : Seq n u v) (r : Seq n v x) : Seq n u x := by
  refine ⟨l.path.trans r.path,?_⟩
  intro m j h
  rcases l.cut h with e | d
  · exact .inl e
  · exact r.cut d

theorem tt (k : Nat) (f : Closed) :
    Seq n (send k f ·ₗ arg k R) (f ·ₗ R) := by
  induction k with
  | zero =>
    rw [send,arg]
    apply Seq.go onlyArg .root
    simp only [w,z,sub,cancel,plug]
    exact .id
  | succ k ih =>
    rw [send,arg]
    apply Seq.go onlyArg .root
    simp only [sub,subSend,w,z,plug,cancel]
    unfold p
    apply Seq.go onlyArg .root
    simp only [sub,w,z,plug,cancel]
    exact ih

theorem play (f : Closed) :
    Seq n (W m ·ₗ (Bn m ·ₗ f) ·ₗ R) (f ·ₗ R) := by
  have a (q : Closed) : Seq n (W m ·ₗ q ·ₗ R) (q ·ₗ arg m R) := by
    unfold W
    apply Seq.go (twoArg safeR) (.left .root)
    simp only [sub,w,z,up,plug,subArg,ren]
    apply Seq.go onlyArg .root
    simp only [sub,plug,subArg,cancel]
    exact .id
  refine Seq.trans (a _) ?_
  unfold Bn
  apply Seq.go (twoArg safeArg) (.left .root)
  simp only [sub,plug,subSend,z]
  exact tt _ _

theorem finalSeq :
    Seq n (give (W n) (Bn n) ·ₗ R) (H (X n)) := by
  unfold give
  apply Seq.go onlyArg .root
  simp only [sub,subPut,w,z,cancel,plug]
  apply Seq.go onlyArg (.root (b := z ·ₗ w G ·ₗ w D))
  simp only [sub,w,z,cancel,plug]
  unfold put
  apply Seq.go (twoArg safeD) (.left .root)
  simp only [sub,subBox,w,z,cancel,plug]
  unfold box
  apply Seq.go onlyArg .root
  simp only [sub,subP,w,z,cancel,plug]
  exact .id

theorem afterFirst :
    Seq n (enterW R ·ₗ W n ·ₗ Bn n) (H (X n)) := by
  unfold enterW
  apply Seq.go (twoArg safeBn) (.left .root)
  simp only [sub,subB,z,w,cancel,plug]
  unfold enterB
  apply Seq.go onlyArg .root
  simp only [sub,subGive,z,w,cancel,plug]
  exact (play _).trans finalSeq

theorem openX : Seq n (X n) (H (X n)) := by
  apply Seq.go initStop (.left (.left (.root (b := enterW z))))
  simp only [subW,sub,z,plug]
  exact afterFirst

theorem fixed (n : Nat) : Fixed F (X n) :=
  Beta.root.trans openX.path.red.sound.symm

theorem devX (n : Nat) : Red (dev (X n)) (H (X n)) := by
  change Red (sub (plug (dev R)) (dev (enterW z)) ·ₗ dev (W n) ·ₗ dev (Bn n)) _
  have a := rigidD (all D)
  change lam (dev (enterW z)) = lam (enterW z) at a
  rw [lam.inj a,rigidR (all R),rigidW n (all _),rigidBn n (all _)]
  simp only [subW,sub,z,plug]
  exact afterFirst.path.red

theorem devH (h : Red (dev x) y) : Red (dev (H x)) (H y) := by
  have a : dev (p x) = p (dev x) := by
    simp only [p,z,w,dev,devRen]
  change Red (dev (G ·ₗ G) ·ₗ dev (p x)) _
  rw [a]
  apply Red.step (.root (Par.refl _) (Par.refl _))
  exact Red.app .refl (Red.lam (Red.app .refl
    (h.map (f := ren some) (fun g => g.rename _))))

theorem wave (m j : Nat) : Red (dev (target m j)) (target m (j+1)) := by
  induction j with
  | zero => exact devX m
  | succ j ih => exact devH ih

theorem advance (r : Red u v) (k : Red u (target m j)) :
    ∃ i, Red v (target m i) := by
  induction r generalizing j with
  | refl => exact ⟨_,k⟩
  | step a _ ih =>
    obtain ⟨_,p,q⟩ := k.strip a
    exact ih (q.trans (.step (finish p) (wave _ _)))

def alt (x : Closed) := lam (w G ·ₗ w G ·ₗ z) ·ₗ p x
def Orbit (x t : Closed) := t = H x ∨ t = alt x

theorem walk (h : Path u v) (l : Orbit x u) : Orbit x v := by
  induction h with
  | refl => exact l
  | step a _ ih =>
    apply ih
    rcases l with rfl | rfl
    · exact .inr (a.det (.left .root))
    · exact .inl (a.det .root)

theorem peel (h : Red (H x) (target m j)) :
    ∃ k, j = k+1 ∧ Red x (target m k) := by
  obtain ⟨_,a,b⟩ := factor h
  rcases walk a (show Orbit x (H x) from .inl rfl) with rfl | rfl
  · cases j with
    | zero =>
      cases b with | app l _ =>
        cases l with | app u _ => cases u
    | succ j =>
      cases b with | app _ v =>
        obtain ⟨_,k,e⟩ := packRed x v
        have f := congrArg (sub (plug ident)) (app.inj (lam.inj e)).2
        simp only [w,cancel] at f
        exact ⟨j,rfl,f.symm ▸ k⟩
  · cases j <;> cases b with | app l _ => cases l

theorem hit (h : Red (X n) (target m j)) : n = m := by
  induction j with
  | zero =>
    rcases openX.cut h with e | a
    · exact e
    obtain ⟨_,eq,_⟩ := peel a
    cases eq
  | succ j ih =>
    rcases openX.cut h with e | a
    · exact e
    obtain ⟨_,eq,k⟩ := peel a
    cases eq
    exact ih k

theorem separated (e : Beta (X n) (X m)) : n = m := by
  obtain ⟨_,u,v⟩ := churchRosser.mp e
  obtain ⟨_,w⟩ := advance v (show Red (X m) (target m 0) from .refl)
  exact hit (u.trans w)

theorem infinite : Infinite F := ⟨X,fixed,fun _ _ => separated⟩

#print axioms play
#print axioms fixed
#print axioms wave
#print axioms peel
#print axioms separated
#print axioms infinite
end FrontierResearch.Isolated

/- Can one replace an entire Ω spine by an external letter and other
   marked Ω leaves by t, before an arbitrary path with copies? -/
namespace FrontierResearch.Isolated.Change
open T Factor Bohm Recurrence BohmView BohmSeed
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x : A} {y : B} {a b u v : T A} {t : Closed}

def start : T A := closedIn omegaTerm

theorem rc (r : A → B) (c : Closed) : ren r (closedIn c) = closedIn c := by
  rw [renAsSub,closedSub]

theorem idle (k : Par (start : T A) v) : v = start := by
  obtain ⟨m,g,rfl⟩ := unrenameStep omegaTerm k
  rw [omegaRigid g]; rfl

inductive Spine : T A → Prop where
  | initial : Spine start
  | next {a b : T A} : Spine a → Spine (a ·ₗ b)

theorem Spine.renamed (h : Spine a) (r : A → B) : Spine (ren r a) := by
  induction h with
  | initial => rw [start,rc]; exact .initial
  | next _ ih => exact .next ih

theorem Spine.inst (h : Spine a) (r : A → T B) : Spine (sub r a) := by
  induction h with
  | initial => rw [start,closedSub]; exact .initial
  | next _ ih => exact .next ih

theorem Spine.after (h : Spine a) (k : Par a b) : Spine b := by
  induction h generalizing b with
  | initial => rw [idle k]; exact .initial
  | next l ih =>
    cases k with
    | app w _ => exact .next (ih w)
    | root => cases l

inductive Edit (t : Closed) : {A : Type} → A → T A → T A → Prop where
  | drop {A : Type} {z : A} {a : T A} : Spine a → Edit t z a (var z)
  | put {A : Type} {z : A} : Edit t z start (closedIn t)
  | leaf {A : Type} {z q : A} : Edit t z (var q) (var q)
  | ap {A : Type} {z : A} {a b c d : T A} :
      Edit t z a b → Edit t z c d → Edit t z (a ·ₗ c) (b ·ₗ d)
  | abs {A : Type} {z : A} {a b : T (Option A)} :
      Edit t (some z) a b → Edit t z (lam a) (lam b)

theorem Edit.renamed (h : Edit t x a b) (r : A → B) :
    Edit t (r x) (ren r a) (ren r b) := by
  induction h generalizing B with
  | drop s => exact .drop (s.renamed r)
  | put => rw [start,rc,rc]; exact .put
  | leaf => exact .leaf
  | ap _ _ l k => exact .ap (l _) (k _)
  | abs _ k => exact .abs (k (Option.map r))

theorem Edit.inst (h : Edit t x a b) {s r : A → T B} (g : r x = var y)
    (f : ∀ i, Edit t y (s i) (r i)) : Edit t y (sub s a) (sub r b) := by
  induction h generalizing B with
  | drop u => rw [sub,g]; exact .drop (u.inst _)
  | put => rw [start,closedSub,closedSub]; exact .put
  | leaf => exact f _
  | ap _ _ l k => exact .ap (l g f) (k g f)
  | abs _ k =>
    apply Edit.abs
    apply k
    · rw [up,g]; rfl
    · rintro (_|j)
      · exact .leaf
      · exact (f j).renamed some

theorem Edit.follows (h : Edit t x a b) (k : Par a u) :
    ∃ v, Par b v ∧ Edit t x u v := by
  induction h with
  | drop s => exact ⟨_,.refl _,.drop (s.after k)⟩
  | put => rw [idle k]; exact ⟨_,.refl _,.put⟩
  | leaf => cases k; exact ⟨_,.refl _,.leaf⟩
  | abs _ ih =>
    cases k with
    | lam w =>
      obtain ⟨_,p,h⟩ := ih w
      exact ⟨_,.lam p,.abs h⟩
  | ap e _ ih jh =>
    cases k with
    | app l r =>
      obtain ⟨_,p,h⟩ := ih l
      obtain ⟨_,q,g⟩ := jh r
      exact ⟨_,.app p q,.ap h g⟩
    | root l r =>
      cases e with
      | drop d => cases d
      | abs m =>
        obtain ⟨_,p,h⟩ := ih (.lam l)
        obtain ⟨_,q,g⟩ := jh r
        cases p with
        | lam p =>
          cases h with
          | abs h =>
            refine ⟨_,.root p q,h.inst rfl ?_⟩
            rintro (_|j)
            · exact g
            · exact .leaf

theorem replay (h : Edit t x a b) (k : Red a u) :
    ∃ v, Red b v ∧ Edit t x u v := by
  induction k generalizing b with
  | refl => exact ⟨_,.refl,h⟩
  | step w _ ih =>
    obtain ⟨_,p,h⟩ := h.follows w
    obtain ⟨_,q,g⟩ := ih h
    exact ⟨_,.step p q,g⟩

theorem fixRen (h : Edit t x a b) (r : A → A)
    (k : r x = x) (g : ren r a = a) : ren r b = b := by
  induction h with
  | leaf => exact g
  | drop _ => rw [ren,k]
  | put => rw [rc]
  | ap _ _ l d =>
    rw [ren] at g
    rw [ren,l r k (app.inj g).1,d r k (app.inj g).2]
  | abs _ l =>
    rw [ren] at g
    rw [ren,l _ (by rw [Option.map,k]) (lam.inj g)]

theorem field {c : T (Option A)} (h : Edit t (some x) (ren some a) c) :
    ∃ v, c = ren some v ∧ Edit t x a v := by
  let i := fun j => some ((j : Option A).getD x)
  have eq : ren i c = c := by
    apply fixRen h _ rfl
    rw [renRen]; rfl
  refine ⟨sub (plug (var x)) c,?_,?_⟩
  · rw [renSub]
    conv => lhs; rw [← eq,renAsSub]
    congr 1
    funext j; cases j <;> rfl
  · have k := h.inst (s := plug (var x)) (r := plug (var x)) (y := x)
        rfl (by rintro (_|j) <;> exact .leaf)
    rw [cancel] at k
    exact k

def g : T A := closedIn Isolated.G
def layer (a : T A) := g ·ₗ g ·ₗ Isolated.p a
def nest (j : Nat) (a : T A) : T A := Nat.rec (motive := fun _ => T A) a (fun _ v => layer v) j

theorem ordinary (h : Edit t x a b) (k : normal a = true) : b = a := by
  induction h with
  | leaf => rfl
  | drop s =>
    have bad {A : Type} {m : T A} (d : Spine m) : normal m = false := by
      induction d with
      | initial => rfl
      | next _ ih => simp only [normal,ih,Bool.and_false,Bool.false_and]
    rw [bad s] at k; contradiction
  | put => cases k
  | ap _ _ l d =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
    rw [l (Bool.and_eq_true_iff.mp u).2,d v]
  | abs _ l => rw [l k]

theorem safeLayer (h : Edit t x (layer a) b) :
    ∃ v, b = layer v ∧ Edit t x a v := by
  unfold layer Isolated.p Isolated.z Isolated.w at h
  cases h with
  | drop s =>
    cases s with
    | next d =>
      cases d with
      | next f => cases f
  | ap l r =>
    cases l with
    | drop d => cases d with | next f => cases f
    | ap i j =>
      rw [ordinary i rfl,ordinary j rfl]
      cases r with
      | drop d => cases d
      | abs m =>
        cases m with
        | drop d => cases d with | next f => cases f
        | ap e f =>
          rw [ordinary e rfl]
          obtain ⟨v,rfl,k⟩ := field f
          exact ⟨_,rfl,k⟩

theorem safeNest {j : Nat} (h : Edit t x (nest j a) b) :
    ∃ v, b = nest j v ∧ Edit t x a v := by
  induction j generalizing b with
  | zero => exact ⟨_,rfl,h⟩
  | succ j ih =>
    obtain ⟨w,rfl,e⟩ := safeLayer h
    obtain ⟨_,rfl,k⟩ := ih e
    exact ⟨_,rfl,k⟩

/- Either restore a local computation or select its whole mask.
   Under a common binder the new name must be weakened. -/
inductive Choose (t : Closed) : {A : Type} → A → T A → T A → Prop where
  | keep {A : Type} {x : A} {a b c : T A} :
      Edit t x a b → Red b c → Choose t x a c
  | drop {A : Type} {x : A} {a : T A} : Spine a → Choose t x a (var x)
  | ap {A : Type} {x : A} {a b c d : T A} :
      Choose t x a b → Choose t x c d → Choose t x (a ·ₗ c) (b ·ₗ d)
  | abs {A : Type} {x : A} {a b : T (Option A)} :
      Choose t (some x) a b → Choose t x (lam a) (lam b)

theorem choose (h : Choose t x a b) : ∃ s, Edit t x a s ∧ Red s b := by
  induction h with
  | keep e r => exact ⟨_,e,r⟩
  | drop s => exact ⟨_,.drop s,.refl⟩
  | ap _ _ l d =>
    obtain ⟨_,p,f⟩ := l
    obtain ⟨_,q,g⟩ := d
    exact ⟨_,.ap p q,.app f g⟩
  | abs _ ih =>
    obtain ⟨_,e,r⟩ := ih
    exact ⟨_,.abs e,.lam r⟩

open FastestPoint.Development

theorem round (j : Nat) (a : T A) : Red (dev (nest j a)) (nest j (dev a)) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    have w : dev (Isolated.p (nest j a)) = Isolated.p (dev (nest j a)) := by
      simp only [Isolated.p,Isolated.z,Isolated.w,dev,devRen]
    change Red (dev (g ·ₗ g) ·ₗ dev (Isolated.p (nest j a))) _
    rw [w]
    apply Red.step (.root (Par.refl _) (Par.refl _))
    exact Red.app .refl (Red.lam (Red.app .refl
      (ih.map (f := ren some) (fun d => d.rename _))))

theorem restore {j : Nat} (r : Red a b) (k : Red a (nest j u)) :
    ∃ v, Red b (nest j v) := by
  induction r generalizing u with
  | refl => exact ⟨_,k⟩
  | step a _ ih =>
    obtain ⟨_,p,q⟩ := k.strip a
    exact ih (q.trans (.step (finish p) (round _ _)))

theorem project {j : Nat} (h : Choose t x a b) (k : Beta a (nest j u)) :
    ∃ v, Beta b (nest j v) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp k
  obtain ⟨_,w⟩ := restore r (show Red (nest j u) (nest j u) from .refl)
  obtain ⟨_,p,q⟩ := choose h
  obtain ⟨_,g,r⟩ := replay p (l.trans w)
  obtain ⟨v,rfl,_⟩ := safeNest r
  exact ⟨v,q.sound.symm.trans g.sound⟩

/- Lift the first path, tracking open, Ω, restored and concrete terms.
   At a marked site only the latter three affect the second path. -/
inductive Lift (t : Closed) : {A : Type} → A → T A → T A → T A → T A → Prop where
  | slot {A : Type} {x : A} {m a r b : T A} :
      Spine a → Edit t x a r → Red r b → Lift t x m a r b
  | leaf {A : Type} {x j : A} : Lift t x (var j) (var j) (var j) (var j)
  | ap {A : Type} {x : A} {m a r b n c s d : T A} :
      Lift t x m a r b → Lift t x n c s d →
      Lift t x (m ·ₗ n) (a ·ₗ c) (r ·ₗ s) (b ·ₗ d)
  | abs {A : Type} {x : A} {m a r b : T (Option A)} :
      Lift t (some x) m a r b → Lift t x (lam m) (lam a) (lam r) (lam b)

variable {m r n s : T A}

theorem Lift.unchanged (x : A) (m : T A) : Lift t x m m m m := by
  induction m with
  | var => exact .leaf
  | app _ _ l d => exact .ap (l x) (d x)
  | lam _ ih => exact .abs (ih _)

theorem Lift.read (p : Lift t x m a r b) : Edit t x a r ∧ Red r b := by
  induction p with
  | slot _ e k => exact ⟨e,k⟩
  | leaf => exact ⟨.leaf,.refl⟩
  | ap _ _ l d => exact ⟨.ap l.1 d.1,.app l.2 d.2⟩
  | abs _ ih => exact ⟨.abs ih.1,.lam ih.2⟩

theorem Lift.renamed (p : Lift t x m a r b) (f : A → B) :
    Lift t (f x) (ren f m) (ren f a) (ren f r) (ren f b) := by
  induction p generalizing B with
  | slot d e k => exact .slot (d.renamed f) (e.renamed f) (k.map (fun u => u.rename f))
  | leaf => exact .leaf
  | ap _ _ l d => exact .ap (l _) (d _)
  | abs _ ih => exact .abs (ih (Option.map f))

theorem replaceEach {p q : A → T B} (h : ∀ i, Red (p i) (q i)) (m : T A) :
    Red (sub p m) (sub q m) := by
  induction m generalizing B with
  | var => exact h _
  | app _ _ il ir => exact .app (il h) (ir h)
  | lam _ ih =>
    apply Red.lam
    apply ih
    rintro (_|j)
    · exact .refl
    · exact (h j).map (f := ren some) (fun d => d.rename _)

theorem Lift.inst (p : Lift t x m a r b) {f g h i : A → T B} (e : h x = var y)
    (k : ∀ j, Lift t y (f j) (g j) (h j) (i j)) :
    Lift t y (sub f m) (sub g a) (sub h r) (sub i b) := by
  induction p generalizing B with
  | slot d u l =>
    refine .slot (d.inst _) (u.inst e (fun j => (k j).read.1)) ?_
    exact (replaceEach (fun j => (k j).read.2) _).trans
      (l.map (f := sub i) (fun w => w.subst (fun _ => .refl _)))
  | leaf => exact k _
  | ap _ _ l d => exact .ap (l e k) (d e k)
  | abs _ ih =>
    apply Lift.abs
    apply ih
    · rw [up,e]; rfl
    · rintro (_|j)
      · exact .leaf
      · exact (k j).renamed some

theorem Lift.step (p : Lift t x m a r b) (d : Par b u) :
    ∃ m' a' r', Par m m' ∧ Par a a' ∧ Lift t x m' a' r' u := by
  induction d with
  | var => exact ⟨_,_,_,.refl _,.refl _,p⟩
  | lam k ih =>
    cases p with
    | slot d e f => exact ⟨_,_,_,.refl _,.refl _,.slot d e (f.trans (.step (.lam k) .refl))⟩
    | abs l =>
      obtain ⟨_,_,_,w,v,h⟩ := ih l
      exact ⟨_,_,_,.lam w,.lam v,.abs h⟩
  | app l d ih jh =>
    cases p with
    | slot c e f => exact ⟨_,_,_,.refl _,.refl _,.slot c e (f.trans (.step (.app l d) .refl))⟩
    | ap g h =>
      obtain ⟨_,_,_,w,v,k⟩ := ih g
      obtain ⟨_,_,_,i,j,u⟩ := jh h
      exact ⟨_,_,_,.app w i,.app v j,.ap k u⟩
  | root l d ih jh =>
    cases p with
    | slot c e f => exact ⟨_,_,_,.refl _,.refl _,.slot c e (f.trans (.step (.root l d) .refl))⟩
    | ap g h =>
      cases g with
      | slot c e f =>
        exact ⟨_,_,_,.refl _,.refl _,.slot (.next c) (.ap e h.read.1)
          ((f.app h.read.2).trans (.step (.root l d) .refl))⟩
      | abs g =>
        obtain ⟨_,_,_,w,v,k⟩ := ih g
        obtain ⟨_,_,rhs,i,j,u⟩ := jh h
        refine ⟨_,_,_,.root w i,.root v j,k.inst (h := plug rhs) (i := plug _) rfl ?_⟩
        rintro (_|y)
        · exact u
        · exact .leaf

theorem Lift.path (p : Lift t x m a r b) (d : Red b u) :
    ∃ m' a' r', Red m m' ∧ Red a a' ∧ Lift t x m' a' r' u := by
  induction d generalizing m a r with
  | refl => exact ⟨_,_,_,.refl,.refl,p⟩
  | step k _ ih =>
    obtain ⟨_,_,_,w,v,h⟩ := p.step k
    obtain ⟨_,_,_,i,j,f⟩ := ih h
    exact ⟨_,_,_,.step w i,.step v j,f⟩

inductive Cut : {A : Type} → A → T A → T A → Prop where
  | here {A : Type} {x : A} {m : T A} : Cut x m (var x)
  | lhs {A : Type} {x : A} {m n p : T A} : Cut x m n → Cut x (m ·ₗ p) (n ·ₗ p)
  | rhs {A : Type} {x : A} {m n p : T A} : Cut x m n → Cut x (p ·ₗ m) (p ·ₗ n)
  | body {A : Type} {x : A} {m n : T (Option A)} : Cut (some x) m n → Cut x (lam m) (lam n)

theorem Lift.pick (p : Lift t x m a r b) :
    m = b ∨ ∃ c, Cut x b c ∧ Choose t x a c := by
  induction p with
  | slot d _ _ => exact .inr ⟨_,.here,.drop d⟩
  | leaf => exact .inl rfl
  | ap l d ih jh =>
    rcases ih with e|⟨_,i,k⟩
    · rcases jh with f|⟨_,i,k⟩
      · rw [e,f]; exact .inl rfl
      · exact .inr ⟨_,.rhs i,.ap (.keep l.read.1 l.read.2) k⟩
    · exact .inr ⟨_,.lhs i,.ap k (.keep d.read.1 d.read.2)⟩
  | abs _ ih =>
    rcases ih with e|⟨_,i,k⟩
    · exact .inl (congrArg lam e)
    · exact .inr ⟨_,.body i,.abs k⟩

theorem single {v₀ : Closed} {j : Nat} (x : A) (Y : Closed) (p : Red (Y ·ₗ t) v₀)
    (k : Beta ((closedIn Y : T A) ·ₗ start) (nest j u)) :
    Red (closedIn Y ·ₗ var x) (closedIn v₀) ∨
    ∃ c w, Cut x (closedIn v₀) c ∧ Beta c (nest j w) := by
  have h : Lift t x (closedIn Y ·ₗ var x) (closedIn Y ·ₗ start)
      (closedIn Y ·ₗ closedIn t) (closedIn Y ·ₗ closedIn t) :=
    .ap (.unchanged _ _) (.slot .initial .put .refl)
  obtain ⟨_,_,_,l,d,e⟩ := h.path (p.map (f := ren Empty.elim) (fun w => w.rename _))
  rcases e.pick with rfl|⟨c,r,w⟩
  · exact .inl l
  · obtain ⟨z,q⟩ := project w (d.sound.symm.trans k)
    exact .inr ⟨c,z,r,q⟩

#print axioms single
#print axioms replay
#print axioms safeNest
#print axioms project
end FrontierResearch.Isolated.Change
""")
