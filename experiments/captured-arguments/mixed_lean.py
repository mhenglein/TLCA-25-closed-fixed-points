"""Test mixing, cancellation, recovered atoms and whole-zero covers via Lean stdin."""
print(r"""import FrontierResearch.Relevant
import FrontierResearch.Recurrence
import FrontierResearch.Stages
import FrontierResearch.FastestPoint.Development

/- Can different inputs meet by stopping at different times in U?
   The two active branches advance by 2 and 4 on each full turn. -/
namespace FrontierResearch.Mixed
open T WeakHead Stages FastestPoint.Development
local infixl:70 " ·ₗ " => T.app
variable {B E : Type}
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

def z : T (Option B) := var none
def up1 (x : T B) := ren some x
def cell (q a b c d : T B) := q ·ₗ a ·ₗ b ·ₗ c ·ₗ d
def diag (u a x : T B) := cell u a x a x
def cr (u x y : T B) := cell u x y x y
def rhs (a u w x y z : T B) :=
  cell u a (cr u x w) a (cr u (diag u a (diag u a z)) y)

def j5 (a u w x y : T B) := lam (rhs (up1 a) (up1 u) (up1 w) (up1 x) (up1 y) z)
def j4 (a u w x : T B) := lam (j5 (up1 a) (up1 u) (up1 w) (up1 x) z)
def j3 (a u w : T B) := lam (j4 (up1 a) (up1 u) (up1 w) z)
def j2 (a u : T B) := lam (j3 (up1 a) (up1 u) z)
def j1 (a : T B) := lam (j2 (up1 a) z)
def J : T B := lam (j1 z)

def start (g i : T B) := g ·ₗ g ·ₗ i ·ₗ g ·ₗ i ·ₗ g ·ₗ i ·ₗ g
def tailI (a u d h v r f : T B) :=
  cell u a a a (d ·ₗ d ·ₗ h ·ₗ v ·ₗ r ·ₗ f ·ₗ h ·ₗ d)
def i6 (a u g h v r : T B) := lam (tailI (up1 a) (up1 u) (up1 g) (up1 h) (up1 v) (up1 r) z)
def i5 (a u g h v : T B) := lam (i6 (up1 a) (up1 u) (up1 g) (up1 h) (up1 v) z)
def i4 (a u g h : T B) := lam (i5 (up1 a) (up1 u) (up1 g) (up1 h) z)
def i3 (a u g : T B) := lam (i4 (up1 a) (up1 u) (up1 g) z)
def i2 (a u : T B) := lam (i3 (up1 a) (up1 u) z)
def i1 (a : T B) := lam (i2 (up1 a) z)
def I : T B := lam (i1 z)
def half (g : T B) := lam (z ·ₗ start (up1 g) I ·ₗ (up1 g ·ₗ up1 g ·ₗ J))
def D : T B := lam (half z)
def A : T B := start D I
def Q : T B := D ·ₗ D ·ₗ J
def U (a b c d : T B) := cell Q a b c d
def K (x y : T B) := U A x A y
def F (x : T B) := K x x
def G (x : T B) := F (F x)
def C (x y : T B) := U x y x y
def M (x y : T B) := C x (F y)
def after (a b c d : T B) := K (C b a) (C (G d) c)

theorem subI (s : B → T E) : sub s I = I := rfl
theorem subJ (s : B → T E) : sub s J = J := rfl
theorem subD (s : B → T E) : sub s D = D := rfl
theorem subA (s : B → T E) : sub s A = A := rfl
theorem subQ (s : B → T E) : sub s Q = Q := rfl
theorem sub5 (s : B → T E) (a u w x y : T B) :
    sub s (j5 a u w x y) = j5 (sub s a) (sub s u) (sub s w) (sub s x) (sub s y) := by
  simp only [j5,rhs,diag,cr,cell,up1,z,sub,up,BohmSeed.shift]
theorem sub4 (s : B → T E) (a u w x : T B) :
    sub s (j4 a u w x) = j4 (sub s a) (sub s u) (sub s w) (sub s x) := by
  simp only [j4,sub5,up1,z,sub,up,BohmSeed.shift]
theorem sub3 (s : B → T E) (a u w : T B) :
    sub s (j3 a u w) = j3 (sub s a) (sub s u) (sub s w) := by
  simp only [j3,sub4,up1,z,sub,up,BohmSeed.shift]
theorem sub2 (s : B → T E) (a u : T B) : sub s (j2 a u) = j2 (sub s a) (sub s u) := by
  simp only [j2,sub3,up1,z,sub,up,BohmSeed.shift]
theorem sub1 (s : B → T E) (a : T B) : sub s (j1 a) = j1 (sub s a) := by
  simp only [j1,sub2,up1,z,sub,up,BohmSeed.shift]
variable {a b c d e f p q u v x y t : T B} {i j k n m : Nat}

theorem subi6 (s : B → T E) (a u g h v r : T B) :
    sub s (i6 a u g h v r) = i6 (sub s a) (sub s u) (sub s g) (sub s h) (sub s v) (sub s r) := by
  simp only [i6,tailI,cell,up1,z,sub,up,BohmSeed.shift]
theorem subi5 (s : B → T E) (a u g h v : T B) :
    sub s (i5 a u g h v) = i5 (sub s a) (sub s u) (sub s g) (sub s h) (sub s v) := by
  simp only [i5,subi6,up1,z,sub,up,BohmSeed.shift]
theorem subi4 (s : B → T E) (a u g h : T B) :
    sub s (i4 a u g h) = i4 (sub s a) (sub s u) (sub s g) (sub s h) := by
  simp only [i4,subi5,up1,z,sub,up,BohmSeed.shift]
theorem subi3 (s : B → T E) (a u g : T B) :
    sub s (i3 a u g) = i3 (sub s a) (sub s u) (sub s g) := by
  simp only [i3,subi4,up1,z,sub,up,BohmSeed.shift]
theorem subi2 (s : B → T E) (a u : T B) :
    sub s (i2 a u) = i2 (sub s a) (sub s u) := by
  simp only [i2,subi3,up1,z,sub,up,BohmSeed.shift]
theorem subi1 (s : B → T E) (a : T B) :
    sub s (i1 a) = i1 (sub s a) := by
  simp only [i1,subi2,up1,z,sub,up,BohmSeed.shift]
theorem ih0 (a : T B) : WeakHead.Head (I ·ₗ a) (i1 a) := by
  unfold I
  apply fire
  simp only [subi1,z,sub,plug]
theorem ih1 (a u : T B) : WeakHead.Head (i1 a ·ₗ u) (i2 a u) := by
  unfold i1
  apply fire
  simp only [subi2,up1,z,sub,plug,cancel]
theorem ih2 (a u g : T B) : WeakHead.Head (i2 a u ·ₗ g) (i3 a u g) := by
  unfold i2
  apply fire
  simp only [subi3,up1,z,sub,plug,cancel]
theorem ih3 (a u g h : T B) : WeakHead.Head (i3 a u g ·ₗ h) (i4 a u g h) := by
  unfold i3
  apply fire
  simp only [subi4,up1,z,sub,plug,cancel]
theorem ih4 (a u g h v : T B) : WeakHead.Head (i4 a u g h ·ₗ v) (i5 a u g h v) := by
  unfold i4
  apply fire
  simp only [subi5,up1,z,sub,plug,cancel]
theorem ih5 (a u g h v r : T B) : WeakHead.Head (i5 a u g h v ·ₗ r) (i6 a u g h v r) := by
  unfold i5
  apply fire
  simp only [subi6,up1,z,sub,plug,cancel]
theorem ih6 (a u g h v r f : T B) : WeakHead.Head (i6 a u g h v r ·ₗ f) (tailI a u g h v r f) := by
  unfold i6
  apply fire
  simp only [tailI,cell,up1,z,sub,plug,cancel]
theorem second (x : T B) : WeakHead.Head (half D ·ₗ x) (x ·ₗ A ·ₗ Q) := by
  unfold half
  apply fire
  simp only [start,z,up1,sub,plug,cancel,subI,subJ]
  rfl
theorem j0h : WeakHead.Head ((J : T B) ·ₗ A) (j1 A) := by
  unfold J
  apply fire
  simp only [sub1,z,sub,plug]
theorem j1h : WeakHead.Head (j1 (A : T B) ·ₗ Q) (j2 A Q) := by
  unfold j1
  apply fire
  simp only [sub2,z,up1,sub,plug,cancel]
theorem j2h : WeakHead.Head (j2 A Q ·ₗ a) (j3 A Q a) := by
  unfold j2
  apply fire
  simp only [sub3,z,up1,sub,plug,cancel]
theorem j3h : WeakHead.Head (j3 A Q a ·ₗ b) (j4 A Q a b) := by
  unfold j3
  apply fire
  simp only [sub4,up1,z,sub,plug,cancel]
theorem j4h : WeakHead.Head (j4 A Q a b ·ₗ c) (j5 A Q a b c) := by
  unfold j4
  apply fire
  simp only [sub5,up1,z,sub,plug,cancel]
theorem j5h : WeakHead.Head (j5 A Q a b c ·ₗ d) (after a b c d) := by
  unfold j5
  apply fire
  simp only [rhs,cell,cr,diag,up1,z,sub,plug,cancel]
  rfl

theorem hDD : WeakHead.Head ((D : T B) ·ₗ D) (half D) := by
  apply fire (b:=half z)
  simp only [half,z,up1,sub,plug,up,ren,start,subI,subJ]

theorem devDD : dev ((D : T B) ·ₗ D) = half D := by
  change sub (plug (dev D)) (dev (half z)) = _
  have d : dev (D : T B) = D := rfl
  have f : dev (half (z : T (Option B))) = half z := rfl
  rw [d,f]
  simp only [half,z,up1,sub,plug,up,ren,start,subI,subJ]

theorem seedSteps : Path (half D ·ₗ I ·ₗ D ·ₗ I ·ₗ D ·ₗ I ·ₗ D : T B) (U A A A A) := by
  apply Path.step (.left (.left (.left (.left (.left (second I))))))
  apply Path.step (.left (.left (.left (.left (.left (.left (ih0 A)))))))
  apply Path.step (.left (.left (.left (.left (.left (ih1 A Q))))))
  apply Path.step (.left (.left (.left (.left (ih2 A Q D)))))
  apply Path.step (.left (.left (.left (ih3 A Q D I))))
  apply Path.step (.left (.left (ih4 A Q D I D)))
  apply Path.step (.left (ih5 A Q D I D I))
  apply Path.step (ih6 A Q D I D I D)
  exact .refl

theorem seedWave : Red (dev (A : T B)) (U A A A A) := by
  change Red (dev (D ·ₗ D) ·ₗ I ·ₗ D ·ₗ I ·ₗ D ·ₗ I ·ₗ D) _
  rw [devDD]
  exact seedSteps.red

def ar : T B → Nat
  | app a _ => ar a + 1
  | _ => 0

theorem arEq (h : Below x y) : ar x = ar y := by
  induction h with
  | app _ _ ih => exact congrArg (· + 1) ih
  | lam | var => rfl

theorem absInv {s : T (Option B)} (h : Red (lam s) y) :
    ∃ r, y = lam r ∧ Red s r := by
  generalize e : lam s = t at h
  induction h generalizing s with
  | refl => exact ⟨_,e.symm,.refl⟩
  | step a _ ih =>
    subst_vars
    cases a with
    | lam k =>
      obtain ⟨r,u,g⟩ := ih rfl
      exact ⟨r,u,.step k g⟩

theorem jd : ¬Below (J : T B) D := by
  intro h
  cases h with
  | lam p =>
    obtain ⟨_,e,r⟩ := absInv p
    cases lam.inj e
    obtain ⟨_,f,_⟩ := absInv r
    cases f

inductive End : T B → Prop
  | node (a b c d : T B) : End (U a b c d)
  | seed : End A
  | abs (a : T (Option B)) : End (lam a)
  | high (t : T B) : ar t = 8 → End t

def Avoid (x : T B) := ∀ {t}, End t → ¬Below x t

theorem middle {n : Nat} (e : ar x = n) (l : 0 < n) (r : n < 6) : Avoid x := by
  intro t p b
  rw [arEq b] at e
  cases p with
  | node => change 6 = n at e; omega
  | seed => change 7 = n at e; omega
  | abs => change 0 = n at e; omega
  | high _ h => omega

theorem exceptJ : Avoid (J ·ₗ A ·ₗ Q ·ₗ a ·ₗ b ·ₗ c ·ₗ d) := by
  intro t p h
  have e := arEq h
  change 6 = _ at e
  cases p with
  | seed => change 6 = 7 at e; contradiction
  | abs => change 6 = 0 at e; contradiction
  | high _ h => omega
  | node =>
    cases h with | app h _ =>
      cases h with | app h _ =>
        cases h with | app h _ =>
          cases h with | app h _ =>
            cases h with | app h _ =>
              cases h with | app h _ => exact jd h

structure Skip (x y : T B) : Prop where
  path : Path x y
  tail : ∀ {i p t}, Trace i x p → Below p t → End t → ∃ j, j ≤ i ∧ Trace j y p

theorem Skip.id : Skip x x := ⟨.refl,fun r _ _ => ⟨_,.refl,r⟩⟩

theorem Skip.step (a : Avoid x) (b : WeakHead.Head x y) (s : Skip y t) :
    Skip x t := by
  refine ⟨.step b s.path,?_⟩
  intro i p z r k l
  cases r with
  | refl => exact (a l k).elim
  | step h g =>
    cases h.det b
    obtain ⟨j,v,w⟩ := s.tail g k l
    exact ⟨j,Nat.le.step v,w⟩

theorem stages :
    Skip (half D ·ₗ J ·ₗ a ·ₗ b ·ₗ c ·ₗ d) (after a b c d) := by
  apply Skip.step (middle (n:=5) rfl (by decide) (by decide))
    (.left (.left (.left (.left (second J)))))
  apply Skip.step exceptJ (.left (.left (.left (.left (.left j0h)))))
  apply Skip.step (middle (n:=5) rfl (by decide) (by decide))
    (.left (.left (.left (.left j1h))))
  apply Skip.step (middle (n:=4) rfl (by decide) (by decide))
    (.left (.left (.left j2h)))
  apply Skip.step (middle (n:=3) rfl (by decide) (by decide)) (.left (.left j3h))
  apply Skip.step (middle (n:=2) rfl (by decide) (by decide)) (.left j4h)
  exact Skip.step (middle (n:=1) rfl (by decide) (by decide)) j5h .id

theorem first : WeakHead.Head (U a b c d) (half D ·ₗ J ·ₗ a ·ₗ b ·ₗ c ·ₗ d) :=
  .left (.left (.left (.left (.left hDD))))

theorem unfoldU : Red (U a b c d) (after a b c d) :=
  (Path.step first stages.path).red

theorem unfoldA : Red (A : T B) (F A) := .step (all A) seedWave

theorem turn (r : Trace i (U a b c d) p) (h : Below p t) (l : End t) :
    Below (U a b c d) t ∨ ∃ j, j < i ∧ Trace j (after a b c d) p := by
  cases r with
  | refl => exact .inl h
  | step a r =>
    cases a.det first
    obtain ⟨j,w,v⟩ := stages.tail r h l
    exact .inr ⟨_,Nat.lt_succ_of_le w,v⟩

theorem outWave (r : Red (dev a) e) (s : Red (dev b) f)
    (t : Red (dev c) x) (v : Red (dev d) y) :
    Red (dev (U a b c d)) (after e f x y) := by
  change Red (dev (D ·ₗ D) ·ₗ J ·ₗ dev a ·ₗ dev b ·ₗ dev c ·ₗ dev d) _
  rw [devDD]
  exact (Red.app (.app (.app (.app .refl r) s) t) v).trans stages.path.red

theorem ucon (h : Beta a e) (i : Beta b f) (j : Beta c x) (k : Beta d y) :
    Beta (U a b c d) (U e f x y) := .app (.app (.app (.app .refl h) i) j) k
theorem kcon (h : Beta a b) (i : Beta c d) : Beta (K a c) (K b d) :=
  ucon .refl h .refl i
theorem ccon (h : Beta a b) (i : Beta c d) : Beta (C a c) (C b d) := ucon h i h i
theorem fcon (h : Beta a b) : Beta (F a) (F b) := kcon h h
theorem gcon (h : Beta a b) : Beta (G a) (G b) := fcon (fcon h)

theorem anchor : Beta (G A : T B) A :=
  (fcon unfoldA.sound.symm).trans unfoldA.sound.symm

theorem flip (x : T B) : Beta (C x A) (G x) :=
  unfoldU.sound.trans (kcon .refl (ccon anchor .refl))

theorem advanceK (x y : T B) : Beta (K x y) (K (G x) (G (G y))) :=
  unfoldU.sound.trans (kcon (flip _) (flip _))

theorem axes (x : T B) : Beta (M x A) (G x) ∧ Beta (M A x) (G x) :=
  ⟨(ccon .refl unfoldA.sound.symm).trans (flip _),.refl⟩

theorem exchange (x : T B) (h : Beta (G y) y) : Beta (C x y) (F (C y x)) :=
  unfoldU.sound.trans (kcon .refl (ccon h .refl))

theorem mixed (h : Beta (G x) x) (k : Beta (G y) y) : Beta (G (M x y)) (M x y) :=
  ((exchange x (fcon k)).trans (fcon (exchange (F y) h))).symm

def pow (x : T B) : Nat → T B
  | 0 => x
  | n+1 => F (pow x n)

theorem jump (n k : Nat) (x : T B) :
    Beta (K (pow x (n+2*k)) (pow x (n+4*k))) (pow x (n+1)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    rw [show n+2*(k+1) = n+2*k+2 by omega, show n+4*(k+1) = n+4*k+4 by omega]
    exact (advanceK _ _).symm.trans ih

inductive Pure : T B → Prop
  | start : Pure A
  | node {a b c d : T B} : Pure a → Pure b → Pure c → Pure d → Pure (U a b c d)

inductive Tree (x : T B) : Nat → T B → Prop
  | leaf {t : T B} : Beta x t → Tree x 0 t
  | horiz {n : Nat} (k : Nat) {a b c d : T B} :
      Pure a → Tree x (n+2*k) b → Pure c → Tree x (n+4*k) d →
      Tree x (n+1) (U a b c d)
  | vert {n : Nat} {a b c d : T B} :
      Tree x n a → Pure b → Tree x n c → Pure d → Tree x (n+2) (U a b c d)

theorem Pure.eq (h : Pure t) : Beta t A := by
  induction h with
  | start => exact .refl
  | node _ _ _ _ h i j k => exact (ucon h i j k).trans unfoldA.sound.symm

theorem Tree.eq (h : Tree x n t) : Beta t (pow x n) := by
  induction h with
  | leaf e => exact e.symm
  | horiz k h _ j _ l r => exact (ucon h.eq l j.eq r).trans (jump _ _ _)
  | vert _ i _ k l r => exact (ucon l i.eq r k.eq).trans (flip _)

theorem Pure.wrap (h : Pure x) : Pure (F x) := .node .start h .start h
theorem Tree.wrap (h : Tree x n t) : Tree x (n+1) (F t) := .horiz 0 .start h .start h
theorem Tree.power (x : T B) (n : Nat) : Tree x n (pow x n) := by
  induction n with
  | zero => exact .leaf .refl
  | succ _ ih => exact ih.wrap

theorem hor (k : Nat) (r : Pure a) (s : Tree x (n+2*k) b)
    (t : Pure c) (u : Tree x (n+4*k) d) :
    Tree x (n+1) (after a b c d) := by
  apply Tree.horiz (k+1) .start _ .start _
  · rw [show n+2*(k+1) = n+2*k+2 by omega]
    exact .vert s r s r
  · rw [show n+4*(k+1) = n+4*k+2+2 by omega]
    exact .vert u.wrap.wrap t u.wrap.wrap t

theorem ver (r : Tree x n a) (s : Pure b) (t : Tree x n c) (u : Pure d) :
    Tree x (n+2) (after a b c d) :=
  .horiz 0 .start (.horiz 0 s r s r) .start (.horiz 0 u.wrap.wrap t u.wrap.wrap t)

theorem Pure.wave (h : Pure t) : ∃ v, Red (dev t) v ∧ Pure v := by
  induction h with
  | start => exact ⟨_,seedWave,Pure.start.wrap⟩
  | node _ _ _ _ h i j k =>
    obtain ⟨_,r,u⟩ := h
    obtain ⟨_,s,v⟩ := i
    obtain ⟨_,t,w⟩ := j
    obtain ⟨_,p,z⟩ := k
    exact ⟨_,outWave r s t p,.node .start (.node v u v u) .start (.node z.wrap.wrap w z.wrap.wrap w)⟩

theorem Tree.wave (h : Tree x n t) : ∃ v, Red (dev t) v ∧ Tree x n v := by
  induction h with
  | leaf e => exact ⟨_,.refl,.leaf (e.trans (all _).sound)⟩
  | horiz k h _ j _ l r =>
    obtain ⟨_,s,u⟩ := h.wave
    obtain ⟨_,t,v⟩ := l
    obtain ⟨_,p,w⟩ := j.wave
    obtain ⟨_,q,z⟩ := r
    exact ⟨_,outWave s t p q,hor k u v w z⟩
  | vert _ i _ k l r =>
    obtain ⟨_,s,u⟩ := l
    obtain ⟨_,t,v⟩ := i.wave
    obtain ⟨_,p,w⟩ := r
    obtain ⟨_,q,z⟩ := k.wave
    exact ⟨_,outWave s t p q,ver u v w z⟩

theorem cofinal {P : T B → Prop}
    (wave : ∀ {q}, P q → ∃ v, Red (dev q) v ∧ P v)
    (r : Red u v) (a : Red u t) (b : P t) : ∃ w, Red v w ∧ P w := by
  induction r generalizing t with
  | refl => exact ⟨_,a,b⟩
  | step k _ ih =>
    obtain ⟨_,l,h⟩ := a.strip k
    obtain ⟨w,q,d⟩ := wave b
    exact ih (h.trans (.step (finish l) q)) d

theorem noLambda (n : Nat) (x : T B) (s : T (Option B)) :
    ¬Red (pow x (n+1)) (lam s) := by
  intro r
  obtain ⟨_,h,k⟩ := cofinal Tree.wave r .refl (Tree.power x (n+1))
  obtain ⟨_,rfl,_⟩ := absInv h
  cases k

theorem pathOf (r : Trace i u p) : Path u p := by
  induction r with
  | refl => exact .refl
  | step h _ ih => exact .step h ih

theorem revealAux (h : Tree x n u) (r : Trace i u p) (b : Below p t) (e : End t) :
    ∃ v, Tree x n v ∧ Below v t := by
  induction i using Nat.strongRecOn generalizing u n with
  | ind i ih =>
    cases h with
    | leaf g =>
      have k := (pathOf r).red.trans b.red
      exact ⟨_,.leaf (g.trans k.sound),.refl _⟩
    | horiz k a c d f =>
      rcases turn r b e with l | ⟨j,v,q⟩
      · exact ⟨_,.horiz k a c d f,l⟩
      · exact ih j v (hor k a c d f) q
    | vert a c d f =>
      rcases turn r b e with l | ⟨j,v,q⟩
      · exact ⟨_,.vert a c d f,l⟩
      · exact ih j v (ver a c d f) q

theorem reveal (h : Tree x n u) (l : Red u t) (e : End t) :
    ∃ v, Tree x n v ∧ Below v t := by
  obtain ⟨_,p,b⟩ := factor l
  obtain ⟨_,r⟩ := count p
  exact revealAux h r b e

theorem parts {w r s : T B} (l : Below (U a b c d) (U w r s t)) :
    Red a w ∧ Red b r ∧ Red c s ∧ Red d t := by
  cases l with | app l h =>
    cases l with | app l j =>
      cases l with | app l k =>
        cases l with | app _ m => exact ⟨m,k,j,h⟩

theorem noSeed (l : Below (U a b c d) A) : False := by
  have e := arEq l
  change 6 = 7 at e
  contradiction

theorem force (z : Pure t) (h : Tree x n u) (l : Red u t) : Beta x A := by
  induction z generalizing n u with
  | start =>
    obtain ⟨v,s,k⟩ := reveal h l .seed
    cases s with
    | leaf e => exact e.trans k.red.sound
    | horiz | vert => exact (noSeed k).elim
  | node a b c d l1 l2 _ _ =>
    obtain ⟨v,s,k⟩ := reveal h l (.node _ _ _ _)
    cases s with
    | leaf e => exact (e.trans k.red.sound).trans (Pure.node a b c d).eq
    | horiz _ _ cell2 _ _ => exact l2 cell2 (parts k).2.1
    | vert cell1 _ _ _ => exact l1 cell1 (parts k).1

theorem atA (h : Beta (pow x n) A) : Beta x A := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,s,t⟩ := cofinal Pure.wave r .refl .start
  exact force t (Tree.power x n) (l.trans s)

def Shift (x y : T B) (i j : Nat) : Prop :=
  ∀ r s : Nat, r+j = s+i → Beta (pow x r) (pow y s)

theorem addPow (h : Beta (pow x i) (pow y j)) (n : Nat) :
    Beta (pow x (i+n)) (pow y (j+n)) := by
  induction n with
  | zero => exact h
  | succ _ k => exact fcon k

theorem base (h : Beta (pow x i) (pow y j)) (e : i = 0 ∨ j = 0) :
    Shift x y i j := by
  intro r s w
  have a := addPow h (r-i)
  rwa [show i+(r-i)=r by omega,show j+(r-i)=s by omega] at a

theorem alwaysA (e : Beta x A) (n : Nat) : Beta (pow x n) A := by
  induction n with
  | zero => exact e
  | succ _ h => exact (fcon h).trans unfoldA.sound.symm

theorem bothA (h : Beta x A) (k : Beta y A) : Shift x y n m :=
  fun _ _ _ => (alwaysA h _).trans (alwaysA k _).symm

def Combine (x y : T B) : Prop :=
  ∀ (i j k l : Nat), Shift x y (i+2*k) (j+2*l) →
    Shift x y (i+4*k) (j+4*l) → Shift x y (i+1) (j+1)

theorem compare (g : Combine x y) (h : Tree x n t) (r : Tree y m v) (l : Red v t) :
    Shift x y n m := by
  induction h generalizing m v with
  | leaf e => exact base ((e.trans l.sound.symm).trans r.eq) (.inl rfl)
  | horiz k a b c d h1 h2 =>
    obtain ⟨_,s,p⟩ := reveal r l (.node _ _ _ _)
    cases s with
    | leaf e =>
      have z := Tree.eq (Tree.horiz k a b c d)
      exact base (z.symm.trans (e.trans p.red.sound).symm) (.inr rfl)
    | horiz j _ u _ v =>
      obtain ⟨_,i,_,l⟩ := parts p
      exact g _ _ k j (h1 u i) (h2 v l)
    | vert u v _ _ =>
      obtain ⟨i,j,_⟩ := parts p
      exact bothA (atA (b.eq.symm.trans (j.sound.symm.trans v.eq))) (force a u i)
  | vert a b c d h1 _ =>
    obtain ⟨_,s,p⟩ := reveal r l (.node _ _ _ _)
    cases s with
    | leaf e =>
      have z := Tree.eq (Tree.vert a b c d)
      exact base (z.symm.trans (e.trans p.red.sound).symm) (.inr rfl)
    | horiz _ u v _ _ =>
      obtain ⟨i,j,_⟩ := parts p
      exact bothA (atA (a.eq.symm.trans (i.sound.symm.trans u.eq))) (force b v j)
    | vert u _ _ _ =>
      intro i j e
      apply h1 u (parts p).1
      omega

theorem reduce (g : Combine x y) (h : Beta (pow x i) (pow y j)) : Shift x y i j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,s,t⟩ := cofinal Tree.wave l .refl (Tree.power x i)
  exact compare g t (Tree.power y j) (r.trans s)

def Offset (x y : T B) (i j k l : Nat) : Prop :=
  ∀ r s : Nat, r+j+k = s+i+l →
    Beta (pow x r) (pow x s) ∧ Beta (pow y r) (pow y s)

theorem composeShift {l : Nat} (h : Shift x y (i+2*k) (j+2*l))
    (d : Offset x y (i+2*k) (j+2*l) (i+4*k) (j+4*l)) :
    Shift x y (i+1) (j+1) := by
  intro r s e
  by_cases p : r+(j+2*l) ≥ i+2*k
  · exact (h r (r+(j+2*l)-(i+2*k)) (by omega)).trans (d _ s (by omega)).2
  · exact (d r (s+(i+2*k)-(j+2*l)) (by omega)).1.trans (h _ s (by omega))

theorem selfCombine (x : T B) : Combine x x := by
  intro i j k l h g
  apply composeShift h
  intro r s e
  suffices u : Beta (pow x r) (pow x s) from ⟨u,u⟩
  by_cases p : r+(j+2*l) ≥ i+2*k
  · exact (h r (r+(j+2*l)-(i+2*k)) (by omega)).trans
      (g s (r+(j+2*l)-(i+2*k)) (by omega)).symm
  · exact (g (r+(i+4*k)-(j+4*l)) r (by omega)).symm.trans
      (h (r+(i+4*k)-(j+4*l)) s (by omega))

theorem diff {l : Nat} (h : Shift x y i j) (g : Shift x y k l) : Offset x y i j k l := by
  have a := (h (i+l) (j+l) (by omega)).trans (g (j+k) (j+l) (by omega)).symm
  have b := (g (i+k) (i+l) (by omega)).symm.trans (h (i+k) (j+k) (by omega))
  intro r s e
  exact ⟨reduce (selfCombine _) a r s (by omega), reduce (selfCombine _) b r s (by omega)⟩

theorem cancelAll (h : Beta (pow x i) (pow y j)) : Shift x y i j :=
  reduce (fun _ _ _ _ t u => composeShift t (diff t u)) h

theorem injective (h : Beta (G x) (G y)) : Beta x y :=
  cancelAll (x:=x) (y:=y) (i:=2) (j:=2) h 0 0 rfl

def op : Closed := lam (G z)

theorem atOp (x : Closed) : Beta (op ·ₗ x) (G x) := by
  unfold op
  refine Beta.root.trans ?_
  simp only [G,F,K,U,cell,subQ,subA,z,sub,plug]
  exact .refl

theorem realInjective {x y : Closed} (h : Beta (op ·ₗ x) (op ·ₗ y)) : Beta x y :=
  injective ((atOp x).symm.trans (h.trans (atOp y)))

theorem realMixed {x y : Closed} (h : Fixed op x) (k : Fixed op y) : Fixed op (M x y) :=
  (atOp _).trans (mixed ((atOp x).symm.trans h) ((atOp y).symm.trans k))

#print axioms axes
#print axioms mixed
#print axioms noLambda
#print axioms reveal
#print axioms force
#print axioms reduce
#print axioms cancelAll
#print axioms realInjective
#print axioms realMixed

/- Does the mixer retain the pair in order, even on nonfixed inputs?
   Only the first two fields are needed. -/
inductive Read : T B → T B → T B → Prop
  | front {x y a b c d : T B} :
      Beta a x → Beta b y → Read x y (U a b c d)
  | across {x y a b c d : T B} :
      Pure a → Read y x b → Read x y (U a b c d)
  | along {x y a b c d : T B} :
      Read x y a → Pure b → Read x y (U a b c d)

theorem Read.init (x y : T B) : Read x y (C x y) := .front .refl .refl

theorem Read.turn (h : Read x y (U a b c d)) : Read x y (after a b c d) := by
  cases h with
  | front i j => exact .across .start (.front j i)
  | across i j => exact .across .start (.along j i)
  | along i j => exact .across .start (.across j i)

theorem Read.wave (h : Read x y t) : ∃ v, Red (dev t) v ∧ Read x y v := by
  induction h with
  | front a b =>
    exact ⟨_,outWave .refl .refl .refl .refl,
      (Read.front ((all _).sound.symm.trans a) ((all _).sound.symm.trans b)).turn⟩
  | across a _ l =>
    obtain ⟨_,j,u⟩ := a.wave
    obtain ⟨_,p,v⟩ := l
    exact ⟨_,outWave j p .refl .refl,(Read.across u v).turn⟩
  | along _ b l =>
    obtain ⟨_,j,u⟩ := l
    obtain ⟨_,p,v⟩ := b.wave
    exact ⟨_,outWave j p .refl .refl,(Read.along u v).turn⟩

theorem Read.opened (h : Read x y u) (e : End t) (l : Red u t) :
    ∃ v, Read x y v ∧ Below v t := by
  obtain ⟨p,a,b⟩ := factor l
  obtain ⟨i,r⟩ := count a
  clear a l
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    obtain ⟨a,c,d,f,w⟩ : ∃ a c d f, u = U a c d f := by
      cases h <;> exact ⟨_,_,_,_,rfl⟩
    subst u
    rcases Mixed.turn r b e with l | ⟨j,v,q⟩
    · exact ⟨_,h,l⟩
    · exact ih j v h.turn q

def Outside (x : T B) := ¬Beta x A
theorem Outside.move (h : Outside x) : Outside (F x) := fun k => h (atA (n:=1) k)

theorem Read.forcePure (g : Pure t) (h : Read x y u) (e : Outside x) (k : Outside y)
    (l : Red u t) : False := by
  induction g generalizing x y u with
  | start =>
    obtain ⟨_,s,b⟩ := h.opened .seed l
    cases s <;> exact noSeed b
  | node a _ _ _ h1 h2 _ _ =>
    obtain ⟨_,s,p⟩ := h.opened (.node _ _ _ _) l
    cases s with
    | front q _ => exact e (q.symm.trans ((parts p).1.sound.trans a.eq))
    | across _ q => exact h2 q k e (parts p).2.1
    | along q _ => exact h1 q e k (parts p).1

theorem Read.notA (h : Read x y u) (e : Outside x) (k : Outside y) : Outside u := by
  intro s
  obtain ⟨_,l,r⟩ := churchRosser.mp s
  obtain ⟨_,q,b⟩ := cofinal Pure.wave r .refl .start
  exact Read.forcePure b h e k (l.trans q)

variable {r s : T B}

theorem order (h : Read x y t) (e : Outside x) (k : Outside y)
    (m : Read r s u) (f : Outside r) (g : Outside s) (l : Red u t) :
    Beta x r ∧ Beta y s := by
  induction h generalizing r s u with
  | front a b =>
    obtain ⟨_,p,q⟩ := m.opened (.node _ _ _ _) l
    cases p with
    | front j w =>
      exact ⟨(a.symm.trans (parts q).1.sound.symm).trans j,
        (b.symm.trans (parts q).2.1.sound.symm).trans w⟩
    | across j _ => exact (e ((a.symm.trans (parts q).1.sound.symm).trans j.eq)).elim
    | along _ j => exact (k ((b.symm.trans (parts q).2.1.sound.symm).trans j.eq)).elim
  | across a _ l2 =>
    obtain ⟨_,p,q⟩ := m.opened (.node _ _ _ _) l
    cases p with
    | front j _ => exact (f ((j.symm.trans (parts q).1.sound).trans a.eq)).elim
    | across _ j => exact (l2 k e j g f (parts q).2.1).symm
    | along j _ => exact (Read.forcePure a j f g (parts q).1).elim
  | along _ b l1 =>
    obtain ⟨_,p,q⟩ := m.opened (.node _ _ _ _) l
    cases p with
    | front _ j => exact (g ((j.symm.trans (parts q).2.1.sound).trans b.eq)).elim
    | across _ j => exact (Read.forcePure b j g f (parts q).2.1).elim
    | along j _ => exact l1 e k j f g (parts q).1

theorem readBack (a : Read x y t) (b : Read r s v)
    (e : Outside x) (k : Outside y) (f : Outside r) (g : Outside s)
    (l : Beta t v) : Beta x r ∧ Beta y s := by
  obtain ⟨_,u,w⟩ := churchRosser.mp l
  obtain ⟨_,p,d⟩ := cofinal Read.wave u .refl a
  exact order d e k b f g (w.trans p)

theorem combine (e : Outside x) (k : Outside y) : Outside (M x y) :=
  (Read.init x (F y)).notA e k.move

theorem recover (e : Outside x) (k : Outside y) (f : Outside r) (g : Outside s)
    (l : Beta (M x y) (M r s)) : Beta x r ∧ Beta y s := by
  obtain ⟨p,j⟩ := readBack (Read.init x (F y)) (Read.init r (F s)) e k.move f g.move l
  exact ⟨p,injective (fcon j)⟩

#print axioms readBack
#print axioms combine
#print axioms recover

/- Does the other branch determine when a mixed pair is in the image? -/
inductive Row (x y : T B) : T B → Prop
  | intro (k : Nat) {a b c d : T B} : Beta a A → Beta b (pow x (2*k)) →
      Beta c A → Beta d (pow y (4*k)) → Row x y (U a b c d)

theorem Row.init (x y : T B) : Row x y (K x y) := .intro 0 .refl .refl .refl .refl

theorem Row.turn (h : Row x y (U a b c d)) : Row x y (after a b c d) := by
  cases h with
  | intro k i j l r =>
    apply Row.intro (k+1) .refl _ .refl _
    · rw [show 2*(k+1) = 2*k+2 by omega]
      exact (ccon j i).trans (flip _)
    · rw [show 4*(k+1) = 4*k+4 by omega]
      exact (ccon (gcon r) l).trans (flip _)

theorem Row.wave (h : Row x y t) : ∃ v, Red (dev t) v ∧ Row x y v := by
  cases h with
  | intro k i j l r =>
    exact ⟨_,outWave .refl .refl .refl .refl,
      (Row.intro k ((all _).sound.symm.trans i) ((all _).sound.symm.trans j)
        ((all _).sound.symm.trans l) ((all _).sound.symm.trans r)).turn⟩

theorem Row.opened (h : Row x y u) (e : End t) (l : Red u t) :
    ∃ v, Row x y v ∧ Below v t := by
  obtain ⟨p,a,b⟩ := factor l
  obtain ⟨i,r⟩ := count a
  clear a l
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    obtain ⟨a,c,d,f,w⟩ : ∃ a c d f, u = U a c d f := by
      cases h <;> exact ⟨_,_,_,_,rfl⟩
    subst u
    rcases Mixed.turn r b e with l | ⟨j,v,q⟩
    · exact ⟨_,h,l⟩
    · exact ih j v h.turn q

theorem rows (h : Beta (K x y) (K r s)) :
    ∃ i j, Beta (pow x (2*i)) (pow r (2*j)) ∧ Beta (pow y (4*i)) (pow s (4*j)) := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  obtain ⟨_,p,k⟩ := cofinal Row.wave a .refl (Row.init x y)
  cases k with
  | intro i _ l _ g =>
    obtain ⟨_,u,v⟩ := (Row.init r s).opened (.node _ _ _ _) (b.trans p)
    cases u with
    | intro j _ w _ n =>
      obtain ⟨_,q,_,d⟩ := parts v
      exact ⟨i,j,(l.symm.trans q.sound.symm).trans w,(g.symm.trans d.sound.symm).trans n⟩

theorem Read.even (h : Read x y t) (n : Nat) : Read x y (pow t (2*n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    exact .across .start (.across .start ih)

theorem oneLayer (e : Outside x) (k : Outside y) (h : Beta (C x y) (F t)) :
    Beta (G y) y := by
  obtain ⟨i,j,l,u⟩ := rows (x:=C y x) (y:=C (G y) x) (r:=t) (s:=t)
    (unfoldU.sound.symm.trans h)
  have d := addPow l (2*j)
  rw [show 2*i+2*j = 2*(i+j) by omega,show 2*j+2*j = 4*j by omega] at d
  rw [show 4*i = 2*(2*i) by omega] at u
  exact (readBack ((Read.init (G y) x).even (2*i)) ((Read.init y x).even (i+j))
    k.move.move e k e (u.trans d.symm)).1

theorem twoLayers (e : Outside x) (k : Outside y) (h : Beta (M x y) (G t)) :
    Beta (G x) x ∧ Beta (G y) y := by
  have a := oneLayer e k.move (t:=F t) h
  have b : Beta (C (F y) x) (F t) :=
    injective (fcon ((exchange x a).symm.trans h))
  exact ⟨oneLayer k.move e b,injective (fcon a)⟩

theorem mcon (h : Beta x r) (k : Beta y s) : Beta (M x y) (M r s) :=
  ccon h (fcon k)

theorem stay (g : Beta (G x) x) (b : Beta x y) : Beta (G y) y :=
  ((gcon b.symm).trans g).trans b

theorem allMixed : Beta (G (M x y)) (M x y) ↔ (Beta (G x) x ∧ Beta (G y) y) := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => mixed a b⟩
  by_cases e : Beta x A
  · have a := (mcon e (Beta.refl (m:=y))).trans (axes y).2
    exact ⟨stay anchor e.symm,injective (stay h a)⟩
  by_cases k : Beta y A
  · have b := (mcon (Beta.refl (m:=x)) k).trans (axes x).1
    exact ⟨injective (stay h b),stay anchor k.symm⟩
  exact twoLayers e k h.symm

theorem oneFixed (e : Outside x) (k : Outside y)
    (j : Beta (G y) y) :
    Beta (F (M x y)) (M x y) ↔ Beta x (F y) := by
  have ex : Beta (M x y) (F (C (F y) x)) := exchange x (fcon j)
  constructor
  · intro h
    have r : Beta (C x (F y)) (C (F y) x) := injective (fcon (h.trans ex))
    exact (readBack (Read.init x (F y)) (Read.init (F y) x) e k.move k.move e r).1
  · intro h
    exact (fcon (ccon h h.symm)).trans ex.symm

#print axioms rows
#print axioms oneLayer
#print axioms twoLayers
#print axioms allMixed
#print axioms oneFixed

/- Can a nonunit fixed point made by a fresh restart be a product?
   Keep an eight-argument restart distinct from both shorter operations. -/
def pad : {B : Type} → Nat → T B → T B
  | _, 0, u => u
  | _, n+1, u => lam (up1 (pad n u))

def hold (l g t : T B) := l ·ₗ l ·ₗ g ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ t
def send (l g : T B) := lam (diag (up1 g ·ₗ up1 g ·ₗ J) (start (up1 g) I)
    (hold (up1 l) (up1 g) z))
def launch (l : T B) := lam (pad 5 (send (up1 l) z))
def L : T B := lam (launch z)
def Z (t : T B) := hold L D t

theorem subPad (s : B → T E) (n : Nat) (t : T B) :
    sub s (pad n t) = pad n (sub s t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pad,up1,sub,BohmSeed.shift,ih]

theorem subSend (s : B → T E) (l g : T B) :
    sub s (send l g) = send (sub s l) (sub s g) := by
  simp only [send,diag,cell,hold,start,sub,up,up1,z,subI,subJ,BohmSeed.shift]

theorem ll : WeakHead.Head ((L : T B) ·ₗ L) (launch L) := by
  apply fire (b:=launch z)
  simp only [launch,subPad,subSend,z,up1,sub,plug,up,ren]

theorem lg : WeakHead.Head ((launch L : T B) ·ₗ D) (pad 5 (send L D)) := by
  unfold launch
  apply fire
  simp only [subPad,subSend,up1,z,sub,plug,cancel]

theorem goPad (n : Nat) (x : T B) : WeakHead.Head (pad (n+1) x ·ₗ I) (pad n x) := by
  rw [pad]
  apply fire
  exact cancel _ _

theorem runZ : WeakHead.Head (send L D ·ₗ x) (F (Z x)) := by
  unfold send
  apply fire
  simp only [diag,cell,hold,start,sub,up1,z,subI,subJ,plug,cancel]
  rfl

theorem noD3 {w : T (Option (Option (Option B)))} : ¬Below (lam (lam (lam w))) D := by
  intro h
  cases h with
  | lam p =>
    obtain ⟨_,e,r⟩ := absInv p
    cases lam.inj e
    obtain ⟨_,f,_⟩ := absInv r
    cases f

theorem launchSkip : Avoid (launch L ·ₗ D ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ t) := by
  intro u p h
  have e := arEq h
  change 7 = _ at e
  cases p with
  | abs => change 7 = 0 at e; contradiction
  | high _ h => omega
  | node => change 7 = 6 at e; contradiction
  | seed =>
    cases h with | app h _ =>
      cases h with | app h _ =>
        cases h with | app h _ =>
          cases h with | app h _ =>
            cases h with | app h _ =>
              cases h with | app h _ =>
                cases h with | app h _ => exact noD3 h

theorem padSkip : Avoid (pad 5 (send L D) ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ t) := by
  intro u p h
  have e := arEq h
  change 6 = _ at e
  cases p with
  | abs => change 6 = 0 at e; contradiction
  | high _ h => omega
  | seed => change 6 = 7 at e; contradiction
  | node =>
    cases h with | app h _ =>
      cases h with | app h _ =>
        cases h with | app h _ =>
          cases h with | app h _ =>
            cases h with | app h _ =>
              cases h with | app h _ => exact noD3 h

theorem zFirst : WeakHead.Head (Z t) (launch L ·ₗ D ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ t) :=
  .left (.left (.left (.left (.left (.left (.left ll))))))

theorem zSteps :
    Skip (launch L ·ₗ D ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ t) (F (Z t)) := by
  apply Skip.step launchSkip (.left (.left (.left (.left (.left (.left lg))))))
  apply Skip.step padSkip (.left (.left (.left (.left (.left (goPad 4 _))))))
  apply Skip.step (middle (n:=5) rfl (by decide) (by decide)) (.left (.left (.left (.left (goPad 3 _)))))
  apply Skip.step (middle (n:=4) rfl (by decide) (by decide)) (.left (.left (.left (goPad 2 _))))
  apply Skip.step (middle (n:=3) rfl (by decide) (by decide)) (.left (.left (goPad 1 _)))
  apply Skip.step (middle (n:=2) rfl (by decide) (by decide)) (.left (goPad 0 _))
  exact Skip.step (middle (n:=1) rfl (by decide) (by decide)) runZ .id

theorem zRed : Red (Z t) (F (Z t)) := (Path.step zFirst zSteps.path).red
theorem zFixed (t : Closed) : Fixed op (Z t) :=
  (atOp _).trans ((fcon zRed.sound.symm).trans zRed.sound.symm)

theorem devPad (n : Nat) (h : dev t = t) : dev (pad n t) = pad n t := by
  induction n with
  | zero => exact h
  | succ _ ih => rw [pad,dev,up1,devRen,ih]

theorem devLaunch : dev (launch (z : T (Option B))) = launch z := by
  rw [launch,dev]
  exact congrArg lam (devPad _ rfl)

theorem zWave : Red (dev (Z t)) (F (Z (dev t))) := by
  change Red (dev (L ·ₗ L) ·ₗ D ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ I ·ₗ dev t) _
  have l : dev ((L : T B) ·ₗ L) = launch L := by
    change sub (plug (dev L)) (dev (launch z)) = _
    have h : dev (L : T B) = L := congrArg lam devLaunch
    rw [h,devLaunch]
    simp only [launch,subPad,subSend,z,up1,sub,plug,up,ren]
  rw [l]
  exact zSteps.path.red

inductive Strand (x : T B) : T B → Prop
  | tag {t : T B} : Beta x t → Strand x (Z t)
  | across {a b c d : T B} : Pure a → Strand x b → Strand x (U a b c d)
  | along {a b c d : T B} : Strand x a → Pure b → Strand x (U a b c d)

theorem Strand.turn (h : Strand x (U a b c d)) : Strand x (after a b c d) := by
  cases h with
  | across i j => exact .across .start (.along j i)
  | along i j => exact .across .start (.across j i)

theorem Strand.wave (h : Strand x t) : ∃ v, Red (dev t) v ∧ Strand x v := by
  induction h with
  | tag e => exact ⟨_,zWave,.across .start (.tag (e.trans (all _).sound))⟩
  | across a _ l =>
    obtain ⟨_,j,u⟩ := a.wave
    obtain ⟨_,p,v⟩ := l
    exact ⟨_,outWave j p .refl .refl,(Strand.across u v).turn⟩
  | along _ b l =>
    obtain ⟨_,j,u⟩ := l
    obtain ⟨_,p,v⟩ := b.wave
    exact ⟨_,outWave j p .refl .refl,(Strand.along u v).turn⟩

theorem Strand.opened (h : Strand x u) (e : End t) (l : Red u t) :
    ∃ v, Strand x v ∧ Below v t := by
  obtain ⟨p,a,b⟩ := factor l
  obtain ⟨i,r⟩ := count a
  clear a l
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    cases h with
    | tag g =>
      cases r with
      | refl => exact ⟨_,.tag g,b⟩
      | step a r =>
        cases a.det zFirst
        obtain ⟨j,w,q⟩ := zSteps.tail r b e
        exact ih j (Nat.lt_succ_of_le w) (.across .start (.tag g)) q
    | across g k =>
      rcases Mixed.turn r b e with l | ⟨j,v,q⟩
      · exact ⟨_,.across g k,l⟩
      · exact ih j v (Strand.across g k).turn q
    | along g k =>
      rcases Mixed.turn r b e with l | ⟨j,v,q⟩
      · exact ⟨_,.along g k,l⟩
      · exact ih j v (Strand.along g k).turn q

theorem noShort (h : Below (Z x) (U a b c d)) : False := by
  have e := arEq h
  change 8 = 6 at e
  contradiction

theorem noTall (h : Below (U a b c d) (Z x)) : False := by
  have e := arEq h
  change 6 = 8 at e
  contradiction

theorem Strand.avoid (g : Pure t) (h : Strand x u) (l : Red u t) : False := by
  induction g generalizing u with
  | start =>
    obtain ⟨_,s,b⟩ := h.opened .seed l
    cases s with
    | tag =>
      have e := arEq b
      change 8 = 7 at e
      contradiction
    | across | along => exact noSeed b
  | node _ _ _ _ h1 h2 _ _ =>
    obtain ⟨_,s,p⟩ := h.opened (.node _ _ _ _) l
    cases s with
    | tag => exact noShort p
    | across _ q => exact h2 q (parts p).2.1
    | along q _ => exact h1 q (parts p).1

theorem zNotA (x : T B) : Outside (Z x) := by
  intro s
  obtain ⟨_,l,r⟩ := churchRosser.mp s
  obtain ⟨_,q,b⟩ := cofinal Pure.wave r .refl .start
  exact Strand.avoid b (.tag .refl) (l.trans q)

theorem terminal (h : Below (Z x) (Z y)) : Red x y := by
  cases h with | app _ r => exact r

theorem Strand.pull (h : Strand x t) (m : Strand y u) (l : Red u t) : Beta x y := by
  induction h generalizing u with
  | tag a =>
    obtain ⟨_,s,p⟩ := m.opened (.high _ rfl) l
    cases s with
    | tag b => exact (a.trans (terminal p).sound.symm).trans b.symm
    | across | along => exact (noTall p).elim
  | across a _ l2 =>
    obtain ⟨_,s,p⟩ := m.opened (.node _ _ _ _) l
    cases s with
    | tag => exact (noShort p).elim
    | across _ j => exact l2 j (parts p).2.1
    | along j _ => exact (Strand.avoid a j (parts p).1).elim
  | along _ b l1 =>
    obtain ⟨_,s,p⟩ := m.opened (.node _ _ _ _) l
    cases s with
    | tag => exact (noShort p).elim
    | across _ j => exact (Strand.avoid b j (parts p).2.1).elim
    | along j _ => exact l1 j (parts p).1

theorem zInj (l : Beta (Z x) (Z y)) : Beta x y := by
  obtain ⟨_,a,b⟩ := churchRosser.mp l
  obtain ⟨_,p,d⟩ := cofinal Strand.wave a .refl (Strand.tag (x:=x) .refl)
  exact d.pull (.tag .refl) (b.trans p)

theorem Strand.disjoint (h : Strand x t) (m : Read r s u)
    (f : Outside r) (g : Outside s) (l : Red u t) : False := by
  induction h generalizing u r s with
  | tag =>
    obtain ⟨_,q,p⟩ := m.opened (.high _ rfl) l
    cases q <;> exact noTall p
  | across a _ l2 =>
    obtain ⟨_,q,p⟩ := m.opened (.node _ _ _ _) l
    cases q with
    | front j _ => exact f ((j.symm.trans (parts p).1.sound).trans a.eq)
    | across _ j => exact l2 j g f (parts p).2.1
    | along j _ => exact Read.forcePure a j f g (parts p).1
  | along _ b l1 =>
    obtain ⟨_,q,p⟩ := m.opened (.node _ _ _ _) l
    cases q with
    | front _ j => exact g ((j.symm.trans (parts p).2.1.sound).trans b.eq)
    | across _ j => exact Read.forcePure b j g f (parts p).2.1
    | along j _ => exact l1 j f g (parts p).1

theorem atom (e : Outside r) (k : Outside s) : ¬Beta (Z x) (M r s) := by
  intro l
  obtain ⟨_,a,b⟩ := churchRosser.mp l
  obtain ⟨_,p,d⟩ := cofinal Strand.wave a .refl (Strand.tag (x:=x) .refl)
  exact d.disjoint (Read.init _ _) e k.move (b.trans p)

#print axioms zFixed
#print axioms zNotA
#print axioms zInj
#print axioms atom

/- If we keep one closed label throughout, is repeated mixing alone enough? -/
def copies : Nat → Closed
  | 0 => Z A
  | n+1 => M (copies n) (copies n)

theorem copiesOK (i : Nat) : Fixed op (copies i) ∧ Outside (copies i) := by
  induction i with
  | zero => exact ⟨zFixed _,zNotA _⟩
  | succ i ih => exact ⟨realMixed ih.1 ih.1, combine ih.2 ih.2⟩

theorem distinguish (i j : Nat) (h : Beta (copies i) (copies j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (atom (x:=A) (copiesOK j).2 (copiesOK j).2 h).elim
  | succ i ih =>
    cases j with
    | zero => exact (atom (x:=A) (copiesOK i).2 (copiesOK i).2 h.symm).elim
    | succ j =>
      have a := (copiesOK i).2
      have b := (copiesOK j).2
      exact congrArg Nat.succ (ih _ (recover a a b b h).1)

theorem many : Infinite op := ⟨copies,fun i => (copiesOK i).1,distinguish⟩

#print axioms many
end FrontierResearch.Mixed


/- Can every surviving mixed field really inherit both colours?
   Test independently of the operator example. -/
namespace FrontierResearch.Covers
open T Relevant Recurrence
set_option autoImplicit false
variable {A B : Type} {a b c d e m n : T A}
  {P : Bool → T Bool → Prop} {r : Bool → A} {s : Bool → B}
  {X : Bool → T Bool} {Q : T Bool}
def lift (r : Bool → A) (i : Bool) : Option A := some (r i)
def Only (x : Bool) (t : T Bool) := ∀ i, Uses i t ↔ i = x
def Full (t : T Bool) := ∀ i, Uses i t
def Plain (r : Bool → A) (x : A) := ∀ i, r i ≠ x
def Z (q : T Bool) := ∀ t, ¬ Red q (lam t)
def Cone (X : Bool → T Bool) (i : Bool) (t : T Bool) := Red (X i) t

theorem renId (a : T A) : ren id a = a := by
  induction a with
  | var => rfl
  | app _ _ l k => rw [ren,l,k]
  | @lam A _ ih => rw [ren, show Option.map (id : A → A) = id from by funext x; cases x <;> rfl,ih]

theorem subId (a : T A) : sub var a = a := by
  induction a with
  | var => rfl
  | app _ _ l k => rw [sub,l,k]
  | @lam A _ ih => rw [sub, show up (var : A → T A) = var from by funext x; cases x <;> rfl,ih]

-- Outside the marked regions only ordinary variables are permitted.
inductive Cover (P : Bool → T Bool → Prop) :
    {A : Type} → (Bool → A) → T A → T A → Prop where
  | reg {A : Type} {r : Bool → A} {x : A} :
      Plain r x → Cover P r (var x) (var x)
  | mark {A : Type} {r : Bool → A} {i : Bool} {t : T Bool} :
      P i t → Cover P r (var (r i)) (ren r t)
  | ap {A : Type} {r : Bool → A} {a b c d : T A} :
      Cover P r a b → Cover P r c d → Cover P r (app a c) (app b d)
  | abs {A : Type} {r : Bool → A} {a b : T (Option A)} :
      Cover P (lift r) a b → Cover P r (lam a) (lam b)

theorem Cover.rename (h : Cover P r a b) {f : A → B} (l : ∀ i, f (r i) = s i)
    (u : ∀ x, Plain r x → Plain s (f x)) :
    Cover P s (ren f a) (ren f b) := by
  induction h generalizing B with
  | reg k => exact .reg (u _ k)
  | mark p =>
    rw [ren,renRen,funext l,l]
    exact .mark p
  | ap _ _ ih jh => exact .ap (ih l u) (jh l u)
  | abs _ ih =>
    apply Cover.abs
    apply ih (f := Option.map f) (s := lift s) (fun i => congrArg some (l i))
    rintro (_|x) k i g
    · contradiction
    · exact u x (fun j e => k j (congrArg some e)) i (Option.some.inj g)

theorem Cover.subst (h : Cover P r a b) {f g : A → T B}
    (l : ∀ i, f (r i) = var (s i)) (k : ∀ i, g (r i) = var (s i))
    (u : ∀ x, Plain r x → Cover P s (f x) (g x)) :
    Cover P s (sub f a) (sub g b) := by
  induction h generalizing B with
  | reg v => exact u _ v
  | @mark _ _ i t p =>
    rw [sub,l,subRen,funext k]
    have w : sub (fun x => var (s x)) t = ren s t := by
      have h := renSub t var s
      rw [subId] at h
      exact h.symm
    rw [w]
    exact .mark p
  | ap _ _ ih jh => exact .ap (ih l k u) (jh l k u)
  | abs _ ih =>
    apply Cover.abs
    apply ih (fun i => congrArg (ren some) (l i)) (fun i => congrArg (ren some) (k i))
    rintro (_|x) v
    · exact .reg (fun _ e => nomatch e)
    · exact (u x (fun j e => v j (congrArg some e))).rename (fun _ => rfl)
        (fun _ z i e => z i (Option.some.inj e))

theorem initial (X : Bool → T Bool) (t : T Bool) :
    Cover (Cone X) id t (sub X t) := by
  suffices ∀ {B : Type} (w : T B) (r : Bool → B) (g : B → T B),
      (∀ x, Cover (Cone X) r (var x) (g x)) → Cover (Cone X) r w (sub g w) by
    apply this
    intro x
    have h : Cover (Cone X) id (var x) (ren id (X x)) := .mark (i := x) .refl
    rwa [renId] at h
  intro B w
  induction w with
  | var => exact fun _ _ v => v _
  | app _ _ l k => exact fun _ _ v => .ap (l _ _ v) (k _ _ v)
  | lam _ ih =>
    intro r g k
    apply Cover.abs
    apply ih
    rintro (_|x)
    · exact .reg (fun _ e => nomatch e)
    · exact (k x).rename (fun _ => rfl) (fun _ z i e => z i (Option.some.inj e))

theorem Cover.binder (z : ∀ i, Z (X i)) {v : T (Option A)}
    (h : Cover (Cone X) r a (lam v)) :
    ∃ u, a = lam u ∧ Cover (Cone X) (lift r) u v := by
  generalize e : lam v = w at h
  cases h with
  | reg | ap => contradiction
  | abs k => cases e; exact ⟨_,rfl,k⟩
  | @mark _ _ i t q =>
    cases t with
    | var | app => contradiction
    | lam a => exact (z i a q).elim

theorem Cover.step (z : ∀ i, Z (X i)) (h : Cover (Cone X) r a b) (p : Par b c) :
    ∃ m, Par a m ∧ Cover (Cone X) r m c := by
  induction h with
  | reg k => cases p; exact ⟨_,.var _,.reg k⟩
  | mark q =>
    obtain ⟨_,v,rfl⟩ := unrenameStep _ p
    exact ⟨_,.var _,.mark (Red.trans q (.step v .refl))⟩
  | abs _ ih =>
    cases p with
    | lam u =>
      obtain ⟨_,l,k⟩ := ih u
      exact ⟨_,.lam l,.abs k⟩
  | ap x _ ih jh =>
    cases p with
    | app u v =>
      obtain ⟨_,l,k⟩ := ih u
      obtain ⟨_,t,w⟩ := jh v
      exact ⟨_,.app l t,.ap k w⟩
    | root u v =>
      obtain ⟨_,rfl,_⟩ := x.binder z
      obtain ⟨_,l,k⟩ := ih (.lam u)
      obtain ⟨_,rfl,d⟩ := k.binder z
      obtain ⟨_,t,w⟩ := jh v
      cases l with
      | lam l =>
        refine ⟨_,.root l t,d.subst (fun _ => rfl) (fun _ => rfl) ?_⟩
        rintro (_|x) y
        · exact w
        · exact .reg (fun i e => y i (congrArg some e))

theorem project (z : ∀ i, Z (X i)) {t w : T Bool} (p : Red (sub X t) w) :
    ∃ u, Red t u ∧ Cover (Cone X) id u w := by
  generalize e : sub X t = b at p
  have h := initial X t
  rw [e] at h
  clear e
  induction p generalizing t with
  | refl => exact ⟨_,.refl,h⟩
  | step l _ ih =>
    obtain ⟨_,k,u⟩ := h.step z l
    obtain ⟨_,d,v⟩ := ih u
    exact ⟨_,.step k d,v⟩

-- Remove outer binders from the left cover of a right field.
theorem restrict (h : Cover P r a b)
    {f : B → A} (inj : ∀ x y, f x = f y → x = y)
    (l : ∀ i, f (s i) = r i) {u : T B} (v : b = ren f u) :
    ∃ t, a = ren f t ∧ Cover P s t u := by
  induction h generalizing B with
  | reg k =>
    cases u with
    | app | lam => contradiction
    | var x =>
      cases v
      exact ⟨var x,rfl,.reg (fun i e => k i ((l i).symm.trans (congrArg f e)))⟩
  | @mark A r i t p =>
    have j : ∀ {A B : Type} (g : B → A) (t u : T B),
        (∀ x y, g x = g y → x = y) → ren g t = ren g u → t = u := by
      intro A B g t
      induction t generalizing A with
      | var x =>
        rintro (_|_|_) m d <;> try contradiction
        exact congrArg var (m _ _ (T.var.inj d))
      | app a b ih jh =>
        rintro (_|_|_) m d <;> try contradiction
        obtain ⟨e,h⟩ := T.app.inj d
        rw [ih g _ m e,jh g _ m h]
      | lam a ih =>
        rintro (_|_|_) m d <;> try contradiction
        refine congrArg lam (ih (Option.map g) _ ?_ (T.lam.inj d))
        rintro (_|x) (_|y) d <;> try contradiction
        · rfl
        · exact congrArg some (m x y (Option.some.inj d))
    have d : ren f (ren s t) = ren f u := by rw [renRen,funext l,v]
    rw [← j f _ _ inj d]
    exact ⟨var (s i),by rw [ren,l],.mark p⟩
  | ap _ _ ih jh =>
    cases u with
    | lam | var => contradiction
    | app =>
      obtain ⟨e,h⟩ := T.app.inj v
      obtain ⟨_,rfl,q⟩ := ih inj l e
      obtain ⟨_,rfl,k⟩ := jh inj l h
      exact ⟨_,rfl,.ap q k⟩
  | abs _ ih =>
    cases u with
    | app | var => contradiction
    | lam =>
      have k : ∀ x y, Option.map f x = Option.map f y → x = y := by
        rintro (_|x) (_|y) d <;> try contradiction
        · rfl
        · exact congrArg some (inj x y (Option.some.inj d))
      obtain ⟨_,rfl,w⟩ := ih (s := lift s) k (fun i => congrArg some (l i)) (T.lam.inj v)
      exact ⟨_,rfl,.abs w⟩

theorem restore (h : Cover (Cone X) r a b) {g : A → T A}
    (l : ∀ i, g (r i) = ren r (X i)) (k : ∀ x, Plain r x → g x = var x) :
    Red (sub g a) b := by
  induction h with
  | reg p => rw [sub,k _ p]; exact .refl
  | mark p => rw [sub,l]; exact Red.map (fun u => u.rename _) p
  | ap _ _ ih jh => exact .app (ih l k) (jh l k)
  | @abs A r _ _ _ ih =>
    apply Red.lam
    refine ih (g := up g) ?_ ?_
    · intro i
      simp only [lift,up,l,renRen]
      rfl
    · rintro (_|x) v
      · rfl
      · rw [up,k x (fun j e => v j (congrArg some e))]
        rfl

theorem restoreTop {a b : T Bool} (h : Cover (Cone X) id a b) :
    Red (sub X a) b :=
  restore h (fun i => (renId (X i)).symm) (fun x u => (u x rfl).elim)

theorem useRen {x : A} {t : T A} {f : A → B} (inj : ∀ i j, f i = f j → i = j)
    (h : Uses (f x) (ren f t)) : Uses x t := by
  induction t generalizing B with
  | var => exact inj _ _ h
  | app _ _ ih jh => exact Or.imp (fun u => ih inj u) (fun u => jh inj u) h
  | lam _ ih =>
    apply ih (x := some x) (f := Option.map f) _ h
    rintro (_|i) (_|j) d <;> try contradiction
    · rfl
    · exact congrArg some (inj i j (Option.some.inj d))

theorem pair (q : ∀ i t, P i t → Full t) (h : Cover P r a b) (i j : Bool) :
    Uses (r i) b → Uses (r j) b := by
  induction h with
  | reg k => exact fun h => (k i h).elim
  | mark k => exact fun _ => (q _ _ k j).rename _
  | ap _ _ ih jh => exact Or.imp ih jh
  | abs _ ih => exact ih

theorem Cover.origin (o : ∀ i t, P i t → Only i t) (h : Cover P r a b)
    (inj : ∀ x y, r x = r y → x = y) (i : Bool) : Uses (r i) b → Uses (r i) a := by
  induction h with
  | reg => exact id
  | mark k =>
    intro d
    exact congrArg _ ((o _ _ k i).mp (useRen inj d))
  | ap _ _ ih jh => exact Or.imp (ih inj) (jh inj)
  | abs _ ih => exact ih (fun x y e => inj x y (Option.some.inj e))

def Field (X : Bool → T Bool) (Q : T Bool) (_ : Bool) (t : T Bool) :=
  Full t ∧ ∃ v, Red Q v ∧ Cover (Cone X) id t v ∧ Red (sub X t) v

theorem separate (o : ∀ i t, Cone X i t → Only i t)
    (q : ∀ t, Red Q t → Full t) (inj : ∀ i j, r i = r j → i = j)
    (h : Cover (Cone (fun _ => Q)) r a b)
    (x : Cover (Cone X) r c b) :
    Cover (Field X Q) r a c := by
  have forbid : ∀ {A : Type} {r : Bool → A} {a b c : T A},
      (∀ i j, r i = r j → i = j) → Cover (Cone (fun _ => Q)) r a b →
      Cover (Cone X) r c b → ∀ i t, Cone X i t → b = ren r t → False := by
    intro A r a b c inj right _ i t p e
    rw [e] at right
    have k := pair (fun _ t u => q t u) right i (!i) (((o _ _ p i).mpr rfl).rename r)
    have f := (o _ _ p (!i)).mp (useRen inj k)
    cases i <;> contradiction
  induction h with
  | @mark A r i t p =>
    obtain ⟨d,rfl,v⟩ := restrict x (s := id) inj (fun i => rfl) rfl
    exact .mark (i := i) ⟨fun j => v.origin o (fun _ _ k => k) j (q t p j),
      t,p,v,restoreTop v⟩
  | @reg A r x0 k =>
    have bad := forbid inj (.reg k) x
    generalize e : var x0 = u at x
    cases x with
    | reg => cases e; exact .reg k
    | mark v => exact (bad _ _ v e).elim
    | ap | abs => contradiction
  | @ap A r a b d e l k ih jh =>
    have bad := forbid inj (.ap l k) x
    generalize w : app b e = u at x
    cases x with
    | reg | abs => contradiction
    | mark v => exact (bad _ _ v w).elim
    | ap m n => cases w; exact .ap (ih inj m) (jh inj n)
  | @abs A r a b l ih =>
    have bad := forbid inj (.abs l) x
    generalize w : lam b = u at x
    cases x with
    | reg | ap => contradiction
    | mark v => exact (bad _ _ v w).elim
    | abs m =>
      cases w
      exact .abs (ih (fun i j e => inj i j (Option.some.inj e)) m)

-- M and W are open templates. The right template uses the same
-- mixed filling at every free variable. Keep both literal paths.
theorem twoCovers {M W : T Bool}
    (z : ∀ i, Z (X i)) (o : ∀ i t, Red (X i) t → Only i t)
    (qz : Z Q) (q : ∀ t, Red Q t → Full t)
    (eq : Beta (sub X M) (sub (fun _ => Q) W)) :
    ∃ m w, Red M m ∧ Red W w ∧ Cover (Field X Q) id w m := by
  obtain ⟨_,l,k⟩ := churchRosser.mp eq
  obtain ⟨m,d,f⟩ := project z l
  obtain ⟨w,e,g⟩ := project (X := fun _ => Q) (fun _ => qz) k
  exact ⟨m,w,d,e,separate o q (fun _ _ e => e) g f⟩

#print axioms project
#print axioms separate
#print axioms twoCovers
end FrontierResearch.Covers
""")
