# Guard.lean

Historical Lean input for related/parent-passive. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Stages
import FrontierResearch.OpenLabels.Fill
import FrontierResearch.OpenLabels.Parts

/- Mixed case in the passive switch. Can a late observation of a term
   whose operator is a zero meet the earlier application E r, when E and
   r K have prescribed normal forms? Change the whole argument,
   including to a nonzero, at that very application. -/
namespace FrontierResearch.Passive
open T Factor BohmSeed Bohm Recurrence WeakHead OpenLabels.Wait OpenLabels.Fill
open Injective (box boxCongr subBox project)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {w h x y p q b e k t : Closed}

theorem zBeta (d : Beta t w) (z : Zero w) : Zero t := by
  intro b r
  obtain ⟨_,s,v⟩ := churchRosser.mp (r.sound.symm.trans d)
  obtain ⟨_,rfl,_⟩ := Shorten.binder s
  exact z _ v

theorem toNormal (d : Beta t w) (n : normal w = true) : Red t w := by
  obtain ⟨_,s,v⟩ := churchRosser.mp d
  rwa [Rigid.eq (normalRigid n) v] at s

theorem plainClosed {ρ : A → Option Closed} (w : Closed) :
    Fills ρ (closedIn w) (closedIn w) :=
  plain w Empty.elim (fun x => nomatch x)

theorem clean {ρ : A → Option Closed} {m n : T A}
    (f : Fills ρ m n) (a : normal n = true) : m = n := by
  induction f with
  | v => rfl
  | atZero _ z r =>
    rw [closedIn,normalRen] at a
    exact (OpenLabels.Parts.nonnormal (fun b h => z b (r.trans h)) a).elim
  | ap _ _ l r =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
    rw [l (Bool.and_eq_true_iff.mp u).2,r v]
  | abs _ ih => rw [ih a]

def put (x : Closed) (m : T Unit) := sub (fun _ => x) m
theorem move {m n : T Unit} (r : Red m n) (x : Closed) : Red (put x m) (put x n) :=
  r.map (f := sub (fun _ => x)) (fun v => v.subst (fun _ => .refl _))

theorem nf {ρ : Unit → Option Closed} {m : T Unit}
    (f : Fills ρ m (closedIn t)) (r : Red t w) (a : normal w = true) (x : Closed) :
    Beta (put x m) w := by
  obtain ⟨_,d,c⟩ := pull f (Generator.renameRed r Empty.elim)
  rw [clean c (by rw [normalRen,a])] at d
  have g := move d x
  change Red (put x m) (put x (closedIn w)) at g
  rw [put,put,closedSub,closedSelf] at g
  exact g.sound

theorem mixed (z : Zero w) (r : Red (h ·ₗ (w ·ₗ x)) (p ·ₗ q))
    (l : Red p e) (n : normal e = true) (a : Beta (q ·ₗ K) I)
    (y : Closed) :
    ∃ b, Beta (b ·ₗ K) I ∧ Beta (h ·ₗ y) (e ·ₗ b) := by
  let ρ : Unit → Option Closed := fun _ => some (w ·ₗ x)
  have f : Fills ρ (closedIn h ·ₗ var ()) (closedIn (h ·ₗ (w ·ₗ x))) :=
    .ap (plainClosed _) (.atZero rfl (slotZero z _) .refl)
  obtain ⟨u,d,c⟩ := pull f (Generator.renameRed r Empty.elim)
  change Fills ρ u (closedIn p ·ₗ closedIn q) at c
  generalize j : (closedIn p ·ₗ closedIn q : T Unit) = k at c
  cases c with
  | @atZero _ _ _ m b v _ t =>
    have g : some (w ·ₗ x) = some m := v
    cases Option.some.inj g
    obtain ⟨l₁,r₁,rfl,hl,hr⟩ := finalArg z t
    have d₁ := congrArg (put y) j
    simp only [put,sub,closedSub,closedSelf] at d₁
    cases app.inj d₁
    subst l₁
    exact (OpenLabels.Parts.nonnormal (fun b u => z b ((hl.trans l).trans u)) n).elim
  | @ap _ _ m p₁ b₁ q₁ v w =>
    cases j
    have k₁ := nf v l n y
    have k₂ : Fills ρ (b₁ ·ₗ closedIn K) (closedIn (q ·ₗ K)) := .ap w (plainClosed _)
    have k₃ := nf k₂ (toNormal a rfl) rfl y
    have k₄ := move d y
    simp only [put,sub,closedSub,closedSelf] at k₁ k₃ k₄
    exact ⟨_,k₃,k₄.sound.trans (.app k₁ .refl)⟩
  | _ => cases j

/- Use a normal code for each of the two unrelated programs.
   In particular the wait is not present as a raw subterm of the head. -/
def loadCode (h : Closed) (a : T A) :=
  a ·ₗ K ·ₗ dataTerm (compile h) ·ₗ J ·ₗ S ·ₗ K ·ₗ I

def firstData (a : T A) := Injective.fst (Injective.snd a)
def lastData (a : T A) := Injective.snd (Injective.snd a)
def packet (q x : T A) := box I (box q x)
def advance : T A :=
  lam (packet (firstData (var none)) (firstData (var none) ·ₗ lastData (var none)))
def nxt (a : T A) := a ·ₗ K ·ₗ advance ·ₗ a
def seed (n a : T A) := a ·ₗ K ·ₗ n ·ₗ n ·ₗ a
def tail (h w : Closed) (n a : T A) :=
  loadCode h a ·ₗ (loadCode w a ·ₗ seed n (nxt a))
def half (h w : Closed) (n : T A) := lam (tail h w (ren some n) (var none))
def block (h w : Closed) : Closed := lam (half h w (var none))
def saved (h w : Closed) := half h w (block h w)
def call (h w a : Closed) := seed (block h w) a
def late (h w a : Closed) := tail h w (block h w) a
def Clean (a : Closed) := Path (a ·ₗ K) I
def entry (h w q x : Closed) := call h w (packet q x)

variable {a a' n u f : Closed} {X Y : T A}

theorem loadAt (d : Beta (a ·ₗ K) I) (h : Closed) :
    Beta (loadCode h a) h := by
  have b : Beta (a ·ₗ K ·ₗ dataTerm (compile h)) (dataTerm (compile h)) :=
    (Beta.app d .refl).trans .root
  exact (Beta.app (Beta.app (Beta.app (Beta.app b .refl) .refl) .refl) .refl).trans
    ((decode _).trans (compileSound h))

theorem subTail {B : Type} (s : A → T B) (h w : Closed) (n a : T A) :
    sub s (tail h w n a) = tail h w (sub s n) (sub s a) := by
  simp only [tail,loadCode,seed,nxt,sub,dataTerm,subFold,up]
  rfl

theorem subHalf {B : Type} (s : A → T B) (h w : Closed) (n : T A) :
    sub s (half h w n) = half h w (sub s n) := by
  rw [half,sub,subTail,shift]; rfl

theorem rawNormal (h w : Closed) : normal (block h w) = true := by
  simp only [block,half,tail,seed,loadCode,nxt,dataTerm,ren,normal,absHead,foldNormal]
  rfl

theorem savedNormal (h w : Closed) : normal (saved h w) = true := by
  have t := rawNormal h w
  simp only [saved,half,tail,seed,loadCode,nxt,dataTerm,normal,absHead,foldNormal,normalRen,t]
  rfl

theorem fireHalf (h w : Closed) :
    WeakHead.Head (block h w ·ₗ block h w) (saved h w) :=
  Stages.fire (by rw [subHalf]; rfl)

theorem fireLast (h w a : Closed) : WeakHead.Head (saved h w ·ₗ a) (late h w a) :=
  Stages.fire (by rw [subTail,cancel]; rfl)

theorem earlier (c : Clean a) (h w : Closed) :
    Path (a ·ₗ K ·ₗ block h w ·ₗ block h w) (saved h w) :=
  (Stages.left (Stages.left c _) _).trans
    (.step (.left .root) (.step (fireHalf _ _) .refl))

theorem begins (c : Clean a) (h w : Closed) : Path (call h w a) (late h w a) :=
  (Stages.left (earlier c h w) a).trans (.step (fireLast _ _ _) .refl)

theorem fixedStep (d : Beta (a ·ₗ K) I) (h w : Closed) :
    Beta (saved h w ·ₗ a) (h ·ₗ (w ·ₗ call h w (nxt a))) :=
  (fireLast h w a).par.sound.trans (.app (loadAt d _) (.app (loadAt d _) .refl))

theorem guardBox (x : Closed) : Clean (box I x) := by
  have r : WeakHead.Head (box I x ·ₗ K) (K ·ₗ I ·ₗ x) :=
    Stages.fire (by rw [sub,sub,cancel,cancel]; rfl)
  exact .step r (.step (.left .root) (.step .root .refl))

theorem advanceAt (a : Closed) :
    WeakHead.Head (advance ·ₗ a) (packet (firstData a) (firstData a ·ₗ lastData a)) :=
  Stages.fire (by simp only [packet,subBox,firstData,lastData,Injective.fst,Injective.snd,sub]; rfl)

theorem advancePath (c : Clean a) :
    Path (nxt a) (packet (firstData a) (firstData a ·ₗ lastData a)) :=
  (Stages.left (Stages.left c _) _).trans
    (.step (.left .root) (.step (advanceAt _) .refl))

theorem nextClean (c : Clean a) : Clean (nxt a) :=
  (Stages.left (advancePath c) _).trans (guardBox _)

theorem progress (c : Clean a) (h w : Closed) :
    Beta (call h w a) (h ·ₗ (w ·ₗ call h w (nxt a))) :=
  (Beta.app (earlier c h w).red.sound .refl).trans (fixedStep c.red.sound _ _)

def Early (h w a x : Closed) :=
  ∃ p b, x = p ·ₗ b ∧ Red p (saved h w) ∧ Red a b

theorem tracePath {n : Nat} (e : Stages.Trace n x y) : Path x y := by
  induction e with
  | refl => exact .refl
  | step a _ ih => exact .step a ih

theorem splitCall (c : Clean a) (d : Red (call h w a) x) :
    Early h w a x ∨ Red (late h w a) x := by
  obtain ⟨_,r,s⟩ := factor d
  obtain ⟨_,f⟩ := Stages.count r
  rcases Stages.cut (earlier c h w) f with ⟨p,rfl,_,pl⟩ | ⟨_,_,u⟩
  · cases s with
    | app t v =>
      obtain ⟨_,l,r⟩ := t.red.confluent pl.red
      rw [Rigid.eq (normalRigid (savedNormal h w)) r] at l
      exact .inl ⟨_,_,rfl,l,v⟩
  · have g := (tracePath u).red.trans s.red
    rw [subTail,cancel] at g
    exact .inr g

def Gap (h w : Closed) := ∃ y, ∀ z, ¬ Beta (h ·ₗ y) (h ·ₗ (w ·ₗ z))
def Strict (h w : Closed) :=
  ∀ {l r u v a b x : Closed}, Beta l h → Beta r h → Beta u w → Beta v w →
    Red (l ·ₗ (u ·ₗ a)) x → Red (r ·ₗ (v ·ₗ b)) x →
    ∃ t, nodes t < nodes x ∧ Red a t ∧ Red b t

theorem different (z : Zero w) (g : Gap h w) (c : Clean a) (c' : Clean b)
    (l : Red (late h w a) x) (r : Early h w b x) : False := by
  obtain ⟨p,d,rfl,o,r⟩ := r
  obtain ⟨y,g⟩ := g
  have b₀ : Beta (d ·ₗ K) I := (Beta.app r.sound.symm .refl).trans (by
    exact c'.red.sound)
  obtain ⟨u,i,e⟩ := mixed (zBeta (loadAt c.red.sound _) z) l o (savedNormal _ _) b₀ y
  exact g _ (((Beta.app (loadAt c.red.sound _) .refl).symm.trans e).trans (fixedStep i _ _))

theorem desc (z : Zero w) (g : Gap h w) (s : Strict h w)
    (c : Clean a) (d : Clean b)
    (l : Red (call h w a) x) (r : Red (call h w b) x) :
    Beta a b ∨ ∃ t, nodes t < nodes x ∧ Red (call h w (nxt a)) t ∧
             Red (call h w (nxt b)) t := by
  rcases splitCall c l with l | l <;> rcases splitCall d r with r | r
  · obtain ⟨_,u,rfl,_,a⟩ := l
    obtain ⟨_,v,e,_,b⟩ := r
    rw [(app.inj e).2] at a
    exact .inl (a.sound.trans b.sound.symm)
  · exact (different z g d c r l).elim
  · exact (different z g c d l r).elim
  · exact .inr (s (loadAt c.red.sound _) (loadAt d.red.sound _)
      (loadAt c.red.sound _) (loadAt d.red.sound _) l r)

def row (q x : Closed) (n : Nat) := packet q (Injective.it q n x)
def AtRow (q x a : Closed) (n : Nat) := Clean a ∧ Beta a (row q x n)

theorem atStart (q x : Closed) : AtRow q x (packet q x) 0 :=
  ⟨guardBox _,.refl⟩

theorem atNext {i : Nat} (s : AtRow q x a i) : AtRow q x (nxt a) (i+1) := by
  have t := (Beta.app s.2 (Beta.refl (m := const I))).trans
    (Injective.sndBox _ _)
  have f : Beta (firstData a) q :=
    (Beta.app t .refl).trans (Injective.fstBox _ _)
  have u : Beta (lastData a) (Injective.it q i x) :=
    (Beta.app t .refl).trans (Injective.sndBox _ _)
  exact ⟨nextClean s.1, (advancePath s.1).red.sound.trans
    (boxCongr .refl (boxCongr f (.app f u)))⟩

def Meets (q x f y : Closed) :=
  Beta q f ∧ ∃ n, Beta (Injective.it q n x) (Injective.it f n y)

theorem readAt (z : Zero w) (g : Gap h w) (s : Strict h w) (m : Nat)
    {i : Nat} (u : AtRow q x a i) (v : AtRow f y b i)
    (l : Red (call h w a) t) (r : Red (call h w b) t)
    (k : nodes t < m) : Meets q x f y := by
  induction m generalizing i a b t with
  | zero => omega
  | succ m ih =>
    rcases desc z g s u.1 v.1 l r with d | ⟨t',k',l',r'⟩
    · have h' := project (project (u.2.symm.trans (d.trans v.2))).2
      exact ⟨h'.1,i,h'.2⟩
    · exact ih (atNext u) (atNext v) l' r' (by omega)

theorem entryCongr {x' y' : Closed} (e : Beta x x') (d : Beta y y') (h w : Closed) :
    Beta (entry h w x y) (entry h w x' y') := by
  have b : Beta (packet x y) (packet x' y') := boxCongr .refl (boxCongr e d)
  exact .app (.app (.app (.app b .refl) .refl) .refl) b

theorem rolls (h w q x : Closed) :
    Beta (entry h w q x) (h ·ₗ (w ·ₗ entry h w q (q ·ₗ x))) := by
  have t := (atNext (atStart q x)).2
  exact (progress (guardBox _) _ _).trans
    (.app .refl (.app .refl (.app (.app (.app (.app t .refl) .refl) .refl) t)))

theorem unroll (n : Nat) (h w : Closed)
    (e : Beta q f) (d : Beta (Injective.it q n x) (Injective.it f n y)) :
    Beta (entry h w q x) (entry h w f y) := by
  induction n generalizing x y with
  | zero => exact entryCongr e d _ _
  | succ n ih =>
    rw [Nat.add_comm n 1, Injective.itAdd, Injective.itAdd] at d
    change Beta (Injective.it q n (q ·ₗ x)) (Injective.it f n (f ·ₗ y)) at d
    exact (rolls _ _ _ _).trans ((Beta.app .refl (Beta.app .refl (ih d))).trans
      (rolls _ _ _ _).symm)

theorem kernel (z : Zero w) (g : Gap h w) (s : Strict h w) (q x f y : Closed) :
    Beta (entry h w q x) (entry h w f y) ↔ Meets q x f y := by
  constructor
  · intro d
    obtain ⟨_,l,r⟩ := churchRosser.mp d
    exact readAt z g s _ (atStart _ _) (atStart _ _) l r (Nat.lt_succ_self _)
  · rintro ⟨e,n,d⟩
    exact unroll n _ _ e d

/- Return to the original order of the three programs. -/
variable {l r F : Closed}

def out (l h w q x : Closed) := l ·ₗ (w ·ₗ entry h w q x)

def Realizes (l r h w F : Closed) :=
  (∀ a, Beta (h ·ₗ a) (r ·ₗ (l ·ₗ a))) ∧
  (∀ a, Beta (F ·ₗ a) (l ·ₗ (w ·ₗ (r ·ₗ a))))

theorem outStep (e : Realizes l r h w F) (q x : Closed) :
    Beta (F ·ₗ out l h w q (q ·ₗ x)) (out l h w q x) := by
  apply (e.2 _).trans
  exact .app .refl (.app .refl ((e.1 _).symm.trans (rolls h w q x).symm))

theorem outKernel (e : Realizes l r h w F) (z : Zero w) (g : Gap h w) (s : Strict h w)
    (q x f y : Closed) : Beta (out l h w q x) (out l h w f y) ↔ Meets q x f y := by
  rw [← kernel z g s]
  constructor
  · intro j
    have d : Beta (h ·ₗ (w ·ₗ entry h w q x)) (h ·ₗ (w ·ₗ entry h w f y)) :=
      (e.1 _).trans ((Beta.app .refl j).trans (e.1 _).symm)
    obtain ⟨_,u,v⟩ := churchRosser.mp d
    obtain ⟨_,_,u',v'⟩ := s .refl .refl .refl .refl u v
    exact u'.sound.trans v'.sound.symm
  · exact fun j => .app .refl (.app .refl j)

theorem identitySteps (x : Closed) (n : Nat) : Beta (Injective.it I n x) x := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact Beta.root.trans ih

theorem noFinite (e : Realizes l r h w F) (z : Zero w) (g : Gap h w) (s : Strict h w) :
    Infinite F := by
  refine ⟨fun i => out l h w I (witness i),?_,?_⟩
  · intro i
    have b : Beta (I ·ₗ witness i) (witness i) := .root
    exact (Beta.app .refl (Beta.app .refl (Beta.app .refl
      (entryCongr Beta.refl b _ _))).symm).trans (outStep e I _)
  · intro i j d
    obtain ⟨_,n,a⟩ := (outKernel e z g s _ _ _ _).mp d
    exact witnessDistinct _ _ ((identitySteps _ n).symm.trans (a.trans (identitySteps _ n)))

#print axioms mixed
#print axioms splitCall
#print axioms rolls
#print axioms kernel
#print axioms outStep
#print axioms outKernel
#print axioms noFinite


end FrontierResearch.Passive

```
