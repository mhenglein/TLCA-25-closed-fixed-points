# Couple.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/- Private continuation after First.lean. Test the actual diagonal-state
   solution including both blanks, arbitrary open supplies and a parameter
   visible at every closed state other than p. Uniqueness of diagonal
   points is used only on the closed instance. -/
namespace FrontierResearch.Coupled
open T FirstLive WeakHead Recurrence
open Stages (w left fire count cut)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {c : FirstLive.Data A} {m n o p q u j v d x y Z : T A}

def packet (m n : T A) := lam (var none ·ₗ w m ·ₗ w n)
def f (c : FirstLive.Data A) (v x : T A) := list c (packet x v)
def diag (c : FirstLive.Data A) (v : T A) := f c v v
def dbl (c : FirstLive.Data A) (X Y : T A) :=
  lam (stage (lift c) (var none) 0 (wrap X)
    (item (lift c) (var none) 1 (wrap Y) ·ₗ gAt (lift c) (var none) 0))

def half (c : FirstLive.Data A) (x : T A) :=
  lam (f (lift c) (var none ·ₗ var none) (w x))
def turn (c : FirstLive.Data A) (x : T A) := half c x ·ₗ half c x

def aux (c : FirstLive.Data A) (x v : T A) :=
  dbl c (packet x (turn c x)) (packet v v)
def work (c : FirstLive.Data A) (p d v u : T A) :=
  f c (aux c (d ·ₗ d ·ₗ p ·ₗ u) v) (d ·ₗ d ·ₗ diag c v ·ₗ u)
def once (c : FirstLive.Data A) (p d v : T A) :=
  lam (work (lift c) (w p) (w d) (w v) (var none))
def twiceMore (c : FirstLive.Data A) (p d : T A) :=
  lam (once (lift c) (w p) (w d) (var none))
def machine (c : FirstLive.Data A) (p : T A) :=
  lam (twiceMore (lift c) (w p) (var none))
def V (c : FirstLive.Data A) (p v u : T A) :=
  machine c p ·ₗ machine c p ·ₗ v ·ₗ u
def U (c : FirstLive.Data A) (p v u : T A) := f c v (V c p v u)

theorem packetSub (ρ : A → T B) (m n : T A) :
    sub ρ (packet m n) = packet (sub ρ m) (sub ρ n) := by
  simp only [packet,sub,w,BohmSeed.shift,up]
theorem fSubst (ρ : A → T B) (c : FirstLive.Data A) (m n : T A) :
    sub ρ (f c m n) = f (inst ρ c) (sub ρ m) (sub ρ n) := by
  rw [f,listSub,packetSub]; rfl
theorem dblSub (ρ : A → T B) (c : FirstLive.Data A) (m n : T A) :
    sub ρ (dbl c m n) = dbl (inst ρ c) (sub ρ m) (sub ρ n) := by
  simp only [dbl,stage,item,wrap,op,sub,fSub,gSub,instLift,w,BohmSeed.shift,up]
theorem turnSub (ρ : A → T B) (c : FirstLive.Data A) (x : T A) :
    sub ρ (turn c x) = turn (inst ρ c) (sub ρ x) := by
  simp only [turn,half,sub,fSubst,instLift,w,BohmSeed.shift,up]
theorem auxSub (ρ : A → T B) (c : FirstLive.Data A) (x v : T A) :
    sub ρ (aux c x v) = aux (inst ρ c) (sub ρ x) (sub ρ v) := by
  simp only [aux,dblSub,packetSub,turnSub]
theorem workSub (ρ : A → T B) (c : FirstLive.Data A) (p d v u : T A) :
    sub ρ (work c p d v u) = work (inst ρ c) (sub ρ p) (sub ρ d) (sub ρ v) (sub ρ u) := by
  simp only [work,fSubst,auxSub,diag,sub]
theorem onceSub (ρ : A → T B) (c : FirstLive.Data A) (p d v : T A) :
    sub ρ (once c p d v) = once (inst ρ c) (sub ρ p) (sub ρ d) (sub ρ v) := by
  simp only [once,sub,workSub,instLift,w,BohmSeed.shift,up]
theorem doubleSub (ρ : A → T B) (c : FirstLive.Data A) (p d : T A) :
    sub ρ (twiceMore c p d) = twiceMore (inst ρ c) (sub ρ p) (sub ρ d) := by
  simp only [twiceMore,sub,onceSub,instLift,w,BohmSeed.shift,up]
theorem vSub (ρ : A → T B) (c : FirstLive.Data A) (p v u : T A) :
    sub ρ (V c p v u) = V (inst ρ c) (sub ρ p) (sub ρ v) (sub ρ u) := by
  simp only [V,machine,sub,doubleSub,instLift,w,BohmSeed.shift,up]

theorem cancelLift (c : FirstLive.Data A) (x : T A) : inst (plug x) (lift c) = c := by
  simp only [inst,lift,w,cancel]

theorem turnOpens (c : FirstLive.Data A) (x : T A) :
    Beta (turn c x) (f c (turn c x) x) := by
  unfold turn half
  apply Beta.trans .root
  simp only [fSubst,cancelLift,sub,w,cancel,plug]
  exact .refl

theorem before (c : FirstLive.Data A) (p v : T A) :
    Path (machine c p ·ₗ machine c p ·ₗ v) (once c p (machine c p) v) := by
  let R := machine c p
  have a : Head (R ·ₗ R) (twiceMore c p R) := by
    apply fire
    simp only [doubleSub,cancelLift,w,cancel,sub,plug]
  have b : Head (twiceMore c p R ·ₗ v) (once c p R v) := by
    apply fire
    simp only [onceSub,cancelLift,w,cancel,sub,plug]
  exact .step (.left a) (.step b .refl)

theorem finalStep (c : FirstLive.Data A) (p v u : T A) :
    Head (once c p (machine c p) v ·ₗ u)
      (f c (aux c (V c p p u) v) (V c p (diag c v) u)) := by
  apply fire
  simp only [workSub,cancelLift,w,cancel,sub,plug]
  rfl

theorem openV (c : FirstLive.Data A) (p v u : T A) :
    Path (V c p v u) (f c (aux c (V c p p u) v) (V c p (diag c v) u)) :=
  (left (before c p v) u).trans (.step (finalStep c p v u) .refl)

theorem casesV (h : Red (V c p v u) Z) :
    (∃ h t, Z = h ·ₗ t ∧ Red u t) ∨
    Red (f c (aux c (V c p p u) v) (V c p (diag c v) u)) Z := by
  obtain ⟨_,r,s⟩ := factor h
  obtain ⟨_,t⟩ := count r
  rcases cut (before c p v) t with ⟨_,rfl,_,_⟩ | ⟨_,_,a⟩
  · cases s with | app _ d => exact .inl ⟨_,_,rfl,d⟩
  · have eq := (WeakHead.Head.root (x := u)).det (finalStep c p v u)
    rw [eq] at a
    exact .inr ((trRed a).trans s.red)


structure Full (c : FirstLive.Data A) (p : T A) : Prop where
  row : Row c (packet p p)
  back0 : Beta (twice c 0) (packet p p)
  fixed : Beta (diag c p) p

def Only (c : FirstLive.Data A) (p : T A) := ∀ x, Beta (diag c x) x → Beta x p

theorem packetBeta (a : Beta m n) (b : Beta o q) : Beta (packet m o) (packet n q) :=
  .lam (.app (.app .refl (betaRen some a)) (betaRen some b))

theorem listBeta (c : FirstLive.Data A) (a : Beta m n) : Beta (list c m) (list c n) :=
  .lam (.app (.app .refl (wrapBeta a)) .refl)

theorem fBeta (c : FirstLive.Data A) (a : Beta m n) (b : Beta o q) :
    Beta (f c m o) (f c n q) := listBeta c (packetBeta b a)

theorem dblBeta (c : FirstLive.Data A) (a : Beta m n) (b : Beta o q) :
    Beta (dbl c m o) (dbl c n q) :=
  .lam (.app (.app .refl (wrapBeta a))
    (.app (.app (.app .refl (wrapBeta b)) .refl) .refl))

theorem front (c : FirstLive.Data A) (v : T A) :
    Beta (list c v) (dbl c (entry c 0) v) := by
  apply Beta.lam
  have b := left (reachRow (lift c) (var none) 0 (wrap v)) (gAt (lift c) (var none) 0)
  apply Beta.trans b.red.sound
  apply Beta.trans .root
  rw [fill]
  unfold wrap
  rw [wEntry]
  exact .refl

theorem back (c : FirstLive.Data A) (v : T A) :
    Beta (list c v) (dbl c v (twice c 0)) := by
  apply Beta.lam
  apply Beta.app .refl
  have a := (left (reachG (lift c) (var none)) (index (lift c) 0)).trans
    (.step (finalG (lift c) (var none) 0) .refl)
  apply Beta.trans a.red.sound
  simp only [twice,wrap,wApp,wInd]
  exact .refl

theorem Full.left (a : Full c p) (v : T A) :
    Beta (dbl c (packet p p) v) (list c v) :=
  (dblBeta c (a.row.1 0).symm .refl).trans (front c v).symm

theorem Full.right (a : Full c p) (v : T A) :
    Beta (dbl c v (packet p p)) (list c v) :=
  (dblBeta c .refl a.back0.symm).trans (back c v).symm

theorem coupled (a : Full c p) (u : T A) :
    Beta (V c p p u) (turn c (V c p p u)) ∧ Beta (diag c (V c p p u)) (V c p p u) := by
  let X := V c p p u
  let T₀ := turn c X
  have e : Beta X (f c T₀ X) := by
    apply Beta.trans (openV c p p u).red.sound
    exact fBeta c ((a.right _).trans (turnOpens _ _).symm) (.app (.app .refl a.fixed) .refl)
  have w : Beta X T₀ := e.trans (turnOpens c X).symm
  exact ⟨w,(fBeta c w .refl).trans e.symm⟩

theorem returns (a : Full c p) (h : Only c p) (u : T A) :
    Beta (V c p p u) p := h _ (coupled a u).2

theorem reduceAux (a : Full c p) (d : Beta (V c p p u) p) (v : T A) :
    Beta (aux c (V c p p u) v) (diag c v) :=
  (dblBeta c (packetBeta d ((coupled a u).1.symm.trans d)) .refl).trans (a.left _)

theorem proceed (a : Full c p) (d : Beta (V c p p u) p) (v : T A) :
    Beta (V c p v u) (U c p (diag c v) u) :=
  (openV c p v u).red.sound.trans (fBeta c (reduceAux a d v) .refl)

theorem result (a : Full c p) (d : Beta (V c p p u) p) :
    Beta (U c p p u) p ∧ ∀ v, Beta (U c p v u) (f c v (U c p (diag c v) u)) :=
  ⟨(fBeta c .refl d).trans a.fixed, fun v => fBeta c .refl (proceed a d v)⟩

theorem subBeta (ρ : A → T B) (h : Beta m n) : Beta (sub ρ m) (sub ρ n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact churchRosser.mpr ⟨_,u.map (fun k => k.subst (fun _ => .refl _)),
    v.map (fun k => k.subst (fun _ => .refl _))⟩

theorem Full.install (a : Full c p) (ρ : A → T B) : Full (inst ρ c) (sub ρ p) := by
  have e (k : Nat) := subBeta ρ (a.row.1 k)
  have f (k : Nat) : Beta (twice c k) (packet p p) := by
    cases k with
    | zero => exact a.back0
    | succ k => exact a.row.2 k
  have g (k : Nat) := subBeta ρ (f k)
  have h := subBeta ρ a.fixed
  simp only [diag,fSubst,entry,twice,sub,indSub,packetSub] at e g h
  exact ⟨⟨e,fun k => g (k+1)⟩,g 0,h⟩

theorem delivered (a : Full c p) (h : Only c p) (ρ : A → T B) (u : T A) :
    Beta (V (inst ρ c) (sub ρ p) (sub ρ p) (sub ρ u)) (sub ρ p) := by
  have d := subBeta ρ (returns a h u)
  rw [vSub] at d
  exact d

theorem genuinelyOpen {c : FirstLive.Data Empty} {p : Closed}
    (a : Full c p) (h : Only c p) (u : Closed) {B : Type} (v : T B) :
    let b := inst (Empty.elim : Empty → T B) c
    let P := sub (Empty.elim : Empty → T B) p
    let d := sub (Empty.elim : Empty → T B) u
    Beta (U b P v d) (f b v (U b P (diag b v) d)) :=
  (result (a.install _) (delivered a h _ u)).2 v

#print axioms coupled
#print axioms genuinelyOpen


theorem exposePacket (h : Red (packet m n) Z) :
    ∃ a b, Z = packet a b ∧ Red m a ∧ Red n b := by
  obtain ⟨_,rfl,u⟩ := Shorten.binder h
  obtain ⟨_,k,j⟩ := factor u
  cases k with
  | step t => cases t with | left t => cases t with | left t => cases t
  | refl =>
    cases j with
    | app a b =>
      obtain ⟨_,rfl,s⟩ := varArg a.red
      obtain ⟨_,d,rfl⟩ := unrename _ s
      obtain ⟨_,e,rfl⟩ := unrename _ b
      exact ⟨_,_,rfl,d,e⟩

theorem packetEq (h : packet m n = packet o q) : m = o ∧ n = q := by
  have t := congrArg (sub (plug (lam (var none)))) (app.inj (app.inj (lam.inj h)).1).2
  have s := congrArg (sub (plug (lam (var none)))) (app.inj (lam.inj h)).2
  simp only [w,cancel] at t s
  exact ⟨t,s⟩

theorem parts (r : Beta (packet m n) (packet o q)) : Beta m o ∧ Beta n q := by
  obtain ⟨_,h,k⟩ := churchRosser.mp r
  obtain ⟨_,_,rfl,s,v⟩ := exposePacket h
  obtain ⟨_,_,w,g,f⟩ := exposePacket k
  obtain ⟨rfl,rfl⟩ := packetEq w
  exact ⟨s.sound.trans g.sound.symm,v.sound.trans f.sound.symm⟩

theorem move (a : Full c p) (e : ¬Beta v p) : ¬Beta (diag c v) p := by
  intro b
  obtain ⟨_,l,r⟩ := churchRosser.mp (b.trans a.fixed.symm)
  obtain ⟨_,t,h,_⟩ := FirstLive.compareBack a.row a.row
    (fun z => e (parts z).2) .refl l r
  exact e (parts (t.sound.trans (h.sound.symm.trans a.back0))).2

theorem descend (a : Full c p) (b : ¬Beta m p) (t : ¬Beta n p)
    (l : Red (f c m x) Z) (r : Red (f c n y) Z) :
    ∃ z, Red x z ∧ Red y z ∧ nodes z < nodes Z := by
  obtain ⟨_,h,k,s⟩ := FirstLive.compare a.row a.row
    (fun e => b (parts e).2) (fun e => t (parts e).2) l r
  obtain ⟨z,w,rfl,d,_⟩ := exposePacket h
  obtain ⟨_,_,j,g,_⟩ := exposePacket k
  obtain ⟨rfl,rfl⟩ := packetEq j
  exact ⟨_,d,g,by simp only [packet,Stages.w,nodes,nodesRen] at s; omega⟩

theorem differ {v Z : T A} (a : Full c p) (b : ¬Beta v p)
    (d : Beta (V c p p u) p) (e : Beta (V c p p j) p)
    (l : Red (V c p v u) Z) (r : Red (V c p v j) Z) : Beta u j := by
  rcases casesV l with ⟨_,_,rfl,k⟩ | h
  · rcases casesV r with ⟨_,_,g,i⟩ | q
    · cases (app.inj g).2
      exact k.sound.trans i.sound.symm
    · obtain ⟨_,t,_⟩ := Shorten.binder q
      cases t
  · rcases casesV r with ⟨_,_,rfl,_⟩ | q
    · obtain ⟨_,t,_⟩ := Shorten.binder h
      cases t
    · obtain ⟨_,z,w,f⟩ := descend a
        (fun i => move a b ((reduceAux a d v).symm.trans i))
        (fun i => move a b ((reduceAux a e v).symm.trans i)) h q
      exact differ a (move a b) d e z w
termination_by nodes Z

theorem separate (a : Full c p) (b : ¬Beta v p)
    (d : Beta (V c p p u) p) (e : Beta (V c p p j) p)
    (w : Beta (U c p v u) (U c p v j)) : Beta u j := by
  obtain ⟨_,l,r⟩ := churchRosser.mp w
  obtain ⟨_,x,y,_⟩ := descend a b b l r
  exact differ a b d e x y

theorem exact (a : Full c p) (h : Only c p) (v u j : T A) :
    Beta (U c p v u) (U c p v j) ↔ Beta v p ∨ Beta u j := by
  have d := returns a h u
  have e := returns a h j
  constructor
  · intro l
    by_cases b : Beta v p
    · exact .inl b
    · exact .inr (separate a b d e l)
  · rintro (l | l)
    · have moveU (t : T A) : Beta (U c p v t) p :=
        (fBeta c l (.app (.app .refl l) .refl)).trans (result a (returns a h t)).1
      exact (moveU u).trans (moveU j).symm
    · exact fBeta c .refl (.app .refl l)

#print axioms differ
#print axioms exact
end FrontierResearch.Coupled


```
