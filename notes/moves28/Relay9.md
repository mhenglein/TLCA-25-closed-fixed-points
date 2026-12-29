# Does the packet test identify an actual pending program? · Lean input

29 December 2026 · [Reproduction](relay-replay.md)

[Proof](relay.md). This is the appended fragment. First reconstruct the [Cascade7](Cascade7.md) input. Inspect sameClass, noBound, parts, serial, fixedLabel, order, preview, beforeQuery, interpolate, closeGate, precise and peak. Full input SHA-256 `b1263d6161b5980dfffb89873813d04a7814c185de1b7db8568ae30c4ee051bc`.

SHA-256 `c96479ebdab180f91859274e6c789bcac65285f2c4a935fa32877365f7218f1b`

```lean
namespace FrontierResearch.Relay
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Stream streamStep Checks beginStream beginFill beginAt noTallLam word)
open CurryRow (Chooses Tall)
open Nest (CoveredBy lid Tied)
open Arc (Before After give mark)
open Injective (box project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h g u v x y a b r z t s : Closed} {m n l p q : Body}
  {D : Closed → Prop} {j0 : Bool} {z0 : Closed}

open Injective (fst)
open Cloak (alternative packet run)

def relay (k s : Closed) : Closed :=
  lam (ren some k ·ₗ box (fst f) (ren some s))

theorem openRelay (k s p : Closed) :
    Red (relay k s ·ₗ p) (k ·ₗ box (fst p) s) := by
  apply Red.step (.root (.refl _) (.refl _))
  rw [sub,cancel,Injective.subBox,cancel]
  exact .refl

theorem passes (d : Checks u) (s : Closed) : Checks (relay u s) := by
  intro m
  apply (openRelay _ _ _).sound.trans
  apply (Beta.app .refl (Injective.boxCongr (Cloak.readPacket _ _) .refl)).trans
  exact d (ren some s)

theorem shift (u s t : Closed) :
    Red (relay u s ·ₗ box o t) (u ·ₗ box o s) := by
  apply (openRelay _ _ _).trans
  apply Red.app .refl
  unfold Injective.box
  apply Red.lam
  exact Red.app (Red.app .refl (Generator.renameRed (Pinch.readPacket t) some)) .refl

def EarlyAt (y x : Closed) := ∃ r, Red y r ∧ Before x r

theorem prepend (d : Checks u) (s t : Closed) :
    ∃ k, Checks k ∧ Red (k ·ₗ box o t) (u ·ₗ box o s) ∧ EarlyAt (k ·ₗ box o t) t :=
  ⟨_,passes d s,shift u s t,_,.refl,_,_,rfl,passes d s,.refl⟩

#print axioms shift
#print axioms prepend


theorem many (d : Checks u) (s : Closed) (S : List Closed) :
    ∃ k t, Checks k ∧ Red (k ·ₗ box o t) (u ·ₗ box o s) ∧
      ∀ x ∈ S, EarlyAt (k ·ₗ box o t) x := by
  induction S with
  | nil => exact ⟨_,_,d,.refl,by simp⟩
  | cons x S ih =>
    obtain ⟨v,a,f,g,h⟩ := ih
    obtain ⟨l,j,b,i⟩ := prepend f a x
    refine ⟨l,x,j,b.trans g,?_⟩
    intro w e
    rcases List.mem_cons.mp e with rfl|e
    · exact i
    obtain ⟨_,m,q⟩ := h _ e
    exact ⟨_,b.trans m,q⟩

theorem sameClass (h z s : Closed) (j0 : Bool) (S : List Closed) :
    ∃ y, Red y (give j0 z h s) ∧ ∀ x ∈ S, EarlyAt y x := by
  obtain ⟨_,_,_,v,b⟩ := many (Cloak.checkRun j0 h z) s S
  exact ⟨_,v,b⟩

theorem noBound (h z s : Closed) (j0 : Bool) (L : List Closed) :
    ∃ y, Red y (give j0 z h s) ∧ ¬ Cascade.Window L y := by
  obtain ⟨i,e⟩ := Cascade.cutoff L
  let t := Arc.tag (witness i) I
  obtain ⟨y,d,g⟩ := sameClass h z s j0 [t]
  obtain ⟨_,q,k⟩ := g t (by simp)
  exact ⟨_,d,fun f => e i (Nat.le_refl _) I (f k q)⟩

#print axioms sameClass
#print axioms noBound


def Genuine (j0 : Bool) (z h s r : Closed) :=
  ∃ k w, r = k ·ₗ w ∧ Red (run j0 h z) k ∧ Red (box o s) w

theorem weak (e : Genuine j0 z h s r) : Before s r := by
  obtain ⟨_,_,rfl,i,j⟩ := e
  exact ⟨_,_,rfl,Cloak.switchCheck i.sound.symm (Cloak.checkRun _ _ _),j⟩

theorem back (e : Genuine j0 z h s r) : Red (give j0 z h s) r := by
  obtain ⟨_,_,rfl,i,j⟩ := e
  exact .app i j

theorem parts (l : Red (give j0 z h s) r) :
    Genuine j0 z h s r ∨ After j0 z h s r := by
  rcases Shorten.expose (.left (Cloak.goStep j0 h z)) l with b|b
  · cases b with
    | app k a => exact .inl ⟨_,_,rfl,k.red,a⟩
  rcases Shorten.expose (Cloak.jobStep _ _ _ _) b with q|q
  · cases q with
    | app k a => exact .inl ⟨_,_,rfl,.step (Cloak.goStep _ _ _).par k.red,a⟩
  exact .inr (Cloak.appShape (Injective.fstBox _ _) q)

theorem serial (e : Genuine j0 z h s r) (j : Red r y) (i : Before t y) : Beta s t := by
  rcases parts ((back e).trans j) with f|f
  · obtain ⟨_,l,k,_⟩ := Arc.tags (weak f) i
    exact l.sound.trans k.sound.symm
  exact (Arc.mixed i f).elim

theorem fixedLabel (j0 : Bool) (z h s x : Closed) :
    EarlyAt (give j0 z h s) x ↔ Beta s x := by
  constructor
  · rintro ⟨_,d,i⟩
    exact serial (j0 := j0) (z := z) (h := h) ⟨_,_,rfl,.refl,.refl⟩ d i
  intro l
  obtain ⟨r,k,u⟩ := churchRosser.mp (Injective.boxCongr (X := o) .refl l)
  exact ⟨_,.app .refl k,_,_,rfl,Cloak.checkRun _ _ _,u⟩

#print axioms parts
#print axioms serial
#print axioms fixedLabel


variable {i j : Bool}

def Meets (i : Bool) (z h s y : Closed) :=
  ∃ r, Red y r ∧ Genuine i z h s r

def Cut (i : Bool) (z h s y : Closed) :=
  ∃ k w, y = k ·ₗ w ∧ Beta k (run i h z) ∧ Beta w (box o s)

theorem atCut (c : Cut i z h s y) : Meets i z h s y := by
  obtain ⟨_,_,rfl,u,v⟩ := c
  obtain ⟨_,j,k⟩ := churchRosser.mp u
  obtain ⟨_,p,q⟩ := churchRosser.mp v
  exact ⟨_,.app j p,_,_,rfl,k,q⟩

theorem heads : Meets i z h s y ↔ ∃ r, WeakHead.Path y r ∧ Cut i z h s r := by
  constructor
  · rintro ⟨r,j,k,w,rfl,u,v⟩
    obtain ⟨_,p,q⟩ := WeakHead.factor j
    cases q with
    | app f g =>
      exact ⟨_,p,_,_,rfl,f.red.sound.trans u.sound.symm,g.sound.trans v.sound.symm⟩
  rintro ⟨_,d,c⟩
  obtain ⟨_,l,g⟩ := atCut c
  exact ⟨_,d.red.trans l,g⟩

def SerialCuts (i : Bool) (z h s : Closed) (j : Bool) (a g t : Closed) :=
  ∃ x y, Cut i z h s x ∧ WeakHead.Path x y ∧ Cut j a g t y

theorem serialMeet (d : SerialCuts i z h s j a g t) :
    ∃ y, Meets i z h s y ∧ Meets j a g t y := by
  obtain ⟨_,_,c,l,e⟩ := d
  exact ⟨_,atCut c,heads.mpr ⟨_,l,e⟩⟩

theorem order :
    (∃ y, Meets i z h s y ∧ Meets j a g t y) ↔
      SerialCuts i z h s j a g t ∨ SerialCuts j a g t i z h s := by
  constructor
  · rintro ⟨_,d,l⟩
    obtain ⟨_,m,e⟩ := heads.mp d
    obtain ⟨_,n,r⟩ := heads.mp l
    rcases Cascade.comparable m n with p|p
    · exact .inl ⟨_,_,e,p,r⟩
    exact .inr ⟨_,_,r,p,e⟩
  rintro (q|q)
  · exact serialMeet q
  obtain ⟨_,n,m⟩ := serialMeet q
  exact ⟨_,m,n⟩

#print axioms heads
#print axioms order


def gate (i : Bool) (z h : Closed) := run i (ren some h) (ren some z) ·ₗ f

theorem renRun (i : Bool) (z h : Closed) :
    ren some (run i h z) = run i (ren some h) (ren some z) := by
  simp only [BohmSeed.renAsSub,Cloak.run,sub,Cloak.goSub]

theorem gateAt (w : Closed) (i : Bool) (z h : Closed) :
    fill w (gate i z h) = run i h z ·ₗ w := by
  rw [gate,←renRun,fill,sub,cancel]
  rfl

theorem three {u v w : Body} (d : Red (f ·ₗ K ·ₗ u ·ₗ v) w) :
    ∃ b c : Body, w = f ·ₗ K ·ₗ b ·ₗ c := by
  generalize he : f ·ₗ K ·ₗ u ·ₗ v = a at d
  induction d generalizing u v with
  | refl => exact ⟨_,_,he.symm⟩
  | step t _ ih =>
    cases he
    cases t with
    | app j _ =>
      cases j with
      | app k _ =>
        cases k with
        | app l m =>
          cases l
          cases m with
          | lam r =>
            cases r with
            | lam q =>
              cases q
              exact ih rfl

theorem preview (e : Beta m (gate i z h)) :
    ∃ a b c : Body, WeakHead.Path m (f ·ₗ a ·ₗ b ·ₗ c) ∧ Red a K := by
  obtain ⟨_,l,u⟩ := churchRosser.mp
    (e.trans (Cloak.goPath i (ren some h) (ren some z) f).red.sound)
  obtain ⟨_,_,rfl⟩ := three u
  obtain ⟨_,p,q⟩ := WeakHead.factor l
  cases q with
  | app j _ =>
    cases j with
    | app k _ =>
      cases k with
      | app n r =>
        cases n
        exact ⟨_,_,_,p,r⟩

theorem cutStops (d : Cut j a g t y) (l : WeakHead.Path (u ·ₗ v) y)
    (e : Beta u (o ·ₗ b)) : False := by
  obtain ⟨_,_,rfl,p,_⟩ := d
  obtain ⟨_,k,q⟩ := Cascade.activeEnd l rfl e
  cases (app.inj k).1
  exact Cloak.stopId (Cloak.switchCheck p (Cloak.checkRun _ _ _)) q

#print axioms preview
#print axioms cutStops


variable {w : Closed}

theorem ahead (d : WeakHead.Path m n) (l : WeakHead.Path (fill w m) y)
    (b : ¬ WeakHead.Path (fill w n) y) :
    ∃ p, WeakHead.Path m p ∧ fill w p = y := by
  induction d with
  | refl => exact (b l).elim
  | step t r ih =>
    cases l with
    | refl => exact ⟨_,.refl,rfl⟩
    | step e l =>
      cases (Canonical.headSub t (plug w)).det e
      obtain ⟨_,k,q⟩ := ih l b
      exact ⟨_,.step t k,q⟩

theorem beforeQuery (e : Beta m (gate i z h)) (v : Beta w (box o s))
    (l : WeakHead.Path (fill w m) y) (d : Cut j a g t y) :
    ∃ p q, WeakHead.Path m (p ·ₗ q) ∧ fill w (p ·ₗ q) = y := by
  obtain ⟨b,c,u,k,r⟩ := preview e
  have n : ¬ WeakHead.Path (fill w (f ·ₗ b ·ₗ c ·ₗ u)) y := by
    intro l
    have l' : WeakHead.Path (w ·ₗ fill w b ·ₗ fill w c ·ₗ fill w u) y := l
    have x : Beta (fill w b) K := (Probes.subRed (plug w) r).sound
    exact cutStops d l' (.app ((Beta.app v x).trans (Injective.fstBox _ _)) .refl)
  obtain ⟨p,l',u'⟩ := ahead k l n
  cases p with
  | app k r => exact ⟨_,_,l',u'⟩
  | var i =>
    have e' := l'.red.sound.symm.trans e
    obtain ⟨_,_,_,p,_⟩ := preview e'
    cases p with
    | step f => cases f
  | lam k =>
    have e' := l'.red.sound.symm.trans e
    obtain ⟨_,_,_,p,_⟩ := preview e'
    cases p with
    | step f => cases f

def Bridge (i : Bool) (z h s : Closed) (j : Bool) (a g t : Closed) :=
  ∃ (w : Closed) (p q : Body), Beta w (box o s) ∧ Beta (p ·ₗ q) (gate i z h) ∧
    Beta (fill w p) (run j g a) ∧ Beta (fill w q) (box o t)

theorem interpolate (d : SerialCuts i z h s j a g t) : Bridge i z h s j a g t := by
  obtain ⟨_,y,⟨k,w,rfl,b,v⟩,l,e⟩ := d
  have o : Beta (beginAt k) (gate i z h) := by
    rw [gate,←renRun]
    exact .app (weaken b some) .refl
  rw [←beginFill] at l
  obtain ⟨p,q,u,rfl⟩ := beforeQuery o v l e
  obtain ⟨_,_,j',r,t⟩ := e
  change fill w p ·ₗ fill w q = _ at j'
  obtain ⟨rfl,rfl⟩ := app.inj j'
  exact ⟨w,p,q,v,u.red.sound.symm.trans o,r,t⟩

#print axioms beforeQuery
#print axioms interpolate


theorem closeGate (i : Bool) (z h : Closed) : Beta (lam (gate i z h)) (run i h z) := by
  let l := Cloak.goStep i h z
  have v := WeakHead.Path.red (.step l .refl)
  rw [gate,←renRun]
  exact (Beta.lam (Generator.openRed v).sound).trans v.sound.symm

theorem realize (d : Bridge i z h s j a g t) : SerialCuts i z h s j a g t := by
  obtain ⟨w,p,q,k,u,v,b⟩ := d
  refine ⟨lam (p ·ₗ q) ·ₗ w,fill w p ·ₗ fill w q,
    ⟨_,_,rfl,(Beta.lam u).trans (closeGate _ _ _),k⟩,?_,⟨_,_,rfl,v,b⟩⟩
  exact .step .root .refl

theorem fillMove (p : Body) (e : Beta x y) : Beta (fill x p) (fill y p) :=
  (show Beta (lam p ·ₗ x) (fill x p) from .root).symm.trans ((Beta.app .refl e).trans .root)

def OpenTest (i : Bool) (z h s : Closed) (j : Bool) (a g t : Closed) :=
  ∃ (p q : Body), Beta (p ·ₗ q) (gate i z h) ∧
    Beta (fill (box o s) p) (run j g a) ∧ Beta (fill (box o s) q) (box o t)

theorem precise :
    SerialCuts i z h s j a g t ↔ OpenTest i z h s j a g t := by
  constructor
  · intro l
    obtain ⟨_,p,q,k,u,v,b⟩ := interpolate l
    exact ⟨p,q,u,(fillMove p k.symm).trans v,(fillMove q k.symm).trans b⟩
  rintro ⟨p,q,u,v,b⟩
  exact realize ⟨_,p,q,.refl,u,v,b⟩

theorem peak :
    (∃ y, Meets i z h s y ∧ Meets j a g t y) ↔
      OpenTest i z h s j a g t ∨ OpenTest j a g t i z h s := by
  rw [order,precise,precise]

#print axioms closeGate
#print axioms precise
#print axioms peak

end FrontierResearch.Relay
```
