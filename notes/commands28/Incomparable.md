# Diagonal coverage and two reductions from one entry · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `11dc3a566d8ea84f66259fd8dff19a889edefadf1de2bf6467c5505a6360cafb`

```lean
import FrontierResearch.Spectrum
import FrontierResearch.RepresentedActions.Range

/- Only diagonal calls and two permanent links. No coverage inside a row. -/
namespace Duo28
open FrontierResearch T Stages LiteralReturn Recurrence RepresentedActions.Tags
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y U V M N L R : Closed} {c : Stages.Data}

def a := dataTag (witness 0)
def b := dataTag (witness 1)
def A (c : Stages.Data) := J c a
def B (c : Stages.Data) := J c b
def Q (c : Stages.Data) := binary c
def Known (c : Stages.Data) (X : Closed) := Beta X (A c)
def Row (c : Stages.Data) (X Y : Closed) := Fixed (Q c ·ₗ X) Y

def Listed (c : Stages.Data) (P T : Closed) :=
  ∃ k, Beta P (entry c k) ∧ Beta T (twice c k)

inductive Call (c : Stages.Data) : Closed → Closed → Prop where
  | aa : Call c (A c) (A c)
  | ab : Call c (A c) (B c)
  | extra {v : Closed} : Row c v v → Listed c (pairTag v v) a → Call c v v

def Slot (c : Stages.Data) (M : Closed) :=
  (∃ x, Beta M (dataTag x)) ∨ ∃ X Y, Beta M (pairTag X Y) ∧ Call c X Y

structure Menu (c : Stages.Data) : Prop where
  aa : Listed c (pairTag (A c) (A c)) a
  ab : Listed c (pairTag (A c) (B c)) b
  clean : ∀ k, Slot c (entry c k) ∧ Slot c (twice c k)

theorem realize (p : Listed c (pairTag X Y) M) : Beta (Q c ·ₗ X ·ₗ Y) (J c M) := by
  obtain ⟨k,h,g⟩ := p
  have v := (Beta.app (Beta.refl (m := classifier c)) h).trans
    ((Links.realize c k).trans (.app .refl g.symm))
  exact (binaryAt c X Y).trans (Beta.trans (Beta.symm .root) (v.trans .root))

variable (m : Menu c)
include m

theorem test (h : Call c X Y) : Known c X ∧ Row c X Y := by
  cases h with
  | aa => exact ⟨.refl,realize m.aa⟩
  | ab => exact ⟨.refl,realize m.ab⟩
  | extra f t => exact ⟨(Beta.symm f).trans (realize t),f⟩

omit m in
theorem peel (e : Beta (pairTag X Y) (pairTag U V)) : Beta X U ∧ Beta Y V :=
  project (project e).1

theorem legal (e : Slot c (pairTag X Y)) : Known c X ∧ Row c X Y := by
  rcases e with ⟨w,p⟩ | ⟨u,v,p,g⟩
  · have f := (project p).2
    have d := witnessDistinct 2 0 f
    contradiction
  · obtain ⟨l,r⟩ := peel p
    obtain ⟨k,h⟩ := test m g
    exact ⟨l.trans k,(Spectrum.fixedCongr (.app .refl l) r).mpr h⟩

omit m in
theorem carry (u : Beta M N) (t : Slot c N) : Slot c M := by
  rcases t with ⟨_,q⟩ | ⟨_,_,q,h⟩
  · exact .inl ⟨_,u.trans q⟩
  · exact .inr ⟨_,_,u.trans q,h⟩

theorem firstHit (e : Beta (J c M) (J c N)) : Beta M N ∨ Slot c M := by
  have h : Beta (classifier c ·ₗ M) (classifier c ·ₗ N) :=
    Beta.trans .root (e.trans (Beta.symm .root))
  suffices Beta M N ∨ Slot c M ∧ Slot c N by
    exact this.imp id And.left
  refine Links.least (D := fun x y => Beta x y ∨ Slot c x ∧ Slot c y)
    (fun p => .inl p) ?_ ?_ (fun k => .inr (m.clean k)) h
  · rintro _ _ (q | ⟨q,r⟩)
    · exact .inl q.symm
    · exact .inr ⟨r,q⟩
  · rintro _ _ _ (q | ⟨q,r⟩) (w | ⟨w,t⟩)
    · exact .inl (q.trans w)
    · exact .inr ⟨carry q w,t⟩
    · exact .inr ⟨q,carry w.symm r⟩
    · exact .inr ⟨q,t⟩

theorem atHit (e : Beta (Q c ·ₗ X ·ₗ Y) (Q c ·ₗ U ·ₗ V))
    (p : ¬ Beta (pairTag X Y) (pairTag U V)) : Known c X ∧ Row c X Y := by
  have d := (binaryAt c X Y).symm.trans (e.trans (binaryAt c U V))
  exact legal m ((firstHit m d).resolve_left p)

theorem kernel : Beta (Q c ·ₗ X ·ₗ Y) (Q c ·ₗ U ·ₗ V) ↔
    Beta X U ∧ Beta Y V := by
  constructor
  · intro e
    by_cases h : Beta (pairTag X Y) (pairTag U V)
    · exact peel h
    obtain ⟨k,t⟩ := atHit m e h
    obtain ⟨k',t'⟩ := atHit m e.symm (fun p => h p.symm)
    exact ⟨k.trans k'.symm,(Beta.symm t).trans (e.trans t')⟩
  · rintro ⟨l,r⟩
    exact .app (.app .refl l) r

theorem chosen : Row c (A c) (A c) ∧ Row c (A c) (B c) :=
  ⟨realize m.aa,realize m.ab⟩

theorem otherAnchor (p : Row c X X) (v : Row c (A c) X) : Beta X (A c) :=
  ((kernel m).mp (Beta.trans p (Beta.symm v))).1

def Covered (c : Stages.Data) := ∀ v, Row c v v →
  Listed c (pairTag v v) a ∨ Row c (A c) v

theorem unique (h : Covered c) : Row c X X ↔ Beta X (A c) := by
  constructor
  · intro f
    rcases h X f with k | k
    · exact (Beta.symm f).trans (realize k)
    · exact otherAnchor m f k
  · intro k
    exact (Spectrum.fixedCongr (.app .refl k) k).mpr (chosen m).1

end Duo28
#print axioms Duo28.kernel
#print axioms Duo28.otherAnchor
#print axioms Duo28.unique
namespace Duo28
open FrontierResearch T Stages LiteralReturn Recurrence RepresentedActions.Tags
open Canonical (matrix subMatrix)
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y U V M N L R : Closed} {c : Stages.Data}

def template (c : Stages.Data) (X : Closed) : Shorten.Template :=
  matrix (w c.e) (w c.s) (w c.d) (w c.t) (box (box (w X) (var none)) (BohmSeed.tag 2))

theorem out (c : Stages.Data) (X Y : Closed) :
    Shorten.out (template c X) Y = J c (pairTag X Y) := by
  rw [J,outBody]
  simp only [Shorten.out,template,sub,subMatrix,w,cancel,subBox,plug,BohmSeed.tagSub]
  rfl

theorem seed (c : Stages.Data) (X : Closed) (i : Nat) :
    Row c X (Shorten.state (template c X) i) := by
  let t := template c X
  have e : Beta (Shorten.fn t ·ₗ Shorten.state t i) (Shorten.out t (Shorten.state t i)) :=
    .root
  exact (binaryAt c X _).trans (by rw [← out]; exact e.symm.trans (Shorten.fixed _ _))

variable (m : Menu c)
include m

theorem apart (p : ¬ Known c X) (v : Slot c M)
    (u : Shorten.Smaller (pairTag X Y) M R) : False := by
  obtain ⟨_,l,r,_⟩ := u
  exact p (legal m (carry (l.sound.trans r.sound.symm) v)).1

theorem shrink (p : ¬ Known c X) (n : Y ≠ V)
    (l : Red (J c (pairTag X Y)) R) (r : Red (J c (pairTag X V)) R) :
    Shorten.Smaller Y V R := by
  have ne : pairTag X Y ≠ pairTag X V :=
    fun e => n (separateBox (separateBox e).1).2
  obtain ⟨_,u,f,d⟩ := leave (Links.extract l r) ne
  cases u with
  | start => exact (f rfl).elim
  | first i => exact (apart m p (m.clean i).1 d).elim
  | second i => exact (apart m p (m.clean i).2 d).elim
  | stop =>
    obtain ⟨_,g,h,t⟩ := d
    obtain ⟨_,_,a',b',w'⟩ := joinBox g h
    obtain ⟨_,s,q,x⟩ := TwoImages.Separate.rightBox a' b'
    exact ⟨_,s,q,Nat.lt_trans x (Nat.lt_trans w' t)⟩

theorem others (p : ¬ Known c X) : Infinite (Q c ·ₗ X) := by
  let t := template c X
  refine ⟨Shorten.state t,seed c X,?_⟩
  intro i j e
  by_cases k : i = j
  · exact k
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exfalso
  refine Shorten.separate (b := t) k ?_ l r
  intro u g h
  unfold t at *
  rw [out] at g h
  exact shrink m p (fun v => k (witnessDistinct _ _ (by rw [(app.inj v).2]; exact .refl))) g h

end Duo28
#print axioms Duo28.others

namespace Duo28
open FrontierResearch T Stages LiteralReturn Recurrence RepresentedActions.Tags
open PairedReturn.Read (boxRed)
open Injective (box)
open Shorten (Smaller)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y U V M N L R : Closed} {c : Stages.Data} {k : Nat}
variable {bad : Closed → Prop} {d : Bool}

inductive Paint (c : Stages.Data) (bad : Closed → Prop) : Closed → Bool → Prop where
  | special : Paint c bad a true
  | other : Paint c bad b false
  | aa : Paint c bad (pairTag (A c) (A c)) true
  | ab : Paint c bad (pairTag (A c) (B c)) false
  | repeatX {v : Closed} : bad v → Paint c bad (pairTag v v) true

structure Tape (c : Stages.Data) (bad : Closed → Prop) where
  color : Closed → Bool
  start : color a = true
  stop : color b = false
  number : ∀ {i j}, Beta (last c i) (last c j) → i = j
  pairs : ∀ k, color (entry c k) = color (twice c k)
  print : LiteralReturn.Address → Closed
  stamp : ∀ i, Paint c bad (print i) (color (program c i))
  builds : ∀ i, Dispatch.Builds c i (print i)

def Trouble (c : Stages.Data) (bad : Closed → Prop) (n : Nat) :=
  ∃ x u v, bad x ∧ Red x u ∧ Red (A c) u ∧ Red x v ∧ Red (B c) v ∧ nodes u + nodes v < n

theorem packed (p : Paint c bad X d) (r : Red X R) : ∃ u v, R = box u v := by
  cases p <;> obtain ⟨_,_,e,_⟩ := boxRed r <;> exact ⟨_,_,e⟩

theorem clash (p : Paint c bad X true) (q : Paint c bad Y false)
    (u : Red X R) (v : Red Y R) (lt : nodes R < k) :
    Trouble c bad k ∨ ∃ w, Red (A c) w ∧ Red (B c) w ∧ nodes w < k := by
  cases p <;> cases q <;> obtain ⟨e,_,h,g,t⟩ := joinBox u v <;> try contradiction
  · have eq := h.sound.trans g.sound.symm
    have d := witnessDistinct 0 1 eq
    contradiction
  · obtain ⟨_,l,r,w⟩ := TwoImages.Separate.rightBox h g
    exact .inr ⟨_,l,r,Nat.lt_trans w (Nat.lt_trans t lt)⟩
  · obtain ⟨p,q,e1,i,j⟩ := boxRed h
    obtain ⟨p',q',e2,i',j'⟩ := boxRed g
    obtain ⟨rfl,rfl⟩ := separateBox (e1.symm.trans e2)
    refine .inl ⟨_,_,_,by assumption,i,i',j,j',?_⟩
    rw [e1] at t
    simp only [box,nodes,nodesRen] at t
    omega

variable (t : Tape c bad)
include t

theorem split (h : Links.Vertex c a b X) (r : Red X R) :
    (∃ i y z, X = program c i ∧ R = y ·ₗ z ∧ Red (last c i) z) ∨
    ∃ M, Paint c bad M (t.color X) ∧ Red M R := by
  have prog : ∀ i, Red (program c i) R → (∃ y z, R = y ·ₗ z ∧ Red (last c i) z) ∨
      ∃ M, Paint c bad M (t.color (program c i)) ∧ Red M R := by
    intro i p
    rcases Dispatch.stops (t.builds i) p with w | g
    · exact .inl w
    · exact .inr ⟨_,t.stamp i,g⟩
  cases h with
  | start => exact .inr ⟨_,t.start.symm ▸ Paint.special,r⟩
  | stop => exact .inr ⟨_,t.stop.symm ▸ Paint.other,r⟩
  | first i =>
    rcases prog (i,false) r with ⟨_,_,e,u⟩ | w
    · exact .inl ⟨_,_,_,rfl,e,u⟩
    · exact .inr w
  | second i =>
    rcases prog (i,true) r with ⟨_,_,e,u⟩ | w
    · exact .inl ⟨_,_,_,rfl,e,u⟩
    · exact .inr w

theorem uniform (safe : ¬ Trouble c bad k)
    (early : ∀ {w}, Red (A c) w → Red (B c) w → nodes w < k → False)
    (chain : Links.Chain c a b k X Y) : t.color X = t.color Y := by
  have no : ∀ {P Q W}, Paint c bad P true → Paint c bad Q false →
      Red P W → Red Q W → nodes W < k → False := by
    intro _ _ _ l r g h lt
    obtain ⟨_,p,q,u⟩ := (clash l r g h lt).resolve_left safe
    exact early p q u
  induction chain with
  | refl => rfl
  | link i => exact t.pairs i
  | symm _ p => exact p.symm
  | trans _ _ p q => exact p.trans q
  | join u v l r lt =>
    rcases split t u l with ⟨i,_,_,rfl,f,d⟩ | ⟨_,p,g⟩ <;>
      rcases split t v r with ⟨j,_,_,rfl,f',d'⟩ | ⟨_,q,h⟩
    · have e := (app.inj (f.symm.trans f')).2
      rw [e] at d
      cases t.number (d.sound.trans d'.sound.symm)
      rfl
    · obtain ⟨_,_,e⟩ := packed q h
      cases f.symm.trans e
    · obtain ⟨_,_,e⟩ := packed p g
      cases f'.symm.trans e
    · generalize t.color _ = x at p ⊢
      generalize t.color _ = y at q ⊢
      cases x <;> cases y <;> try rfl
      · exact (no q p h g lt).elim
      · exact (no p q g h lt).elim

theorem earlier {R : Closed} (u : Red (A c) R) (v : Red (B c) R) :
    Trouble c bad (nodes R) := by
  apply Classical.byContradiction
  intro safe
  have early : ∀ {w}, Red (A c) w → Red (B c) w → nodes w < nodes R → False := by
    intro w g h lt
    obtain ⟨x,n,m,f,l,r,p,q,k⟩ := earlier g h
    exact safe ⟨x,n,m,f,l,r,p,q,Nat.lt_trans k lt⟩
  have e := uniform t safe early (Links.extract u v)
  rw [t.start,t.stop] at e
  contradiction
termination_by nodes R

end Duo28
#print axioms Duo28.earlier

namespace Duo28
open FrontierResearch T Stages Recurrence
set_option autoImplicit false
variable {c : Stages.Data} {bad : Closed → Prop} {R : Closed}

def First (c : Stages.Data) (R : Closed) :=
  Red (A c) R ∧ Red (B c) R ∧
  ∀ {w}, Red (A c) w → Red (B c) w → nodes R ≤ nodes w

theorem cost (t : Tape c bad) (p : First c R) :
    ∃ x u v, bad x ∧ Red x u ∧ Red (A c) u ∧ Red x v ∧ Red (B c) v ∧
      nodes u + nodes v < nodes R ∧ ¬ Red u v ∧ ¬ Red v u ∧
      ∀ {w}, Red u w → Red v w → nodes R ≤ nodes w := by
  obtain ⟨x,u,v,h,a,b,d,e,k⟩ := earlier t p.1 p.2.1
  have lower {w} (i : Red u w) (j : Red v w) := p.2.2 (b.trans i) (e.trans j)
  refine ⟨_,_,_,h,a,b,d,e,k,?_,?_,lower⟩
  · intro l
    have := lower l .refl
    omega
  · intro l
    have := lower .refl l
    omega

end Duo28
#print axioms Duo28.cost
```
