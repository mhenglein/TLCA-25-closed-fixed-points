# Can the two probe programs be chosen independently? · Lean input

29 December 2026 · [Reproduction](reverse-replay.md)

[Proof](reverse.md). This is the appended fragment. First reconstruct the [Naked6](Naked6.md) input. Inspect Keeps, pending, pairDown, tight, single, test, varying and escape. Full input SHA-256 `ad1ac7bfb7c12f1d4ff23d73e784bc4367423192c20994d9ed862e50d5a6a12a`.

SHA-256 `e9991ba60ecd0fc39f0464520f89bdc5f2732821ecd8d14110c8656e9f49f2a0`

```lean
namespace FrontierResearch.Switchback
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

open Third (take)
open Naked (High Early Cold)
open Cloak (run isTall)
open Injective (fst)
variable {w k : Closed}

def Tail (w X r : Closed) := ∃ i b p z a,
  r = i ·ₗ b ·ₗ p ∧ Beta i (o ·ₗ w ·ₗ K) ∧ Red (ring z a X) p

def Keeps (w k s : Closed) :=
  (∃ x y, Beta (k ·ₗ s) (fst s ·ₗ x ·ₗ y)) ∧
  (Beta (fst s) (o ·ₗ w ·ₗ K) → ∀ r, Red (k ·ₗ s) r → Early s r ∨ Tail w (k ·ₗ s) r)

theorem level (d : Keeps w u s) (v : Beta (fst s) (o ·ₗ w ·ₗ K)) :
    High w (u ·ₗ s) := by
  obtain ⟨_,_,e⟩ := d.1
  exact ⟨_,_,e.trans (.app (.app v .refl) .refl)⟩

theorem pending (w h z s : Closed) (j : Bool) : Keeps w (run j h z) s := by
  refine ⟨⟨_,_,(Cloak.goPath j h z s).red.sound⟩,?_⟩
  intro b r l
  rcases beforeRoot (.step (Cloak.goStep j h z) .refl)
      (Cloak.jobStep j h z s) l with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (Cloak.checkRun _ _ _),d⟩
  obtain ⟨_,_,_,i,f,g⟩ := Naked.width b u
  exact .inr ⟨_,_,_,_,_,i,f,g⟩

theorem pairDown (v0 : Keeps w u s) (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w ·ₗ K)) (c0 : Beta (Injective.fst t) (o ·ₗ w ·ₗ K))
    (l : Red (u ·ₗ s) r) (j : Red (take g a t) r) :
    Beta s t ∨ Drop (u ·ₗ s) (take g a t) r := by
  rcases v0.2 b0 _ l with v|v
  · rcases Naked.sides c0 j with w|w
    · obtain ⟨_,_,rfl,_,p⟩ := v
      obtain ⟨_,_,i,_,q⟩ := w
      cases (app.inj i).2
      exact .inl (p.sound.trans q.sound.symm)
    exact (Naked.mix v w).elim
  rcases Naked.sides c0 j with w|w
  · obtain ⟨_,_,rfl,i,_⟩ := w
    obtain ⟨_,_,_,_,_,x,y,_⟩ := v
    cases (app.inj x).1
    exact (Naked.cantAny i (.app y .refl)).elim
  obtain ⟨_,_,_,_,_,rfl,_,u⟩ := v
  obtain ⟨_,_,_,i,_,k⟩ := w
  cases (app.inj i).2
  rw [ringClosed] at u k
  obtain ⟨_,_,c,m,n,b⟩ := closedTwoListLook _ _ _ _ _ u k
  rcases c with rfl|c
  · exact .inr ⟨_,m,n,by simp only [bsize]; omega⟩
  have f : Tall (word g a (take g a t)) := by
    have q := isTall (beginStream e) a (take g a t)
    rw [beginFill] at q
    exact q
  have p := m.sound.trans n.sound.symm
  rcases listed _ _ _ c with q|q
  · exact (Naked.apartAny (level v0 b0) f (p.trans q)).elim
  obtain ⟨_,_,u⟩ := level v0 b0
  exact (d ⟨_,_,(p.trans q).symm.trans u⟩).elim


theorem tight {r : Closed} (v : Keeps w u s) (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (fst s) (o ·ₗ w ·ₗ K)) (c0 : Beta (fst t) (o ·ₗ w ·ₗ K))
    (l : Red (u ·ₗ s) r) (j : Red (take g a t) r) : Beta s t := by
  rcases pairDown v d e b0 c0 l j with p|⟨_,l',j',k⟩
  · exact p
  exact tight v d e b0 c0 l' j'
termination_by bsize r
decreasing_by exact k

#print axioms pending
#print axioms tight


def rawTest (h z : Closed) (q : Body) (w : Closed) :=
  ∃ k, Keeps w k (fill (o ·ₗ w) q) ∧ Beta (k ·ₗ fill (o ·ₗ w) q) (take h z (o ·ₗ w))

theorem single (v : rawTest h z q w) (d : Chooses h)
    (l : Beta (fill (box o s) q) (box o t)) (r : Rigid w) (n : ¬ High w z) : Red q f := by
  obtain ⟨k,u,b⟩ := v
  obtain ⟨_,_,p⟩ := u.1
  have i : Cold (fst (o ·ₗ w)) := (Naked.frozen.app _).app _
  have j : Cold (fst (fill (o ·ₗ w) q)) := Naked.readCold l (Naked.plugQuiet (Naked.probeRigid r) rfl)
  have x := p.symm.trans (b.trans (Naked.layerAt _ _ _))
  have a : Beta (fst (fill (o ·ₗ w) q)) (o ·ₗ w ·ₗ K) := Cold.cancel j i (Cold.cancel (j.app _) (i.app _) x)
  obtain ⟨_,c,g⟩ := churchRosser.mp b
  exact Naked.recognize (Naked.probeRigid r) rfl (tight u n d a .refl c g) l

def Fits (p q : Body) (w : Closed) :=
  ∃ k, Beta (fill (o ·ₗ w) p) k ∧ Keeps w k (fill (o ·ₗ w) q)
def Real (p : Body) (w : Closed) :=
  ∃ j g a, Beta (fill (o ·ₗ w) p) (run j g a)

theorem fitsReal (v : Real p w) : Fits p q w := by
  obtain ⟨j,g,a,e⟩ := v
  exact ⟨_,e,pending _ _ _ _ _⟩

theorem test (v : Beta (p ·ₗ q) (Relay.gate false z h)) (a : Fits p q w) :
    rawTest h z q w := by
  obtain ⟨k,m,n⟩ := a
  refine ⟨_,n,?_⟩
  have u := Twin.betaSub (plug (o ·ₗ w)) v
  change Beta (fill (o ·ₗ w) p ·ₗ fill (o ·ₗ w) q) (fill (o ·ₗ w) (Relay.gate false z h)) at u
  rw [Relay.gateAt] at u
  exact (Beta.app m.symm .refl).trans u

theorem varying (v : Beta (p ·ₗ q) (Relay.gate false z h)) (d : Chooses h)
    (l : Beta (fill (box o s) q) (box o t)) (a : Real p I) (b : Real p o) :
    Red q f ∧ Beta s t := by
  have k : Red q f := by
    obtain ⟨_,rfl|rfl,n⟩ := Naked.avoid z
    · exact single (test v (fitsReal a)) d l (normalRigid rfl) n
    exact single (test v (fitsReal b)) d l rigO n
  have m : Red (fill (box o s) q) (box o s) := Probes.subRed _ k
  exact ⟨k,(project (m.sound.symm.trans l)).2⟩

theorem escape (v : Beta (p ·ₗ q) (Relay.gate false z h)) (d : Chooses h)
    (l : Beta (fill (box o s) q) (box o t)) (e : ¬ Beta s t)
    (r : Rigid w) (a : Fits p q w) : High w z := by
  apply Classical.byContradiction
  intro n
  have k := single (test v a) d l r n
  have m : Red (fill (box o s) q) (box o s) := Probes.subRed _ k
  exact e (project (m.sound.symm.trans l)).2

#print axioms single
#print axioms varying
#print axioms escape

end FrontierResearch.Switchback
```
