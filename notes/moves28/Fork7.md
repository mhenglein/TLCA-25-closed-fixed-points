# Which copy of the input supplies the surviving head? · Lean input

29 December 2026 · [Reproduction](split-replay.md)

[Proof](split.md). This is the appended fragment. First reconstruct the [Switchback3](Switchback3.md) input. Inspect replaceFirst, badOrigin, liftHead, wrong, emerge, recolor, peel and first. Full input SHA-256 `14fdda25c7eac718b2b48c81e5ab27f65383936d5b3578506d63d8f09bbf3f83`.

SHA-256 `c24ad24c96d457617ded4320ae0211e0090847b5f084d14d4e738b58bbaf917f`

```lean
namespace FrontierResearch.Fork
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Checks run alternative noTallLam)
open Injective (box fst)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h g u v x y a b r z t s : Closed} {m n l p q : Body}
  {i j : Bool}

theorem replaceFirst (p : Body) (u : Body) (t : Closed)
    (d : Red (p ·ₗ box o (ren some t)) (f ·ₗ K ·ₗ m ·ₗ n)) :
    ∃ b c, Red (p ·ₗ box u (ren some t)) (f ·ₗ K ·ₗ b ·ₗ c) := by
  let E := ren some p ·ₗ box (var none) (ren some (ren some t))
  have e (v : Body) : sub (plug v) E = p ·ₗ box v (ren some t) := by
    rw [show E = _ from rfl,sub,Injective.subBox,cancel,cancel]
    rfl
  rw [← e] at d ⊢
  have g : Probes.inert (plug (o : Body)) := by
    rintro (_|i)
    · exact .inr rfl
    · exact .inl ⟨_,rfl⟩
  obtain ⟨w,j,l⟩ := Probes.pullRed g d
  cases w with
  | var i => cases i <;> cases l
  | lam => cases l
  | app w c =>
    have k := (app.inj l).1
    cases w with
    | var i => cases i <;> cases k
    | lam => cases k
    | app w b =>
      have h := (app.inj k).1
      have g : ∀ i, nodes (plug (o : Body) i) < nodes (o : Body) → plug u i = plug o i := by
        rintro (_|i) l
        · exact (Nat.lt_irrefl _ l).elim
        · rfl
      have v := Naked.smaller g w (by rw [h]; decide)
      have d' := Probes.subRed (plug u) j
      change Red (sub (plug u) E) (sub (plug u) w ·ₗ sub (plug u) b ·ₗ sub (plug u) c) at d'
      rw [v,h] at d'
      exact ⟨_,_,d'⟩

theorem badOrigin (d : Beta (p ·ₗ ren some (box o t)) (f ·ₗ K ·ₗ m ·ₗ n))
    (l : Checks (fill (box o s) p)) : False := by
  obtain ⟨_,u,v⟩ := churchRosser.mp d
  obtain ⟨_,_,rfl⟩ := Relay.three v
  have e : ren some (box o t) = box o (ren some t) := by
    rw [BohmSeed.renAsSub,Injective.subBox,←BohmSeed.renAsSub,←BohmSeed.renAsSub]
    rfl
  rw [e] at u
  obtain ⟨a,b,c⟩ := replaceFirst p alternative t u
  have j := Probes.subRed (plug (box o s)) c
  rw [sub,Injective.subBox,cancel] at j
  have k : Beta (box o s ·ₗ K ·ₗ fill (box o s) a ·ₗ fill (box o s) b) I :=
    j.sound.symm.trans (l (ren some t))
  exact noTallLam ⟨_,_,.app (.app (Injective.fstBox _ _) .refl) .refl⟩ k

#print axioms replaceFirst
#print axioms badOrigin


def joinVar (_ : Bool) : Option Empty := none
def two (p q : Body) := ren (fun _ => false) p ·ₗ ren (fun _ => true) q
def hand (x y : T A) : Bool → T A
  | false => x
  | true => y

theorem joinOne (m : Body) (b : Bool) : ren joinVar (ren (fun _ => b) m) = m := by
  rw [renRen,BohmSeed.renAsSub]
  have e : (fun i : Option Empty => var (joinVar ((fun _ : Option Empty => b) i))) = var := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  rw [e,subId]

theorem diagonal (p q : Body) : ren joinVar (two p q) = p ·ₗ q := by
  rw [two,ren,joinOne,joinOne]

def value (x : T A) (_ : Option Empty) := x

theorem feed (m : Body) (b : Bool) (x y : T A) :
    sub (hand x y) (ren (fun _ => b) m) = sub (value (hand x y b)) m := by
  rw [subRen]
  rfl

theorem off (p q : Body) (x : Closed) :
    sub (hand f (ren some x)) (two p q) = p ·ₗ ren some (fill x q) := by
  rw [two,sub,feed,feed,hand,hand,fill,renSub]
  have l : value f = var := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  have r : value (ren some x) = fun i => ren some (plug x i) := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  rw [l,r,subId]

theorem other (p q : Body) (x : Closed) :
    sub (hand (ren some x) f) (two p q) = ren some (fill x p) ·ₗ q := by
  rw [two,sub,feed,feed,hand,hand,fill,renSub]
  have l : value f = var := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  have r : value (ren some x) = fun i => ren some (plug x i) := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  rw [l,r,subId]

theorem both (p q : Body) (x y : Closed) :
    sub (hand x y) (two p q) = fill x p ·ₗ fill y q := by
  have k (z : Closed) : value z = plug z := by
    funext i; cases i with
    | none => rfl
    | some i => cases i
  rw [two,sub,feed,feed,hand,hand,k,k]
  rfl

theorem liftHead {w : T Bool} (k : ren joinVar w = f ·ₗ K ·ₗ m ·ₗ n) :
    ∃ i a b, w = var i ·ₗ K ·ₗ a ·ₗ b := by
  cases w with
  | app w b =>
    have l := (app.inj k).1
    cases w with
    | app w a =>
      have t := (app.inj l).1
      cases w with
      | app w u =>
        obtain ⟨e,g⟩ := app.inj t
        have r : u = K := by
          cases u with
          | lam v =>
            have c := lam.inj g
            cases v with
            | lam x =>
              have c' := lam.inj c
              cases x with
              | var i =>
                cases i with
                | none => cases c'
                | some i => cases i <;> first | rfl | cases c'
              | _ => cases c'
            | _ => cases c
          | _ => cases g
        cases w with
        | var i => exact ⟨i,a,b,by rw [r]⟩
        | _ => cases e
      | _ => cases t
    | _ => cases l
  | _ => cases k

#print axioms liftHead


def mark (i : Bool) (a b : T Bool) : T Bool := var i ·ₗ K ·ₗ a ·ₗ b

theorem wrong (l : Checks (fill (box o s) p)) (e : Beta (fill (box o s) q) (box o t))
    {c d : T Bool} (k : Red (two p q) (mark false c d)) : False := by
  let σ := hand f (ren some (box o s))
  have v := Probes.subRed σ k
  rw [show σ = _ from rfl,off] at v
  have b : Beta (p ·ₗ ren some (box o t)) (f ·ₗ K ·ₗ sub σ c ·ₗ sub σ d) :=
    (Beta.app .refl (weaken e.symm some)).trans v.sound
  exact badOrigin b l

theorem emerge (d : Beta (p ·ₗ q) (Relay.gate i z h))
    (l : Checks (fill (box o s) p)) (e : Beta (fill (box o s) q) (box o t)) :
    ∃ c b, Red (two p q) (mark true c b) ∧ Red (Relay.gate i z h) (ren joinVar (mark true c b)) := by
  have r := (Cloak.goPath i (ren some h) (ren some z) f).red
  obtain ⟨_,u,v⟩ := churchRosser.mp (d.trans r.sound)
  obtain ⟨_,_,rfl⟩ := Relay.three v
  rw [←diagonal] at u
  obtain ⟨w,j,k⟩ := unrename _ u
  obtain ⟨b,c,a,rfl⟩ := liftHead k.symm
  cases b with
  | false => exact (wrong l e j).elim
  | true =>
    refine ⟨c,a,j,?_⟩
    rw [mark,←k]
    exact r.trans v

theorem recolor (d : Beta (p ·ₗ q) (Relay.gate i z h))
    (l : Beta (fill (box o s) p) (run j g a)) (e : Beta (fill (box o s) q) (box o t))
    (y : Closed) :
    ∃ c b, Red (Relay.gate i z h) (ren joinVar (mark true c b)) ∧
      Beta (run j g a ·ₗ fill y q) (sub (hand (box o s) y) (mark true c b)) := by
  obtain ⟨c,b,u,v⟩ := emerge d (Cloak.switchCheck l (Cloak.checkRun _ _ _)) e
  have w := Probes.subRed (hand (box o s) y) u
  rw [both] at w
  exact ⟨c,b,v,(Beta.app l.symm .refl).trans w.sound⟩

#print axioms wrong
#print axioms emerge
#print axioms recolor


theorem peel {v w : Body} (d : Red (m ·ₗ n ·ₗ l) (f ·ₗ K ·ₗ v ·ₗ w))
    (k : ∀ b, ¬ Red m (lam b)) : Red m (f ·ₗ K) := by
  generalize he : m ·ₗ n ·ₗ l = b at d
  generalize he' : f ·ₗ K ·ₗ v ·ₗ w = b' at d
  induction d generalizing m n l with
  | refl =>
    cases (app.inj (app.inj (he.trans he'.symm)).1).1
    exact .refl
  | step t _ ih =>
    cases he
    cases t with
    | app j _ =>
      cases j with
      | app a _ => exact .step a (ih (fun b u => k b (.step a u)) rfl he')
      | root => exact (k _ .refl).elim

theorem first (d : Beta (p ·ₗ q) (Relay.gate i z h))
    (l : Beta (fill (box o s) p) (run j g a)) (e : Beta (fill (box o s) q) (box o t)) :
    Red (fst q) (fst f) := by
  obtain ⟨c,b,u,_⟩ := emerge d (Cloak.switchCheck l (Cloak.checkRun _ _ _)) e
  let σ := hand (ren some (box o s)) f
  have v := Probes.subRed σ u
  rw [show σ = _ from rfl,other] at v
  have j' := weaken l some
  rw [Relay.renRun] at j'
  have w := (Cloak.goPath j (ren some g) (ren some a) q).red.sound.symm.trans
    ((Beta.app j'.symm .refl).trans v.sound)
  obtain ⟨_,u',v'⟩ := churchRosser.mp w
  have v'' : Red (f ·ₗ K ·ₗ sub σ c ·ₗ sub σ b) _ := v'
  obtain ⟨_,_,rfl⟩ := Relay.three v''
  apply peel u'
  intro b g
  have u := Probes.subRed (plug (box o s)) g
  exact Naked.frozen.move (Third.firstRead e) u

#print axioms first

end FrontierResearch.Fork
```
