# Can any label change at a fixed pending operator? · Lean input

29 December 2026 · [Reproduction](naked-replay.md)

[Proof](naked.md). This is the appended fragment. First reconstruct the [Third11](Third11.md) input. Inspect Quiet.pullRed, recognize, Cold.pulls, Cold.cancel, aligned, agree, detect, identity and atOpen. Full input SHA-256 `17be544208284998c76a92eecc0159b70172378d2befabb58eb8047b9685ec9d`.

SHA-256 `404c02b7c78a0952ec04783175977c6734cb12cd188868bd2e28ef43a887cca7`

```lean
namespace FrontierResearch.Naked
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

open Cloak (run isTall)
open Injective (fst)
open Third (Factors take)
variable {M N P Q : T A} {σ τ : A → T B} {w c k : Closed}

def Quiet (σ : A → T B) := ∀ i, Rigid (σ i) ∧ absHead (σ i) = false

theorem Quiet.upward (v : Quiet σ) : Quiet (up σ) := by
  rintro (_|i)
  · exact ⟨rigidSpine _ 0,rfl⟩
  obtain ⟨r,j⟩ := v i
  constructor
  · intro b h
    obtain ⟨_,u,f⟩ := unrenameStep _ h
    exact f.trans (congrArg _ (r u))
  · rw [up]
    cases e : σ i <;> simp [e,ren,absHead] at j ⊢

theorem Quiet.operator (v : Quiet σ) {b : T (Option B)} (e : sub σ M = lam b) :
    ∃ a, M = lam a := by
  cases M with
  | lam => exact ⟨_,rfl⟩
  | app => cases e
  | var i =>
    have t := (v i).2
    rw [sub] at e
    rw [e] at t
    cases t

/-- The factorization in Probes.pullPar, with any rigid non-abstraction. -/
theorem Quiet.pullPar (h : Quiet σ) {z : T B} (p : Par (sub σ M) z) :
    ∃ n, Par M n ∧ sub σ n = z := by
  induction M generalizing B with
  | var x => exact ⟨_,.refl _,((h x).1 p).symm⟩
  | lam b ih =>
    cases p with
    | lam a =>
      obtain ⟨u,v,w⟩ := ih (h.upward) a
      exact ⟨_,.lam v,congrArg lam w⟩
  | app l r ih jh =>
    rw [sub] at p
    generalize eq : sub σ l = u at p
    cases p with
    | app a b =>
      rw [← eq] at a
      obtain ⟨_,d,v⟩ := ih h a
      obtain ⟨_,f,w⟩ := jh h b
      exact ⟨_,.app d f,by rw [sub,v,w]⟩
    | root a b =>
      obtain ⟨u,rfl⟩ := h.operator eq
      have lp := Par.lam a
      rw [← eq] at lp
      obtain ⟨_,d,v⟩ := ih h lp
      obtain ⟨_,f,w⟩ := jh h b
      cases d with
      | lam dl =>
        have t := T.lam.inj v
        exact ⟨_,.root dl f,by rw [contractSub,w,t]⟩

theorem Quiet.pullRed (h : Quiet σ) {z : T B} (p : Red (sub σ M) z) :
    ∃ n, Red M n ∧ sub σ n = z := by
  generalize e : sub σ M = u at p
  induction p generalizing M with
  | refl => exact ⟨_,.refl,e⟩
  | step p _ ih =>
    rw [← e] at p
    obtain ⟨_,d,v⟩ := Quiet.pullPar h p
    obtain ⟨_,f,w⟩ := ih v
    exact ⟨_,.step d f,w⟩


theorem smaller {l : Nat} (e : ∀ i, nodes (σ i) < l → τ i = σ i) (M : T A)
    (h : nodes (sub σ M) < l) : sub τ M = sub σ M := by
  induction M generalizing B with
  | var i => exact e i h
  | app x y g v =>
    rw [sub,nodes] at h
    rw [sub,sub,g e (by omega),v e (by omega)]
  | lam x g =>
    rw [sub,nodes] at h
    apply congrArg lam
    apply g _ (by omega)
    rintro (_|i) q
    · rfl
    rw [up,nodesRen] at q
    rw [up,up,e i q]

theorem plugQuiet (r : Rigid x) (h : absHead x = false) : Quiet (plug x) := by
  rintro (_|i)
  · exact ⟨r,h⟩
  cases i

#print axioms Quiet.pullRed
#print axioms smaller


def Cold (x : Closed) := ∀ ⦃b : Body⦄, ¬ Red x (lam b)

theorem Cold.notBeta (h : Cold x) {b : Body} (v : Beta x (lam b)) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp v
  obtain ⟨_,rfl,_⟩ := binder r
  exact h l

theorem Cold.move (e : Cold x) (t : Beta y x) : Cold y :=
  fun _ l => e.notBeta (t.symm.trans l.sound)

theorem Cold.pulls (e : Cold (fill y m)) (u : Quiet (plug x)) : Cold (fill x m) := by
  intro b g
  obtain ⟨_,v,k⟩ := u.pullRed g
  obtain ⟨_,rfl⟩ := u.operator k
  exact e (Probes.subRed (plug y) v)

theorem literal (x y : Closed) (v : fill x (m ·ₗ n) = x) : fill y (m ·ₗ n) = x := by
  have e : ∀ i, nodes (plug x i) < nodes x → plug y i = plug x i := by
    rintro (_|i)
    · exact fun h => (Nat.lt_irrefl _ h).elim
    cases i
  have t := congrArg nodes v
  change nodes (sub (plug x) m ·ₗ sub (plug x) n) = nodes x at t
  rw [nodes] at t
  refine Eq.trans ?_ v
  rw [fill,fill,sub,sub,smaller e m (by omega),smaller e n (by omega)]

theorem recognize (u : Rigid x) (k : absHead x = false)
    (l : Beta (fill x q) x) {b : Body} (e : Beta (fill y q) (lam b)) : Red q f := by
  obtain ⟨_,j,i⟩ := churchRosser.mp l
  rw [Rigid.eq u i] at j
  obtain ⟨m,v,d⟩ := (plugQuiet u k).pullRed j
  have z : Cold x := by
    intro w a
    have t := Rigid.eq u a
    rw [←t] at k
    cases k
  cases m with
  | var i =>
    cases i with
    | none => exact v
    | some a => cases a
  | lam => rw [←d] at k; cases k
  | app a c =>
    have p : Red (fill y q) (fill y (a ·ₗ c)) := Probes.subRed _ v
    rw [literal x y d] at p
    exact (z.notBeta (p.sound.symm.trans e)).elim

#print axioms Cold.pulls
#print axioms recognize


theorem Cold.pair (h : Cold x) (u : Red (x ·ₗ y) r) :
    ∃ k w, r = k ·ₗ w ∧ Red x k ∧ Red y w := by
  generalize he : x ·ₗ y = b at u
  induction u generalizing x y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step t _ ih =>
    cases he
    cases t with
    | app k j =>
      obtain ⟨_,_,rfl,u,v⟩ := ih (h.move k.sound.symm) rfl
      exact ⟨_,_,rfl,.step k u,.step j v⟩
    | root => exact (h .refl).elim

theorem Cold.app (h : Cold x) (y : Closed) : Cold (x ·ₗ y) := by
  intro b k
  obtain ⟨_,_,e,_,_⟩ := h.pair k
  cases e

theorem Cold.cancel (h : Cold x) (l : Cold y) (d : Beta (x ·ₗ a) (y ·ₗ b)) :
    Beta x y := by
  obtain ⟨_,u,v⟩ := churchRosser.mp d
  obtain ⟨_,_,rfl,i,_⟩ := h.pair u
  obtain ⟨_,_,e,j,_⟩ := l.pair v
  cases (app.inj e).1
  exact i.sound.trans j.sound.symm

theorem frozen : Cold o := by
  intro b h
  have t := Rigid.eq rigO h
  cases t

theorem readCold (l : Beta (fill (box o s) q) (box o t))
    (d : Quiet (plug x)) : Cold (fst (fill x q)) := by
  have u : Cold (fst (fill (box o s) q)) := frozen.move (Third.firstRead l)
  have e : Cold (fill (box o s) (q ·ₗ K)) := u
  exact Cold.pulls e d

theorem layerAt (h z y : Closed) :
    Beta (take h z y)
      (fst y ·ₗ word h z (take h z y) ·ₗ ring z (word h z (take h z y)) (take h z y)) :=
  (Cloak.goPath false h z y).red.sound

theorem aligned (v : Factors h z g a q) (l : Beta (fill (box o s) q) (box o t))
    (k : Rigid x) (m : absHead x = false) : Beta (fst x) (fst (fill x q)) := by
  have i : Cold x := by
    intro b d
    rw [←Rigid.eq k d] at m
    cases m
  have f : Cold (fst x) := i.app K
  have j : Cold (fst (fill x q)) := readCold l (plugQuiet k m)
  have e := (layerAt _ _ _).symm.trans ((v x).trans (layerAt _ _ _))
  exact Cold.cancel f j (Cold.cancel (Cold.app f _) (Cold.app j _) e)

#print axioms Cold.cancel
#print axioms aligned


variable {d0 : Closed}

def High (w u : Closed) := ∃ a b, Beta u (o ·ₗ w ·ₗ K ·ₗ a ·ₗ b)

theorem height (h z : Closed) (v : Beta (Injective.fst x) (o ·ₗ w ·ₗ K)) :
    High w (take h z x) :=
  ⟨_,_,(Cloak.goPath false h z x).red.sound.trans (.app (.app v .refl) .refl)⟩

theorem width (g : Beta u (o ·ₗ w ·ₗ K)) (l : Red (u ·ₗ a ·ₗ b) r) :
    ∃ k x y, r = k ·ₗ x ·ₗ y ∧ Beta k (o ·ₗ w ·ₗ K) ∧ Red b y := by
  generalize he : u ·ₗ a ·ₗ b = z at l
  induction l generalizing u a b with
  | refl => exact ⟨_,_,_,he.symm,g,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k j =>
      cases k with
      | app m _ =>
        obtain ⟨_,_,_,e,f,h⟩ := ih (m.sound.symm.trans g) rfl
        exact ⟨_,_,_,e,f,.step j h⟩
      | root => exact (Cloak.noTallLam (x := _) ⟨_,_,g⟩ .refl).elim

theorem apartAny (l : High w x) (q : Tall y) (d : Beta x y) : False := by
  obtain ⟨_,_,g⟩ := l
  obtain ⟨_,_,k⟩ := q
  obtain ⟨_,a,b⟩ := churchRosser.mp ((g.symm.trans d).trans k)
  obtain ⟨_,_,e,_,_⟩ := headOnly _ _ b
  cases e
  obtain ⟨_,_,_,f,r,_⟩ := width (u := (o ·ₗ w ·ₗ K)) .refl a
  cases (app.inj (app.inj f).1).1
  exact CurryRow.tallNe ⟨_,_,r⟩ .refl

theorem cantAny (d : Checks u) (l : Beta u (o ·ₗ w ·ₗ K ·ₗ a)) : False := by
  have b : High w I := ⟨_,_,(d (var none)).symm.trans (Beta.app l .refl)⟩
  obtain ⟨_,_,g⟩ := b
  obtain ⟨_,i,r⟩ := churchRosser.mp g
  obtain ⟨_,h,_⟩ := binder i
  obtain ⟨_,_,_,e,_,_⟩ := width (u := (o ·ₗ w ·ₗ K)) .refl r
  cases h.symm.trans e


theorem atMostOne (p : High w x) (q : High d0 x) : Beta w d0 := by
  obtain ⟨_,_,p⟩ := p
  obtain ⟨_,_,q⟩ := q
  obtain ⟨_,l,r⟩ := churchRosser.mp (p.symm.trans q)
  obtain ⟨_,_,_,e,u,_⟩ := width (u := o ·ₗ w ·ₗ K) .refl l
  obtain ⟨_,_,_,f,v,_⟩ := width (u := o ·ₗ d0 ·ₗ K) .refl r
  cases (app.inj (app.inj (e.symm.trans f)).1).1
  obtain ⟨_,g,h⟩ := churchRosser.mp (u.symm.trans v)
  obtain ⟨_,_,rfl,i,_⟩ := headOnly _ _ g
  obtain ⟨_,_,c,j,_⟩ := headOnly _ _ h
  cases (app.inj (app.inj c).1).2
  exact i.sound.trans j.sound.symm

theorem avoid (x : Closed) : ∃ w, (w = I ∨ w = o) ∧ ¬ High w x := by
  by_cases d : High I x
  · exact ⟨o,.inr rfl,fun v => CurryRow.Iapart (atMostOne d v)⟩
  exact ⟨I,.inl rfl,d⟩

#print axioms height
#print axioms apartAny
#print axioms avoid

def Early (s r : Closed) := ∃ k w, r = k ·ₗ w ∧ Checks k ∧ Red s w

def Late (w h z s r : Closed) := ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u (o ·ₗ w ·ₗ K) ∧
  Red (ring z (word h z (take h z s)) (take h z s)) p

theorem sides (v : Beta (Injective.fst s) (o ·ₗ w ·ₗ K)) (l : Red (take h z s) r) : Early s r ∨ Late w h z s r := by
  rcases beforeRoot (.step (Cloak.goStep false h z) .refl)
      (Cloak.jobStep false h z s) l with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (Cloak.checkRun _ _ _),d⟩
  exact .inr (width v u)

theorem mix (d : Early s r) (j : Late w h z t r) : False := by
  obtain ⟨_,_,rfl,u,_⟩ := d
  obtain ⟨_,_,_,e,w,_⟩ := j
  cases (app.inj e).1
  exact cantAny u (.app w .refl)

theorem pairDown (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w ·ₗ K)) (c0 : Beta (Injective.fst t) (o ·ₗ w ·ₗ K))
    (l : Red (take h z s) r) (j : Red (take g a t) r) :
    Beta s t ∨ Drop (take h z s) (take g a t) r := by
  rcases sides b0 l with v|v
  · rcases sides c0 j with w|w
    · obtain ⟨_,_,rfl,_,p⟩ := v
      obtain ⟨_,_,i,_,q⟩ := w
      cases (app.inj i).2
      exact .inl (p.sound.trans q.sound.symm)
    exact (mix v w).elim
  rcases sides c0 j with w|w
  · exact (mix w v).elim
  obtain ⟨_,_,_,rfl,_,u⟩ := v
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
  · exact (apartAny (height _ _ b0) f (p.trans q)).elim
  obtain ⟨_,_,u⟩ := height h z b0
  exact (d ⟨_,_,(p.trans q).symm.trans u⟩).elim

theorem tighter {r : Closed} (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w ·ₗ K)) (c0 : Beta (Injective.fst t) (o ·ₗ w ·ₗ K))
    (l : Red (take h z s) r) (j : Red (take g a t) r) : Beta s t := by
  rcases pairDown d e b0 c0 l j with p|⟨_,v,w,k⟩
  · exact p
  exact tighter d e b0 c0 v w
termination_by bsize r
decreasing_by exact k

theorem agree (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w ·ₗ K)) (c0 : Beta (Injective.fst t) (o ·ₗ w ·ₗ K)) (k : Beta (take h z s) (take g a t)) :
    Beta s t := by
  obtain ⟨_,l,j⟩ := churchRosser.mp k
  exact tighter d e b0 c0 l j


#print axioms agree


theorem probeRigid (v : Rigid w) : Rigid (o ·ₗ w) := by
  intro t p
  cases p with
  | app a b => rw [rigO a,v b]

theorem detect (v : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (k : Rigid w) (b : ¬ High w a) :
    Red q f := by
  have u := aligned v l (probeRigid k) rfl
  have j := agree b e (s := o ·ₗ w) .refl u.symm (v _)
  exact recognize (probeRigid k) rfl j.symm l

theorem identity (v : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) : Red q f := by
  obtain ⟨_,rfl|rfl,n⟩ := avoid a
  · exact detect v e l (normalRigid rfl) n
  exact detect v e l rigO n

theorem same (v : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) : Beta s t := by
  have u : Red (fill (box o s) q) (box o s) :=
    Probes.subRed _ (identity v e l)
  exact (project (u.sound.symm.trans l)).2

theorem atOpen (d : Beta (p ·ₗ q) (Relay.gate false z h))
    (v : Beta p (ren some (run false g a))) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) : Red q f ∧ Beta s t :=
  ⟨identity (Third.fromOpen d v) e l,same (Third.fromOpen d v) e l⟩

#print axioms detect
#print axioms identity
#print axioms same
#print axioms atOpen

end FrontierResearch.Naked
```
