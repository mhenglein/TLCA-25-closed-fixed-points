"""Emit an exploratory exact-endpoint test for stdin, no files in formal/."""

print(r"""import FrontierResearch.Stages

/- Can a pending recursive call and an exposed root-active term have a
   common reduct without a smaller payload comparison? No. -/
namespace FrontierResearch.Encoded
open T Factor Recurrence WeakHead
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}
def w (m : T A) := ren some m
def z : T (Option A) := var none
def box (l t i g r : T A) : T A :=
  lam (z ·ₗ w l ·ₗ w t ·ₗ w i ·ₗ w g ·ₗ w r)
def body (l t i g r : T A) : T A :=
  g ·ₗ g ·ₗ box l t i g (l ·ₗ l ·ₗ t ·ₗ i ·ₗ g ·ₗ r)
def one (l t i g : T A) := lam (body (w l) (w t) (w i) (w g) z)
def two (l t i : T A) := lam (one (w l) (w t) (w i) z)
def three (l t : T A) := lam (two (w l) (w t) z)
def four (l : T A) := lam (three (w l) z)
def L : Closed := lam (four z)
def arm (g : T A) : T A := lam (w g ·ₗ w g ·ₗ z)
def G : Closed := lam (arm z)
def F (t : Closed) := lam (w G ·ₗ w G ·ₗ box (w L) (w t) (w ident) (w G) z)
def R (t : Closed) := L ·ₗ L ·ₗ t ·ₗ ident ·ₗ G
def S0 (t x : Closed) := R t ·ₗ pack x
def out (t x : Closed) := G ·ₗ G ·ₗ box L t ident G x

theorem boxSub (ρ : A → T B) (l t i g r : T A) :
    sub ρ (box l t i g r) =
      box (sub ρ l) (sub ρ t) (sub ρ i) (sub ρ g) (sub ρ r) := by
  simp only [box,z,w,sub,up,BohmSeed.shift]

theorem bodySub (ρ : A → T B) (l t i g r : T A) :
    sub ρ (body l t i g r) =
      body (sub ρ l) (sub ρ t) (sub ρ i) (sub ρ g) (sub ρ r) := by
  simp only [body,boxSub,sub]

theorem oneSub (ρ : A → T B) (l t i g : T A) :
    sub ρ (one l t i g) = one (sub ρ l) (sub ρ t) (sub ρ i) (sub ρ g) := by
  simp only [one,z,w,sub,bodySub,up,BohmSeed.shift]

theorem twoSub (ρ : A → T B) (l t i : T A) :
    sub ρ (two l t i) = two (sub ρ l) (sub ρ t) (sub ρ i) := by
  simp only [two,z,w,sub,oneSub,up,BohmSeed.shift]

theorem threeSub (ρ : A → T B) (l t : T A) :
    sub ρ (three l t) = three (sub ρ l) (sub ρ t) := by
  simp only [three,z,w,sub,twoSub,up,BohmSeed.shift]

theorem fourSub (ρ : A → T B) (l : T A) :
    sub ρ (four l) = four (sub ρ l) := by
  simp only [four,z,w,sub,threeSub,up,BohmSeed.shift]

theorem openR (t : Closed) : Path (R t) (one L t ident G) := by
  unfold R
  apply Path.step (.left (.left (.left (.root (b := four z)))))
  simp only [fourSub,sub,z,plug]
  unfold four
  apply Path.step (.left (.left .root))
  simp only [threeSub,sub,z,w,plug,cancel]
  unfold three
  apply Path.step (.left .root)
  simp only [twoSub,sub,z,w,plug,cancel]
  unfold two
  apply Path.step .root
  simp only [oneSub,sub,z,w,plug,cancel]
  exact .refl

theorem last (t x : Closed) : WeakHead.Head (one L t ident G ·ₗ pack x)
    (out t (S0 t x)) := by
  unfold one
  apply Stages.fire
  simp only [bodySub,sub,w,z,plug,cancel]
  rfl

theorem start (t x : Closed) : WeakHead.Head (F t ·ₗ x) (out t x) := by
  unfold F
  apply Stages.fire
  simp only [sub,boxSub,w,z,plug,cancel]
  rfl

theorem fixed (t x : Closed) : Fixed (F t) (S0 t x) := by
  have h := (Stages.left (openR t) (pack x)).trans (.step (last t x) .refl)
  exact (start t (S0 t x)).par.sound.trans h.red.sound.symm

variable {c d t u m n x y : Closed}

def Orbit (c m : Closed) := m = G ·ₗ G ·ₗ c ∨ m = arm G ·ₗ c

theorem next (h : Orbit c m) (a : WeakHead.Head m n) : Orbit c n := by
  rcases h with rfl | rfl
  · exact .inr (a.det (.left .root))
  · exact .inl (a.det .root)

theorem walk (p : Path m n) (h : Orbit c m) : Orbit c n := by
  induction p with
  | refl => exact h
  | step a _ ih => exact ih (next h a)

theorem opens {l : Closed} (e : Beta l (arm G)) :
    ∃ a, Red l (lam a) := by
  obtain ⟨_,k,r⟩ := churchRosser.mp e
  obtain ⟨a,rfl,_⟩ := Shorten.binder r
  exact ⟨_,k⟩

theorem read (h : Red (G ·ₗ G ·ₗ c) m) :
    ∃ l v, m = l ·ₗ v ∧ Red c v ∧ ∃ a, Red l (lam a) := by
  obtain ⟨_,p,b⟩ := factor h
  rcases walk p (show Orbit c _ from .inl rfl) with rfl | rfl
  · cases b with
    | app u v => exact ⟨_,_,rfl,v,opens (u.red.sound.symm.trans Beta.root)⟩
  · cases b with
    | app u v => exact ⟨_,_,rfl,v,opens u.red.sound.symm⟩

def RootActive (p : Closed) :=
  ∀ m, Red p m → ∃ a v, Red m (lam a ·ₗ v)

theorem rootActive (t x : Closed) : RootActive (F t ·ₗ x) := by
  intro m h
  rcases Shorten.expose (start t x) h with b | r
  · cases b with | app u v =>
      cases u
      exact ⟨_,_,.refl⟩
  · obtain ⟨_,_,rfl,_,_,k⟩ := read r
    exact ⟨_,_,k.app .refl⟩

/-- Keep the first four fields in the extended scope. -/
def tailBox (l t i g : T (Option Empty)) (x : Closed) : Closed :=
  lam (z ·ₗ l ·ₗ t ·ₗ i ·ₗ g ·ₗ w x)

theorem tailStep {l t i g : T (Option Empty)} (h : Par (tailBox l t i g x) m) :
    ∃ l' t' i' g' y, Par x y ∧ m = tailBox l' t' i' g' y := by
  cases h with | lam a =>
    cases a with | app a b =>
      cases a with | app a _ =>
        cases a with | app a _ =>
          cases a with | app a _ =>
            cases a with | app a _ =>
              cases a
              obtain ⟨_,p,rfl⟩ := unrenameStep x b
              exact ⟨_,_,_,_,_,p,rfl⟩

def Field (x m : Closed) :=
    ∃ l t i g y, Red x y ∧ m = tailBox l t i g y

theorem tailRed {l t i g : T (Option Empty)} (h : Red (tailBox l t i g x) m) :
    Field x m := by
  generalize e : tailBox l t i g x = a at h
  induction h generalizing l t i g x with
  | refl => exact ⟨_,_,_,_,_,.refl,e.symm⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨_,_,_,_,_,p,rfl⟩ := tailStep a
    obtain ⟨_,_,_,_,_,q,rfl⟩ := ih rfl
    exact ⟨_,_,_,_,_,.step p q,rfl⟩

theorem recover (h : Red (out t x) m) : ∃ l v, m = l ·ₗ v ∧ Field x v := by
  obtain ⟨_,_,rfl,k,_⟩ := read h
  exact ⟨_,_,rfl,tailRed k⟩

theorem shrink (a : Red (out t x) m) (b : Red (out u y) m) :
    ∃ z, Red x z ∧ Red y z ∧ nodes z < nodes m := by
  obtain ⟨_,_,rfl,_,_,_,_,_,k,rfl⟩ := recover a
  obtain ⟨_,_,e,_,_,_,_,_,v,rfl⟩ := recover b
  have eq := (app.inj (lam.inj (app.inj e).2)).2
  have d := congrArg (sub (plug ident)) eq
  simp only [w,cancel] at d
  cases d
  exact ⟨_,k,v,by simp only [nodes,tailBox,w,nodesRen]; omega⟩

theorem operatorInjective (e : Beta (F t ·ₗ x) (F u ·ₗ y)) : Beta x y := by
  obtain ⟨_,a,b⟩ := churchRosser.mp
    ((start t x).par.sound.symm.trans (e.trans (start u y).par.sound))
  obtain ⟨_,k,v,_⟩ := shrink a b
  exact churchRosser.mpr ⟨_,k,v⟩

def Pending (x m : Closed) := ∃ l v, Red x v ∧ m = l ·ₗ pack v

theorem peel (a : Red (S0 t x) m) :
    Pending x m ∨ Red (out t (S0 t x)) m := by
  obtain ⟨_,p,b⟩ := factor a
  obtain ⟨_,tr⟩ := Stages.count p
  rcases Stages.cut (openR t) tr with ⟨_,rfl,_⟩ | ⟨_,_,q⟩
  · cases b with
    | app _ v =>
      obtain ⟨_,k,rfl⟩ := packRed _ v
      exact .inl ⟨_,_,k,rfl⟩
  · have r := b.red
    have w : ∀ {j d p}, Stages.Trace j d p → Red p m → Red d m := by
      intro j d p f s
      induction f with
      | refl => exact s
      | step a _ ih => exact .step a.par (ih s)
    have h := w q r
    simp only [bodySub,sub,Encoded.w,z,plug,cancel] at h
    exact .inr h

theorem disjoint (a : Pending x m) (b : Red (out u y) m) : False := by
  obtain ⟨_,_,_,rfl⟩ := a
  obtain ⟨_,_,e,_,_,_,_,_,_,rfl⟩ := recover b
  cases (app.inj (lam.inj (app.inj e).2)).1

theorem common {m : Closed} (a : Red (S0 t x) m) (b : Red (S0 u y) m) : Beta x y := by
  rcases peel a with k | k <;> rcases peel b with v | v
  · obtain ⟨_,_,r,rfl⟩ := k
    obtain ⟨_,_,s,e⟩ := v
    have d := congrArg (sub (plug ident)) (app.inj (lam.inj (app.inj e).2)).2
    rw [cancel,cancel] at d
    cases d
    exact churchRosser.mpr ⟨_,r,s⟩
  · exact (disjoint k v).elim
  · exact (disjoint v k).elim
  · obtain ⟨_,l,r,h⟩ := shrink k v
    exact common l r
termination_by nodes m

theorem injective (e : Beta (S0 t x) (S0 u y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact common l r

theorem kernel (t x y : Closed) : Beta (S0 t x) (S0 t y) ↔ Beta x y :=
  ⟨injective, fun e => Beta.app .refl (packCongr e)⟩

theorem hidden (t x : Closed) : RootActive (S0 t x) := by
  intro m h
  obtain ⟨_,l,r⟩ := churchRosser.mp ((fixed t x).trans h.sound)
  obtain ⟨_,_,k⟩ := rootActive t _ _ l
  exact ⟨_,_,r.trans k⟩

#print axioms hidden
#print axioms fixed
#print axioms rootActive
#print axioms operatorInjective
#print axioms injective
#print axioms kernel
end FrontierResearch.Encoded
""")
