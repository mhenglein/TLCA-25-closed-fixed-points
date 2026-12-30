# TapeTerms.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Separate.lean, §31. Check the actual moving example.
   The fixed set is counted by a separating family. Deterministic
   root ranks are not needed for this particular count. -/
namespace Geometry.TapeTerms
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open Geometry.Tags (P U)
set_option autoImplicit false
set_option maxHeartbeats 225000
local infixl:70 " ◇ " => T.app
variable {α : Type} {x y u v z w q l h j r p s t : Closed}

def v0 : T (Option α) := var none
def v1 : T (Option (Option α)) := var (some none)
def v2 : T (Option (Option (Option α))) := var (some (some none))
def v3 : T (Option (Option (Option (Option α)))) := var (some (some (some none)))
def v4 : T (Option (Option (Option (Option (Option α))))) := var (some (some (some (some none))))
def v5 : T (Option (Option (Option (Option (Option (Option α)))))) := var (some (some (some (some (some none)))))
def v6 : T (Option (Option (Option (Option (Option (Option (Option α))))))) := var (some (some (some (some (some (some none))))))

def A : T α := lam (lam (v0 ◇ v1 ◇ v1))
def D : T α := lam (v0 ◇ v0)
def Ω : T α := D ◇ D
def C (x t : T α) := Ω ◇ x ◇ t
def g : T α := lam (lam (lam (v1 ◇ v1 ◇ v0 ◇ (v2 ◇ v2 ◇ v1 ◇ v0))))
def G (v : T α) := g ◇ g ◇ D ◇ v
def L : T α := lam (lam (lam (lam (lam (lam
    (v5 ◇ v4 ◇ v3 ◇ v3 ◇ v2 ◇ v1 ◇ (v2 ◇ v2 ◇ v1 ◇ v0)))))))
def op (v : T α) := A ◇ A ◇ L ◇ L ◇ D ◇ v
def R (v t : T α) := op v ◇ t

def rb (v : T α) : T (Option α) := R (ren some v) (C (ren some v) v0)
def gb : T (Option Empty) := C v0 (G v0)

def inputBody : T (Option α) := lam (R v1 (C v1 v0))
theorem pre₀ : Path (A ◇ A ◇ L ◇ L ◇ D : Closed) (lam inputBody) :=
  (.step (.left (.left (.left .root))) (.step (.left (.left .root)) (.step (.left (.left (.left .root))) (.step (.left (.left .root)) (.step (.left .root) (.step .root .refl))))))

theorem headRen {x y : Closed} (f : Empty → α) (h : Head x y) :
    Head (ren f x) (ren f y) := by
  induction h with
  | root => rw [contractRen]; exact .root
  | left _ ih => exact .left ih

theorem pathRen {x y : Closed} (f : Empty → α) (h : Path x y) :
    Path (ren f x) (ren f y) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (headRen f a) ih

theorem pre : Path (A ◇ A ◇ L ◇ L ◇ D : T α) (lam inputBody) :=
  pathRen (Empty.elim : Empty → α) pre₀

theorem spin (v : T α) : Path (op v) (lam (rb v)) := by
  apply (Stages.left pre v).trans
  apply Path.step .root
  have e : sub (plug v) inputBody = lam (rb v) := by
    simp only [inputBody,rb,R,op,C,sub,up,plug,v1,v0]
    rfl
  rw [e]
  exact .refl

theorem loopR (v t : T α) : sub (plug t) (rb v) = R v (C v t) := by
  simp only [rb,R,op,C,sub,cancel]; rfl

theorem emit : Path (g ◇ g ◇ D : Closed) (lam gb) :=
  (.step (.left .root) (.step .root .refl))

theorem loopG (v : Closed) : sub (plug v) gb = C v (G v) := by rfl

theorem stepR (v t : T α) : Red (R v t) (R v (C v t)) := by
  rw [← loopR]
  exact ((spin v).red.app .refl).trans (.step (.root (.refl _) (.refl _)) .refl)

theorem stepG (v : Closed) : Red (G v) (C v (G v)) := by
  rw [← loopG]
  exact (emit.red.app .refl).trans (.step (.root (.refl _) (.refl _)) .refl)

def Can (x : T α) := ∃ b, Red x (lam b)
def Live (x : T α) := ∀ y, Red x y → ∃ f t, y = f ◇ t ∧ Can f

theorem omegaStep : Head (Ω : Closed) Ω := .root

theorem omegaBelow (h : Red (Ω : Closed) z) : z = Ω := by
  obtain ⟨_,p,q⟩ := factor h
  have run : ∀ {d : Closed}, Path Ω d → d = Ω := by
    intro d p
    have aux : ∀ {u t : Closed}, Path u t → u = Ω → t = Ω := by
      intro u t l
      induction l with
      | refl => exact id
      | step a _ ih => rintro rfl; exact ih (a.det omegaStep)
    exact aux p rfl
  cases run p
  cases q with
  | app a b =>
    rw [Rigid.eq (Factor.normalRigid (m := D) rfl) a.red,
      Rigid.eq (Factor.normalRigid (m := D) rfl) b]
    rfl



theorem stationary (p : Head x x) (h : Red x y) : Below x y := by
  obtain ⟨_,r,s⟩ := factor h
  have stay : ∀ {u t}, Path u t → u = x → t = x := by
    intro u t l
    induction l with
    | refl => exact id
    | step a _ ih => rintro rfl; exact ih (a.det p)
  cases stay r rfl
  exact s

theorem cell (h : Red (C x t) z) : ∃ a b, z = C a b ∧ Red x a ∧ Red t b := by
  have e : Below (Ω ◇ x ◇ t) z := stationary (.left (.left omegaStep)) h
  cases e with
  | app f b =>
    cases f with
    | app d a =>
      rw [omegaBelow d.red]
      exact ⟨_,_,rfl,a,b⟩

theorem never (x : Closed) : ¬ Can (Ω ◇ x) := by
  rintro ⟨b,h⟩
  cases stationary (.left omegaStep) h

theorem canBelow {x y : T α} {b : T (Option α)} (r : Path x (lam b))
    (p : Below x y) : Can y := by
  obtain ⟨_,a,c⟩ := p.red.confluent r.red
  obtain ⟨_,rfl,_⟩ := Shorten.binder c
  exact ⟨_,a⟩

open Stages (Trace cut count)

def Ends (f t z : Closed) := ∃ x v, z = x ◇ v ∧ Can x ∧ Red f x ∧ Red t v

theorem ready {b : T (Option Empty)} (p : Path x (lam b)) (e : Red (x ◇ t) z) :
    Ends x t z ∨ Red (sub (plug t) b) z := by
  obtain ⟨_,u,f⟩ := factor e
  obtain ⟨_,c⟩ := count u
  rcases cut p c with ⟨_,rfl,g,a⟩ | ⟨_,_,g⟩
  · cases f with
    | app j et =>
      have path : ∀ {i a b}, Trace i a b → Red (A := Empty) a b := by
        intro i a b h
        induction h with
        | refl => exact .refl
        | step e _ ih => exact .step e.par ih
      exact .inl ⟨_,_,rfl,canBelow a j,(path g).trans j.red,et⟩
  · right
    suffices ∀ {i a b}, Trace i a b → Red (A := Empty) a b from (this g).trans f.red
    intro i a b d
    induction d with
    | refl => exact .refl
    | step e _ ih => exact .step e.par ih

theorem tailRead (h : Red (G v) (C x t)) : Red v x ∧ Red (G v) t := by
  rcases ready emit h with ⟨_,_,e,b,_⟩ | q
  · cases e
    exact (never _ b).elim
  · rw [loopG] at q
    obtain ⟨_,_,e,a,b⟩ := cell q
    cases e
    exact ⟨a,b⟩

inductive Front (v t : T α) : T α → Prop where
  | bare : Front v t t
  | cons {x : T α} : Front v t x → Front v t (C v x)

theorem grow {v t x : T α} (h : Front v (C v t) x) : Front v t x := by
  induction h with
  | bare => exact .cons .bare
  | cons _ ih => exact .cons ih

theorem behind {z : T α} (v t : T α) {i : Nat} (h : Trace i (R v t) z) :
    ∃ f a, z = f ◇ a ∧ Path f (lam (rb v)) ∧ Front v t a := by
  rcases cut (spin v) h with ⟨u,rfl,_,a⟩ | ⟨j,l,g⟩
  · exact ⟨_,_,rfl,a,.bare⟩
  · rw [loopR] at g
    obtain ⟨f,a,rfl,p,q⟩ := behind _ _ g
    exact ⟨_,_,rfl,p,grow q⟩
termination_by i

theorem firstRead {v t z : T α} (h : Red (R v t) z) :
    ∃ f x y, z = f ◇ y ∧ Can f ∧ Front v t x ∧ Red x y := by
  obtain ⟨_,u,b⟩ := factor h
  obtain ⟨_,c⟩ := count u
  obtain ⟨_,_,rfl,p,g⟩ := behind v t c
  cases b with
  | app l r => exact ⟨_,_,_,rfl,canBelow p l,g,r⟩



def firstTag : T α := lam (lam v1)
def secondTag : T α := lam (lam v0)
def M : T α := lam (lam (lam (lam (lam (lam (lam
    (v6 ◇ v6 ◇ v5 ◇ v5 ◇ v4 ◇ v2 ◇ (v4 ◇ v4 ◇ v0 ◇ (v3 ◇ v3 ◇ v4 ◇ v1)))))))))
def Qr (r : T α) := lam (v0 ◇ M ◇ A ◇ L ◇ D ◇ g ◇
    (v0 ◇ ren some r ◇ ren some r ◇ v0 ◇ firstTag) ◇
    (v0 ◇ ren some r ◇ ren some r ◇ v0 ◇ secondTag))
def rawHalf (r x : T α) := lam
  (v0 ◇ Tags.D ◇ ren some (Qr r) ◇ ren some x ◇ (v0 ◇ v0))
def B₀ : Closed := lam (lam (lam (v1 ◇ rawHalf v2 v0 ◇ rawHalf v2 v0)))
def Q := Qr B₀
def pr := Tags.I ◇ B₀ ◇ B₀ ◇ Tags.I
def prem := pr ◇ firstTag
def post := pr ◇ secondTag
abbrev call (t : Closed) := U Q t t
abbrev H (t : Closed) := P Q t
def body : T (Option Empty) := R (ren some prem) (C v0 (G (ren some post)))
def F := lam body
def payload (x : Closed) := R prem (C x (G post))

theorem activeR (v t : T α) : Live (R v t) := by
  intro z h
  obtain ⟨_,_,_,e,c,_⟩ := firstRead h
  exact ⟨_,_,e,c⟩

theorem activeBody : Live body := activeR _ _

theorem normalQ : Factor.normal Q = true := rfl
theorem decode : Scalar.Decode Q body :=
  (.step .root (.step (.left (.left (.left (.left (.left (.left .root)))))) (.step (.left (.left (.left (.left (.left .root))))) (.step (.left (.left (.left (.left .root)))) (.step (.left (.left (.left .root))) (.step (.left (.left .root)) (.step (.left .root) (.step .root .refl))))))))

def printerBody : T (Option Empty) := Tags.I ◇ P Q v0 ◇ P Q v0
theorem printPath : Path pr (lam printerBody) :=
  (.step (.left (.left .root)) (.step (.left .root) (.step .root .refl)))

theorem supply (x : Closed) :
    sub (plug x) printerBody = (Tags.I ◇ H x ◇ H x) := by
  simp only [printerBody,P,sub,up]
  rfl

theorem bodySub (x : Closed) : sub (plug x) body = payload x := by
  simp only [body,payload,R,op,C,G,sub,cancel,plug,v0]; rfl

theorem unpack (x : Closed) : Red (pr ◇ x) (call x) := by
  have p := (Stages.left printPath x).trans (.step Head.root .refl)
  rw [supply] at p
  apply p.red.trans
  exact .step (Head.par (.left Head.root)) .refl

theorem callDelivers (t : Closed) : Red (call t) (payload (call t)) := by
  rw [← bodySub]
  exact Scalar.callRed decode _

theorem fixedCall (t : Closed) : Fixed F (call t) := by
  have h : Red (F ◇ call t) (payload (call t)) := by
    rw [← bodySub]
    exact .step Head.root.par .refl
  exact h.sound.trans (callDelivers _).sound.symm



theorem collide : Beta (call firstTag) (call secondTag) := by
  let z := R prem (C (call firstTag) (C (call secondTag) (G post)))
  have l : Red (payload (call firstTag)) z := by
    refine Red.app .refl (Red.app .refl ((stepG _).trans ?_))
    exact Red.app (Red.app .refl (unpack _)) .refl
  have r : Red (payload (call secondTag)) z := by
    apply (stepR _ _).trans
    exact Red.app .refl (Red.app (Red.app .refl (unpack _)) .refl)
  exact churchRosser.mpr ⟨z,(callDelivers _).trans l,(callDelivers _).trans r⟩

abbrev stream (t : Closed) := C (call t) (G post)
inductive Last (t : Closed) : Closed → Prop where
  | half {u : Closed} : Red (H t) u → Last t u
  | old {u : Closed} : Red (call t) u → Last t u
  | wide {u v : Closed} : Front prem (stream t) u → Red u v → Last t v

def Caps (x : Closed) := ∃ b, x = lam (lam b)
def Seen (t z : Closed) :=
  ∃ f v, z = f ◇ v ∧ Can f ∧ Last t v

theorem callTrace (e : Red (call t) z) : Seen t z := by
  rcases Shorten.expose (Tags.openU Q t t) e with p | a
  · cases p with
    | app l g =>
      apply Exists.intro _
      apply Exists.intro _
      refine ⟨rfl,?_,.half g⟩
      cases l with | lam => exact ⟨_,.refl⟩
  rcases ready (Scalar.preK decode t) a with ⟨_,_,rfl,u,_,g⟩ | b
  · exact ⟨_,_,rfl,u,.old g⟩
  rw [bodySub] at b
  obtain ⟨_,_,_,rfl,c,f,k⟩ := firstRead b
  exact ⟨_,_,rfl,c,.wide f k⟩

theorem printTrace (e : Red (pr ◇ t) z) :
    Ends pr t z ∨ Seen t z := by
  rcases ready printPath e with u | b
  · exact .inl u
  right
  rw [supply] at b
  have first : Head (Tags.I ◇ H t ◇ H t) (call t) := .left .root
  rcases Shorten.expose first b with a | l
  · cases a with
    | app l g =>
      have c : Path (Tags.I ◇ H t) (H t) := .step .root .refl
      exact ⟨_,_,rfl,canBelow c l,.half g⟩
  exact callTrace l

theorem activeCall (t : Closed) : Live (call t) := by
  intro z h
  obtain ⟨_,_,e,f,_⟩ := callTrace h
  exact ⟨_,_,e,f⟩

theorem frontCell (a : Front prem (stream t) x) (h : Red x z) :
    ∃ b c, z = C b c := by
  cases a with
  | bare =>
    obtain ⟨_,_,e,_⟩ := cell h
    exact ⟨_,_,e⟩
  | cons =>
    obtain ⟨_,_,e,_⟩ := cell h
    exact ⟨_,_,e⟩

theorem halfParts (h : Red (H t) z) :
    ∃ a b c d : T (Option Empty), z = lam (v0 ◇ a ◇ b ◇ c ◇ d) ∧ Red (ren some t) c := by
  obtain ⟨_,rfl,k⟩ := Shorten.binder h
  obtain ⟨_,r,u⟩ := factor k
  cases r with
  | step g =>
    cases g with | left g => cases g with | left g =>
      cases g with | left g => cases g with | left g => cases g
  | refl =>
    cases u with | app u _ =>
      cases u with | app u c =>
        cases u with | app u _ =>
          cases u with | app u _ =>
            cases u
            exact ⟨_,_,_,_,rfl,c⟩

theorem halfEq (h : Red (H t) z) (g : Red (H s) z) : Beta t s := by
  obtain ⟨_,_,_,_,rfl,a⟩ := halfParts h
  obtain ⟨_,_,_,_,e,b⟩ := halfParts g
  cases e
  have pull {x y : T (Option Empty)} (k : Red x y) :
      Red (sub (plug (Tags.I : Closed)) x) (sub (plug (Tags.I : Closed)) y) :=
    k.map (fun p => p.subst (fun _ => .refl _))
  have i := pull a
  have j := pull b
  rw [cancel] at i j
  exact churchRosser.mpr ⟨_,i,j⟩

theorem noCap (h : Last t v) (f : Caps v) : False := by
  obtain ⟨d,rfl⟩ := f
  cases h with
  | half r => obtain ⟨_,_,_,_,e,_⟩ := halfParts r; cases e
  | old r => obtain ⟨_,_,e,_⟩ := activeCall t _ r; cases e
  | wide n r => obtain ⟨_,_,e⟩ := frontCell n r; cases e

theorem noCell (h : Red (call t) (C x y)) : False := by
  obtain ⟨_,_,e,k⟩ := activeCall t _ h
  cases e
  exact never _ k


def Clean (t : Closed) := ¬ Beta t firstTag ∧ ¬ Beta t secondTag
inductive Rival (t : Closed) : Closed → Prop where
  | other {s : Closed} : (¬ Beta t s) → Rival t (call s)
  | left : Rival t prem
  | right : Rival t post

def TraceOf (t z : Closed) := ∃ f v,
    z = f ◇ v ∧ (Caps v ∨ ∃ s, (¬Beta t s) ∧ Last s v)

theorem traceOther (d : ¬ Beta t s) (h : Seen s z) : TraceOf t z := by
  obtain ⟨_,_,e,_,a⟩ := h
  exact ⟨_,_,e,.inr ⟨_,d,a⟩⟩

theorem traceOf (c : Clean t) (r : Rival t x) (h : Red x z) : TraceOf t z := by
  cases r with
  | other d => exact traceOther d (callTrace h)
  | left =>
    rcases printTrace h with ⟨_,_,e,_,_,b⟩ | a
    · have eq := Rigid.eq (Factor.normalRigid (m := (firstTag : Closed)) rfl) b
      cases eq
      exact ⟨_,_,e,.inl ⟨_,rfl⟩⟩
    · exact traceOther c.1 a
  | right =>
    rcases printTrace h with ⟨_,_,e,_,_,b⟩ | a
    · have eq := Rigid.eq (Factor.normalRigid (m := (secondTag : Closed)) rfl) b
      cases eq
      exact ⟨_,_,e,.inl ⟨_,rfl⟩⟩
    · exact traceOther c.2 a

inductive Books (t : Closed) : Closed → Prop where
  | base : Books t (G post)
  | add {x r : Closed} : Rival t x → Books t r → Books t (C x r)

theorem frontBooks (d : ¬Beta t s) (hf : Front prem (stream s) x) : Books t x := by
  induction hf with
  | bare => exact .add (.other d) .base
  | cons _ ih => exact .add .left ih

theorem peel (a : Books t x) (h : Red x (C y z)) :
    ∃ c v, Rival t c ∧ Books t v ∧ Red c y ∧ Red v z := by
  cases a with
  | base =>
    obtain ⟨p,q⟩ := tailRead h
    exact ⟨_,_,.right,.base,p,q⟩
  | add r a =>
    obtain ⟨_,_,e,p,q⟩ := cell h
    cases e
    exact ⟨_,_,r,a,p,q⟩

open FrontierResearch.Recurrence (nodes)
def Smaller (t z : Closed) :=
  ∃ j v, Rival t j ∧ Red (call t) v ∧ Red j v ∧ nodes v < nodes z

theorem needle (n : Front prem (stream t) x) (h : Red x z)
    (a : Books t y) (g : Red y z) : Smaller t z := by
  induction n generalizing y z with
  | bare =>
    obtain ⟨_,_,rfl,p,_⟩ := cell h
    obtain ⟨_,_,r,_,q,_⟩ := peel a g
    refine ⟨_,_,r,p,q,?_⟩
    simp only [C,nodes]
    omega
  | cons _ ih =>
    obtain ⟨_,_,rfl,_,p⟩ := cell h
    obtain ⟨_,_,_,b,_,q⟩ := peel a g
    obtain ⟨_,_,r,f,u,k⟩ := ih p b q
    refine ⟨_,_,r,f,u,?_⟩
    simp only [C,nodes]
    omega


theorem firstCut (d : ¬Beta t s) (h : Last t v) (g : Last s v) :
    Smaller t (x ◇ v) := by
  cases h with
  | half r =>
    cases g with
    | half j => exact (d (halfEq r j)).elim
    | old j =>
      obtain ⟨_,_,_,_,rfl,_⟩ := halfParts r
      obtain ⟨_,_,e,_⟩ := activeCall _ _ j
      cases e
    | wide n j =>
      obtain ⟨_,_,_,_,rfl,_⟩ := halfParts r
      obtain ⟨_,_,e⟩ := frontCell n j
      cases e
  | old r =>
    cases g with
    | half j =>
      obtain ⟨_,_,_,_,rfl,_⟩ := halfParts j
      obtain ⟨_,_,e,_⟩ := activeCall _ _ r
      cases e
    | old j =>
      refine ⟨_,_,.other d,r,j,?_⟩
      simp only [nodes]
      omega
    | wide n j =>
      obtain ⟨_,_,rfl⟩ := frontCell n j
      exact (noCell r).elim
  | wide n r =>
    cases g with
    | half j =>
      obtain ⟨_,_,_,_,rfl,_⟩ := halfParts j
      obtain ⟨_,_,e⟩ := frontCell n r
      cases e
    | old j =>
      obtain ⟨_,_,rfl⟩ := frontCell n r
      exact (noCell j).elim
    | wide k j =>
      obtain ⟨_,_,m,q,p,l⟩ := needle n r (frontBooks d k) j
      refine ⟨_,_,m,q,p,?_⟩
      simp only [nodes]
      omega

theorem separate {x z : Closed} (c : Clean t) (r : Rival t x) (h : Red (call t) z) (g : Red x z) :
    False := by
  obtain ⟨f,w,rfl,_,a⟩ := callTrace h
  obtain ⟨i,u,e,b⟩ := traceOf c r g
  cases e
  rcases b with b | ⟨_,d,b⟩
  · exact noCap a b
  · obtain ⟨j,v,r,h,g,k⟩ := firstCut (x := f) d a b
    exact separate c r h g
termination_by nodes z

theorem halfCong (h : Beta t s) : Beta (H t) (H s) := by
  obtain ⟨z,a,b⟩ := churchRosser.mp h
  have rr {x y : Closed} (u : Red x y) : Red (ren some x) (ren some y) :=
    u.map (fun p => p.rename _)
  have hn := churchRosser.mpr ⟨_,rr a,rr b⟩
  exact .lam (.app (.app .refl hn) .refl)

theorem callCong (h : Beta t s) : Beta (call t) (call s) :=
  .app (halfCong h) (halfCong h)

def Special (t : Closed) := Beta t firstTag ∨ Beta t secondTag

theorem avoids (n : Clean t) (e : Beta (call t) (call s)) : Beta t s := by
  apply Classical.byContradiction
  intro h
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact separate n (.other h) a b

theorem special (a : Special t) : Beta (call t) (call firstTag) := by
  rcases a with h | h
  · exact callCong h
  · exact (callCong h).trans collide.symm

theorem kernel : Beta (call t) (call s) ↔ Beta t s ∨ (Special t ∧ Special s) := by
  constructor
  · intro h
    by_cases g : Special t
    · by_cases j : Special s
      · exact .inr ⟨g,j⟩
      · exact .inl (avoids ⟨fun a => j (.inl a),fun b => j (.inr b)⟩ h.symm).symm
    · exact .inl (avoids ⟨fun a => g (.inl a),fun b => g (.inr b)⟩ h)
  · rintro (g | ⟨a,b⟩)
    · exact callCong g
    · exact (special a).trans (special b).symm

theorem clean (i : Nat) : Clean (Scalar.tag i) := by
  constructor <;> intro k
  · cases lam.inj (rigidBeta (Scalar.tagRigid i)
      (Factor.normalRigid (m := (firstTag : Closed)) rfl) k)
  · cases lam.inj (rigidBeta (Scalar.tagRigid i)
      (Factor.normalRigid (m := (secondTag : Closed)) rfl) k)

theorem infinite : Infinite F := by
  refine ⟨fun i => call (Scalar.tag i),fun _ => fixedCall _,?_⟩
  intro i j e
  exact Nat.succ.inj (witnessDistinct _ _ (avoids (clean i) e))

#print axioms activeBody
#print axioms normalQ
#print axioms decode
#print axioms fixedCall
#print axioms kernel
#print axioms infinite
end Geometry.TapeTerms

```
