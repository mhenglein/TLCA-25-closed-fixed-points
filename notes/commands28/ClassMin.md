# Prices and change of spelling · Lean input

28 December 2026 · [Reproduction](ladder-replay.md)

Append this block to [Moving](Moving.md) with one empty line. See [the theorem](ladder.md) and [the scope of the independent tests](../../reviews/commands28/ladder.md).

SHA-256 `4b88e6b674960a99e93e6d7de1ff0e5e4532574036b2b9ac69bd92d4db9793a8`

```lean
namespace FrontierResearch.Meter28.Exact
open T Stages Directed.Delay Factor Slow
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i h : Nat} {m n p q z : Closed} {c : Data}

def Surface (z : Closed) := ∀ m n p, z ≠ m ·ₗ n ·ₗ p

theorem charges (a : Locked m n) (d : Rounds i m z) (u : z ≠ m) :
    ∃ j, i = j+1 ∧ Rounds j n z := by
  induction d generalizing n with
  | done => exact (u rfl).elim
  | @more ℓ k v w t e d ih =>
    cases ℓ
    · obtain rfl := a.2 e
      exact ih a u
    · rcases a.1.2 _ e.forget with rfl | rfl
      · obtain ⟨j,l,g⟩ := ih a u
        exact ⟨k,rfl,pad g (by omega)⟩
      · exact ⟨k,rfl,d⟩

theorem total (h : Nat) (a : normal m = true)
    (b : normal n = true) (g : normal p = true)
    (d : Rounds i (chain h (suspend h m) ·ₗ n ·ₗ p) z) (u : Surface z) :
    ∃ j, i = j+h ∧ Rounds j (m ·ₗ n ·ₗ p) z := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ k ih =>
    rw [chain,suspend] at d
    have step := (((lock (suspendNormal k a)).spine k).arg b).arg g
    obtain ⟨j,e,t⟩ := charges step d (u _ _ _)
    obtain ⟨l,a1,r⟩ := ih t
    exact ⟨l,by omega,r⟩

theorem reached (d : Red (classifier c ·ₗ m) z) : Surface z := by
  rcases Shorten.expose (n := Shorten.out (body c) m) .root d with pending | g
  · cases pending with
    | app a _ =>
      cases a with
      | lam =>
        intro u v t eq
        cases eq
  · rw [outBody] at g
    obtain ⟨_,rfl,_⟩ := Shorten.binder g
    intro u v t eq
    cases eq

theorem exposeBoth (p : Compare i (Shorten.out (body c) m) (classifier c ·ₗ n)) :
    Compare i (Shorten.out (body c) m) (Shorten.out (body c) n) := by
  obtain ⟨z,u,v⟩ := p
  have t := erase u
  rw [outBody] at t
  obtain ⟨_,rfl,_⟩ := Shorten.binder t
  rcases Shorten.expose (n := Shorten.out (body c) n) .root v with a|a
  · cases a
  · exact ⟨_,u,a⟩

end FrontierResearch.Meter28.Exact
#print axioms FrontierResearch.Meter28.Exact.total
#print axioms FrontierResearch.Meter28.Exact.reached
#print axioms FrontierResearch.Meter28.Exact.exposeBoth

namespace FrontierResearch.Meter28.Exact
open T Stages Directed.Delay Factor Deliver
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h : Nat} {m n F : Closed}

def fuel (F : Closed) := tr (encode F)
def wing (h : Nat) : Closed :=
  lam (lam (var none ·ₗ ren some (ren some (box ar)) ·ₗ ren some (ren some (box br))
    ·ₗ call h (var (some none)) (var none)))
def base (h : Nat) := suspend h (wing h)
def startFrom (h : Nat) (F : Closed) := call h (base h) (fuel F)

theorem nBox (x : T A) : normal (box x) = normal x := by
  simp only [box,normal,BohmSeed.normalRen]

theorem nPack (t : T A) (e : A → B) (a b : B) :
    normal (tr (Deliver.pack e a b t)) = true := by
  induction t generalizing B with
  | var => rfl
  | lam _ l =>
    simp only [Deliver.pack,tr,normal,nBox,l]
    rfl
  | app _ _ l r =>
    simp only [Deliver.pack,tr,normal,nBox,l,r]
    rfl

theorem nFuel (F : Closed) : normal (fuel F) = true := by
  simp only [fuel,encode,tr,normal,nPack]

theorem nWing (h : Nat) : normal (wing h) = true := by
  obtain ⟨a,b⟩ := neutral h (var (some (none : Option Empty))) rfl rfl
  simp only [wing,call,normal,a,b,BohmSeed.normalRen,nBox]
  rfl

theorem nBase (h : Nat) : normal (base h) = true := suspendNormal h (nWing h)

theorem gateBase (h : Nat) : ∃ t, base h = lam (lam t) := by
  cases h with
  | zero => exact ⟨_,rfl⟩
  | succ h =>
    cases h <;> exact ⟨_,rfl⟩

theorem freeHead (h : Nat) (F : Closed) :
    Zero (wing h ·ₗ base h ·ₗ fuel F) (F ·ₗ startFrom h F) := by
  unfold wing startFrom call
  obtain ⟨u,w⟩ := gateBase h
  rw [w]
  refine ((Zero.root _ _).app (.refl _)).trans ?_
  simp only [sub,up,plug,subChain]
  refine (Zero.root _ _).trans ?_
  simp only [sub,plug,subChain,cancel]
  exact .app (read F) (.refl _)

theorem stripPaid (h : Nat) (t : Closed) :
    Rounds h (chain h (suspend h t)) t := by
  induction h with
  | zero => exact .done
  | succ k ih =>
    rw [chain,suspend]
    have a : Pulse true (lam (ren some (suspend k t)) ·ₗ I) (suspend k t) := by
      have u : Pulse true (lam (ren some (suspend k t)) ·ₗ I)
          (sub (plug I) (ren some (suspend k t))) :=
        paid (.root (.refl _) (.refl _))
      rw [cancel] at u
      exact u
    have d : ∀ {m n : Closed} (k : Nat), Pulse true m n →
        Pulse true (chain k m) (chain k n) := by
      intro m n j
      induction j generalizing m n with
      | zero => exact fun g => g
      | succ _ l => exact fun g => l (.app g (.refl _))
    exact .more (ℓ := true) (d k a) ih

theorem exactBill (h : Nat) (F : Closed) :
    Rounds h (startFrom h F) (F ·ₗ startFrom h F) := by
  have a := map (fun x => x ·ₗ base h ·ₗ fuel F)
    (fun g => .app (.app g (.refl _)) (.refl _)) (stripPaid h (wing h))
  exact append a (freeHead h F)

theorem fixedStart (h : Nat) (F : Closed) : Fixed F (startFrom h F) :=
  (erase (exactBill h F)).sound.symm

end FrontierResearch.Meter28.Exact
#print axioms FrontierResearch.Meter28.Exact.nFuel
#print axioms FrontierResearch.Meter28.Exact.exactBill

namespace FrontierResearch.Meter28.Exact
open T Stages MeterProject Threshold
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i h : Nat} {X Y F : Closed} {c : Data} {s : Nat → Nat}

def occurs (F : Closed) (h : Nat) :=
  ∃ x, receipt F h x ∧ ∀ j, j < h → ¬ classAt F j x

theorem upper (h : Nat) (F : Closed) : receipt F h (startFrom h F) :=
  ⟨_,exactBill h F,.refl⟩

theorem first (F : Closed) : occurs F 0 := ⟨_,upper 0 F,by intro j u; omega⟩

def small (c : Data) (h : Nat) (X : Closed) :=
  ∃ i, i < h ∧ receipt (classifier c) i X

def pool (c : Data) (h : Nat) (X : Closed) := End c X ∨ small c h X

def payable (c : Data) (h : Nat) := ∀ Y, End c Y → Fixed (classifier c) Y →
  ∃ j U, j < h ∧ Compare j Y (classifier c ·ₗ U) ∧ pool c h U

theorem reduce (e : payable c h) (g : pool c h Y)
    (w : Compare i (startFrom h (classifier c)) Y) :
    ∃ j Z, j < i ∧ pool c h Z ∧ Compare j (startFrom h (classifier c)) Z := by
  let C := classifier c
  have a : ∃ j U, j < h ∧ Compare j Y (C ·ₗ U) ∧ pool c h U := by
    rcases g with t|⟨j,l,u⟩
    · exact e Y t (Payload.fixedOfBeta (fixedStart h C) w.sound)
    · exact ⟨j,Y,l,u,.inr ⟨j,l,u⟩⟩
  obtain ⟨j,U,l,k,u⟩ := a
  obtain ⟨z,m,n⟩ := w.right k
  obtain ⟨r,p,q⟩ := total h (nWing h) (nBase h) (nFuel C) m (reached n)
  have f : Compare r (wing h ·ₗ base h ·ₗ fuel C) (C ·ₗ U) := ⟨z,q,n⟩
  have d : Red (wing h ·ₗ base h ·ₗ fuel C)
      (Shorten.out (body c) (startFrom h C)) :=
    (erase (freeHead h C)).trans Generator.fire
  obtain ⟨Z,t,v⟩ := project (exposeBoth (f.left d))
  refine ⟨r,Z,by omega,?_,v⟩
  rcases t with rfl | t
  · exact u
  · exact .inl t

theorem noHit (e : payable c h) (g : pool c h Y)
    (w : Compare i (startFrom h (classifier c)) Y) : False := by
  induction i using Nat.strongRecOn generalizing Y with
  | ind _ ih =>
    obtain ⟨j,Z,l,v,r⟩ := reduce e g w
    exact ih j l v r

theorem exactMinimum (e : payable c h) : occurs (classifier c) h := by
  refine ⟨_,upper h _,?_⟩
  rintro j l ⟨y,d,a⟩
  obtain ⟨_,w⟩ := compareIff.mp d
  exact noHit e (.inr ⟨j,l,a⟩) w

theorem permit (d : Docket c s) (a : ∀ r, s r + 1 < h) : payable c h := by
  rintro Y ⟨i,rfl|rfl⟩ _
  · obtain ⟨r,y,g,u⟩ := d.left i
    exact ⟨_,y,a r,by simpa only [Nat.zero_add] using g.right u,.inr ⟨_,a r,u⟩⟩
  · have u := fastBase c (s 0)
    exact ⟨_,_,a 0,by simpa only [Nat.zero_add] using (d.right i).right u,.inr ⟨_,a 0,u⟩⟩

theorem prices (d : Docket c s) (h : Nat) :
    occurs (classifier c) h ↔ h = 0 ∨ ∀ r, s r + 1 < h := by
  constructor
  · rintro ⟨x,g,u⟩
    by_cases v : h = 0
    · exact .inl v
    right
    intro r
    by_cases z : h ≤ s r + 1
    · have a := collapse d (x := x) ⟨_,.refl,g⟩ z
      have b := collapse d (i := 0) ⟨_,.refl,upper 0 _⟩ (Nat.zero_le (s r + 1))
      exact (u 0 (by omega) ⟨_,a.trans b.symm,upper 0 _⟩).elim
    · omega
  · rintro (rfl|a)
    · exact first _
    · exact exactMinimum (permit d a)

theorem tablePrices {L : Data → Nat → Closed} {K : Closed} {code : Closed → Nat}
    (q : Deliver.Table L s) (w : Deliver.Worker code L K) (h : Nat) :
    occurs (classifier (Deliver.installAt code K)) h ↔ h = 0 ∨ ∀ r, s r + 1 < h :=
  prices (Deliver.install (Deliver.start q w)) h

end FrontierResearch.Meter28.Exact
#print axioms FrontierResearch.Meter28.Exact.first
#print axioms FrontierResearch.Meter28.Exact.exactMinimum
#print axioms FrontierResearch.Meter28.Exact.tablePrices

namespace FrontierResearch.Ladder28
open T Meter28.Threshold Directed.Budget
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G X Y U V : Closed} {i : Nat}

theorem shift (a : Par F G) (d : Rounds (i+1) X Y) :
    Rounds (i+1) (F ·ₗ X) (G ·ₗ Y) := by
  cases d with
  | more t h =>
    exact .more (.app a t) (map (fun x => G ·ₗ x) (fun u => .app (.refl _) u) h)

theorem cascade (a : Red F G) (h : Rounds (i+1) X (F ·ₗ X)) :
    ∃ Z, Beta X Z ∧ Rounds (i+1) Z (G ·ₗ Z) := by
  induction a generalizing X with
  | refl => exact ⟨_,.refl,h⟩
  | step t _ ih =>
    obtain ⟨z,e,d⟩ := ih (shift t h)
    exact ⟨z,(erase h).sound.trans e,d⟩

theorem down (a : Red F G) (h : fullAt F (i+1) X) : fullAt G (i+1) X := by
  induction a with
  | refl => exact h
  | step t _ ih =>
    apply ih
    obtain ⟨y,e,w,d,u⟩ := h
    exact ⟨_,e.trans ((erase d).sound.trans u.sound.symm),_,shift t d,.app .refl u⟩

theorem back (a : Red F G) (h : fullAt G i X) : fullAt F i X := by
  obtain ⟨y,e,w,d,u⟩ := h
  exact ⟨y,e,w,d,(a.app .refl).trans u⟩

theorem sameOperator (a : Beta F G) : fullAt F (i+1) X ↔ fullAt G (i+1) X := by
  obtain ⟨_,r,s⟩ := churchRosser.mp a
  exact ⟨fun h => back s (down r h),fun h => back r (down s h)⟩

end FrontierResearch.Ladder28
#print axioms FrontierResearch.Ladder28.cascade
#print axioms FrontierResearch.Ladder28.sameOperator

namespace FrontierResearch.Ladder28
open T Meter28.Threshold Meter28.Deliver Meter28.Exact Directed.Budget Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G X Y : Closed} {i : Nat}

theorem clear (h : Nat) (t : Closed) : Rounds h (chain h (suspend h t)) t := by
  induction h with
  | zero => exact .done
  | succ k ih =>
    rw [chain,suspend]
    have a : Par (lam (ren some (suspend k t)) ·ₗ I) (suspend k t) := by
      have u : Par (lam (ren some (suspend k t)) ·ₗ I)
          (sub (plug I) (ren some (suspend k t))) := .root (.refl _) (.refl _)
      rw [cancel] at u
      exact u
    have d : ∀ {m n : Closed} (k : Nat), Par m n →
        Par (chain k m) (chain k n) := by
      intro m n j
      induction j generalizing m n with
      | zero => exact fun g => g
      | succ _ l => exact fun g => l (.app g (.refl _))
    exact .more (d k a) ih

theorem seeing (h : Nat) (F : Closed) :
    Rounds (h+2) (startFrom h F) ((fuel F ·ₗ box ar ·ₗ box br) ·ₗ startFrom h F) := by
  have a := map (fun x => x ·ₗ base h ·ₗ fuel F)
    (fun g => .app (.app g (.refl _)) (.refl _)) (clear h (wing h))
  refine append a ?_
  unfold wing startFrom call
  refine .more (.app (.root (.refl _) (.refl _)) (.refl _)) ?_
  simp only [sub,up,plug,subChain]
  refine .more (.root (.refl _) (.refl _)) ?_
  simp only [sub,plug,subChain,cancel]
  exact .done

theorem margin (h : Nat) (F : Closed) : fullAt F (h+2) (startFrom h F) := by
  obtain ⟨z,a,b⟩ := cascade (Meter28.erase (read F)) (seeing h F)
  exact ⟨z,a,_,b,.refl⟩

theorem lower {c : Stages.Data} {h : Nat} (a : payable c h) (e : i < h) :
    ¬ fullAt (Stages.classifier c) i (startFrom h (Stages.classifier c)) := by
  intro t
  obtain ⟨_,u,f⟩ := atMost t
  obtain ⟨_,w⟩ := Meter28.compareIff.mp u
  exact noHit a (.inr ⟨i,e,f⟩) w

end FrontierResearch.Ladder28
#print axioms FrontierResearch.Ladder28.margin
#print axioms FrontierResearch.Ladder28.lower

namespace FrontierResearch.Ladder28
open T Meter28.Threshold Directed.Budget
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G X Y U V : Closed} {i : Nat} {b : T (Option Empty)}

theorem drop (b : T (Option Empty)) (d : Rounds (i+1) X Y) :
    Rounds (i+1) (lam b ·ₗ X) (sub (plug Y) b) := by
  cases d with
  | more t h =>
    exact .more (.root (.refl _) t)
      (map (fun x => sub (plug x) b) (fun u => Par.contract (.refl _) u) h)

def rawAt (b : T (Option Empty)) (i : Nat) (X : Closed) :=
  ∃ y, Beta X y ∧ Compare i y (sub (plug y) b)

theorem applies (i : Nat) :
    fullAt (lam b) (i+1) X ↔ rawAt b (i+1) X := by
  constructor
  · rintro ⟨y,e,w,d,u⟩
    have r := (erase d).sound.trans u.sound.symm
    exact ⟨_,e.trans r,_,drop b d,Red.map (fun v => Par.contract (.refl _) v) u⟩
  · rintro ⟨y,e,w,d,u⟩
    exact ⟨y,e,w,d,Generator.fire.trans u⟩

def expand (F : Closed) := lam (ren some F ·ₗ var none)
def compose (F G : Closed) := lam (ren some F ·ₗ (ren some G ·ₗ var none))

theorem eta :
    fullAt (expand F) (i+1) X ↔ fullAt F (i+1) X := by
  unfold expand
  rw [applies]
  simp only [rawAt,sub,cancel,plug,fullAt]

theorem sameAction (h : Beta (ren some F ·ₗ var none) (ren some G ·ₗ var none)) :
    fullAt F (i+1) X ↔ fullAt G (i+1) X :=
  eta.symm.trans ((sameOperator (.lam h)).trans eta)

theorem places : fullAt (compose F G) (i+1) X ↔ ∃ y, Beta X y ∧
    Compare (i+1) y (F ·ₗ (G ·ₗ y)) := by
  unfold compose
  rw [applies]
  simp only [rawAt,sub,cancel,plug]

theorem forward (h : fullAt (compose F G) (i+1) X) :
    fullAt (compose G F) (i+1) (G ·ₗ X) := by
  obtain ⟨y,e,w,u,v⟩ := places.mp h
  exact places.mpr ⟨_,.app .refl e,_,map (fun x => G ·ₗ x)
    (fun t => .app (.refl _) t) u,.app .refl v⟩

theorem turn (a : Fixed (compose F G) X) :
    fullAt (compose F G) (i+1) X ↔ fullAt (compose G F) (i+1) (G ·ₗ X) := by
  refine ⟨forward,fun h => ?_⟩
  obtain ⟨y,e,w⟩ := forward h
  have b : Beta (compose F G ·ₗ X) (F ·ₗ (G ·ₗ X)) := by
    apply Beta.root.trans
    simp only [sub,plug,cancel]
    exact .refl
  exact ⟨y,(Beta.symm a).trans (b.trans e),w⟩

end FrontierResearch.Ladder28
#print axioms FrontierResearch.Ladder28.sameAction
#print axioms FrontierResearch.Ladder28.turn

namespace FrontierResearch.Ladder28.Preserve
open T Stages Recurrence Payload
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {k : Nat} {X Y M N : Closed} {R S U V Z : Body}

def Find (X _Y : Closed) (Z : Body) : Prop :=
  ∃ P, Red X P ∧ Red X P ∧ nodes P ≤ nodes Z

theorem grow (w : Find X Y U) (l : nodes U < nodes Z) : Find X Y Z := by
  obtain ⟨_,a,b,h⟩ := w
  exact ⟨_,a,b,Nat.le_trans h (Nat.le_of_lt l)⟩

def StagesAgree (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Allowed c Y N → Tail c Y k S →
    Red (stage c k M R) Z → Red (stage c k N S) Z → Find X Y Z

def TailsAgree (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k R S}, Has c X k R → Tail c Y k S → Red R Z → Red S Z → Find X Y Z

def Smaller (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ z, nodes z < nodes Z → StagesAgree c X Y z ∧ TailsAgree c X Y z

theorem readVisible (_d : Allowed c Y N)
    (l : Red X M) (_r : Red N M) (v t : Body) : Find X Y (v ·ₗ (a ·ₗ w M) ·ₗ t) :=
  ⟨_,l,l,by simp only [nodes,w,nodesRen]; omega⟩

theorem readOp
    (ih : Smaller c X Y (V ·ₗ U)) (d : Allowed c Y N)
    (l : View c k X V) (r : View c k N V) : Find X Y (V ·ₗ U) := by
  generalize e : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj e).2).2
      have a2 := congrArg (sub (plug ident)) a1
      unfold w at a2
      rw [cancel,cancel] at a2
      cases a2
      exact readVisible d p q g U
    | pending => cases e
  | @pending b p =>
    cases r with
    | visible => cases e
    | pending q =>
      cases lam.inj e
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (entryOK _ _ _) (.cons d .name) p q) lt

theorem stages (ih : Smaller c X Y Z) :
    StagesAgree c X Y Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e,d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨n,w⟩ := onRight b g t
  rcases onLeft f h with rfl | z
  · exact readOp ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z w a1 a2) lt

/-- The left application has a stage as operator. If the right tail
    reduces to the same syntax it cannot have stopped before the G step. -/
theorem rightItem (l : Red (item c (k+1) M ·ₗ R) Z)
    (d : Tail c Y k S) (r : Red S Z) :
    ∃ N U, Allowed c Y N ∧ Tail c Y k U ∧ Red (item c (k+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name =>
    have e : Rigid a := by intro _ g; cases g; rfl
    cases e.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,twiceOK _ _ _,.nil,later⟩

theorem matchItems (ih : Smaller c X Y Z)
    (a1 : M = X ∨ Has c X k R)
    (a2 : Tail c Y k S) (l : Red (item c (k+1) M ·ₗ R) Z)
    (r : Red S Z) : Find X Y Z := by
  obtain ⟨_,_,g,t,u⟩ := rightItem l a2 r
  obtain ⟨v,w,rfl,p,q⟩ := nonempty l
  obtain ⟨_,_,e,f,b⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | h
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 (.inl rfl) g .nil p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 h t q b) lt

theorem tails (ih : Smaller c X Y Z) : TailsAgree c X Y Z := by
  intro k R S h d l r
  cases h with
  | first => exact matchItems ih (.inl rfl) d l r
  | later z => exact matchItems ih (.inr z) d l r

theorem compare (Y : Closed) (Z : Body) :
    StagesAgree c X Y Z ∧ TailsAgree c X Y Z := by
  have ih : Smaller c X Y Z := by
    intro z lt
    exact compare Y z
  exact ⟨stages ih,tails ih⟩
termination_by nodes Z

/-- We retain the reduct of X alone, even at a listed term. -/
theorem shorten {P : Closed}
    (l : Red (Shorten.out (body c) X) P) (r : Red (Shorten.out (body c) Y) P) :
    Shorten.Smaller X X P := by
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨_,i,j,n⟩ :=
    (compare Y u).1 (.inl rfl) (.inl rfl) .nil p q
  exact ⟨_,i,j,by rw [nodes]; omega⟩

end FrontierResearch.Ladder28.Preserve
#print axioms FrontierResearch.Ladder28.Preserve.shorten

namespace FrontierResearch.Ladder28.Preserve
open T Stages Recurrence Meter28.Threshold Directed.Budget
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {X Y : Closed}

theorem less (a : Red (classifier c ·ₗ X) Y) :
    ∃ Z, Red X Z ∧ nodes Z < nodes Y := by
  rcases Shorten.expose (n := Shorten.out (body c) X) .root a with h|h
  · cases h with
    | app _ t => exact ⟨_,t,by rw [nodes]; omega⟩
  · obtain ⟨z,r,_,l⟩ := shorten h h
    exact ⟨z,r,l⟩

theorem smaller (a : Red (classifier c ·ₗ X) X) {Y : Closed} (b : Red X Y) : False := by
  obtain ⟨z,r,l⟩ := less (a.trans b)
  exact smaller a r
termination_by nodes Y

theorem positive (c : Stages.Data) (X : Closed) : ¬ fullAt (classifier c) 0 X := by
  rintro ⟨y,_,z,t,u⟩
  cases t with
  | done => exact smaller u .refl

end FrontierResearch.Ladder28.Preserve
#print axioms FrontierResearch.Ladder28.Preserve.positive
```
