# Recover.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/- Private continuation after First and Couple. Is an arbitrary choice
   allowed to retain a non-p answer under an open change of transition?
   Test at the free final state even if the common endpoint begins with
   an application. -/
namespace FrontierResearch.Recover
open T FirstLive Coupled WeakHead Recurrence
open ClosedChoices.Peel (Both peel)
open Stages (w left fire count cut Body)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {c : FirstLive.Data A} {m n o p q u j v d x y Z s t : T A}
variable {M N R S : Body}

theorem listInj (a : Full c p) (e : Beta (list c m) (list c n)) : Beta m n := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  by_cases b : Beta m (packet p p)
  · by_cases d : Beta n (packet p p)
    · exact b.trans d.symm
    · obtain ⟨_,u,f,_⟩ := FirstLive.compareBack a.row a.row d b r l
      exact (d (u.sound.trans (f.sound.symm.trans a.back0))).elim
  · by_cases d : Beta n (packet p p)
    · obtain ⟨_,u,f,_⟩ := FirstLive.compareBack a.row a.row b d l r
      exact (b (u.sound.trans (f.sound.symm.trans a.back0))).elim
    · obtain ⟨_,u,f,_⟩ := FirstLive.compare a.row a.row b d l r
      exact u.sound.trans f.sound.symm

theorem fInj (a : Full c p) (e : Beta (f c m n) (f c x y)) :
    Beta m x ∧ Beta n y := (parts (listInj a e)).symm

def prepared (c : FirstLive.Data A) (q r : T A) :=
  lam (f (lift c) (var none) (w r ·ₗ (w q ·ₗ var none)))
def controller (c : FirstLive.Data A) (q : T A) :=
  lam (prepared (lift c) (w q) (var none))
def run (c : FirstLive.Data A) (q : T A) (M : Body) :=
  sub (fun _ => controller c q) M
def atState (c : FirstLive.Data A) (q : T A) (M : Body) (v : T A) :=
  run c q M ·ₗ v

theorem preparedSub (ρ : A → T B) (c : FirstLive.Data A) (q r : T A) :
    sub ρ (prepared c q r) = prepared (inst ρ c) (sub ρ q) (sub ρ r) := by
  simp only [prepared,sub,fSubst,instLift,w,BohmSeed.shift,up]
theorem ctrlSub (ρ : A → T B) (c : FirstLive.Data A) (q : T A) :
    sub ρ (controller c q) = controller (inst ρ c) (sub ρ q) := by
  simp only [controller,sub,preparedSub,instLift,w,BohmSeed.shift,up]
theorem runSub (ρ : A → T B) (c : FirstLive.Data A) (q : T A) (M : Body) :
    sub ρ (run c q M) = run (inst ρ c) (sub ρ q) M := by
  simp only [run,subSub,ctrlSub]
theorem firstSupply (c : FirstLive.Data A) (q r : T A) :
    Head (controller c q ·ₗ r) (prepared c q r) := by
  apply fire
  simp only [preparedSub,cancelLift,w,cancel,sub,plug]
theorem lastSupply (c : FirstLive.Data A) (q r v : T A) :
    Head (prepared c q r ·ₗ v) (f c v (r ·ₗ (q ·ₗ v))) := by
  apply fire
  simp only [fSubst,cancelLift,w,cancel,sub,plug]
theorem expose (a : Both M) (c : FirstLive.Data A) (q : T A) :
    ∃ R, Both R ∧ Path (run c q M) (prepared c q (run c q R)) := by
  obtain ⟨R,k,b⟩ := peel a
  exact ⟨R,b,(Canonical.pathSub k (fun _ => controller c q)).trans
    (.step (firstSupply _ _ _) .refl)⟩
theorem advance (a : Both M) (c : FirstLive.Data A) (q v : T A) :
    ∃ R, Both R ∧ Beta (atState c q M v) (f c v (atState c q R (q ·ₗ v))) := by
  obtain ⟨_,b,r⟩ := expose a c q
  exact ⟨_,b,((left r v).trans (.step (lastSupply _ _ _ _) .refl)).red.sound⟩
theorem inspect (a : Both M) (h : Red (atState c q M v) Z) :
    (∃ h t, Z = h ·ₗ t ∧ Red (run c q M) h ∧ Red v t) ∨
    (∃ R, Both R ∧ Red (f c v (atState c q R (q ·ₗ v))) Z) := by
  obtain ⟨R,g,x⟩ := expose a c q
  obtain ⟨_,r,s⟩ := factor h
  obtain ⟨_,t⟩ := count r
  rcases cut x t with ⟨_,rfl,i,_⟩ | ⟨_,_,u⟩
  · cases s with
    | app j d => exact .inl ⟨_,_,rfl,(trRed i).trans j.red,d⟩
  · have eq := (WeakHead.Head.root (x := v)).det (lastSupply c q (run c q R) v)
    rw [eq] at u
    exact .inr ⟨R,g,(trRed u).trans s.red⟩

theorem readAt (a : Full c p) (l : Both M) (r : Both N)
    (e : Beta (run c q M) (run c s N)) (z : T A) : Beta (q ·ₗ z) (s ·ₗ z) := by
  obtain ⟨_,u,g⟩ := advance l c q z
  obtain ⟨_,v,h⟩ := advance r c s z
  have b := (fInj a (g.symm.trans ((Beta.app e .refl).trans h))).2
  obtain ⟨_,_,m⟩ := advance u c q _
  obtain ⟨_,_,n⟩ := advance v c s _
  exact (fInj a (m.symm.trans (b.trans n))).1

theorem readFree (a : Full c p) (l : Both M) (r : Both N)
    (e : Beta (run c q M) (run c s N)) :
    Beta (w q ·ₗ var none) (w s ·ₗ var none) := by
  have d := subBeta (fun i => var (some i)) e
  rw [runSub,runSub] at d
  have h := readAt (a.install _) l r d (var none)
  rwa [w,w,BohmSeed.renAsSub,BohmSeed.renAsSub]


theorem linked (a : Full c p) (e : ¬Beta (f c v x) p)
    (g : Beta v p) : ¬Beta x p :=
  fun k => e ((fBeta c g k).trans a.fixed)
theorem outside (a : Full c p) (e : ¬Beta (f c v x) p) :
    ¬Beta (packet x v) (packet p p) :=
  fun b => e ((listBeta c b).trans a.fixed)

/-- Reading at nonblank positions. The two programs can be unrelated. -/
theorem recover {Z v j : T A} {M N : Body}
    (a : Full c p) (uq : Beta (q ·ₗ p) p) (us : Beta (s ·ₗ p) p)
    (l : Both M) (r : Both N) (d : Beta v p) (b : Beta j p)
    (h : ¬Beta Z p) (i : Red (atState c q M v) Z) (k : Red (atState c s N j) Z) :
    Beta (w q ·ₗ var none) (w s ·ₗ var none) := by
  rcases inspect l i with ⟨_,_,rfl,u,_⟩ | ⟨_,e,g⟩
  · rcases inspect r k with ⟨_,_,f,t,_⟩ | ⟨_,_,p⟩
    · cases (app.inj f).1
      exact readFree a l r (u.sound.trans t.sound.symm)
    · obtain ⟨_,w,_⟩ := Shorten.binder p
      cases w
  · rcases inspect r k with ⟨_,_,rfl,_,_⟩ | ⟨_,j,t⟩
    · obtain ⟨_,w,_⟩ := Shorten.binder g
      cases w
    · have off := fun z => h (g.sound.symm.trans z)
      have off' := fun z => h (t.sound.symm.trans z)
      obtain ⟨_,h₁,h₂,u⟩ := FirstLive.compare a.row a.row (outside a off)
        (outside a off') g t
      obtain ⟨z,w,rfl,d₁,_⟩ := exposePacket h₁
      obtain ⟨_,_,y,d₂,_⟩ := exposePacket h₂
      obtain ⟨rfl,rfl⟩ := packetEq y
      have small : nodes z < nodes Z := by
        simp only [packet,Stages.w,nodes,nodesRen] at u
        omega
      exact recover a uq us e j ((Beta.app .refl d).trans uq) ((Beta.app .refl b).trans us)
        (fun m => linked a off d (d₁.sound.trans m)) d₁ d₂
termination_by nodes Z

theorem separate (a : Full c p) (uq : Beta (q ·ₗ p) p) (us : Beta (s ·ₗ p) p)
    (l : Both M) (r : Both N)
    (h : Beta (atState c q M p) (atState c s N p)) :
    Beta (atState c q M p) p ∨ Beta (w q ·ₗ var none) (w s ·ₗ var none) := by
  by_cases b : Beta (atState c q M p) p
  · exact .inl b
  · obtain ⟨_,u,v⟩ := churchRosser.mp h
    exact .inr (recover a uq us l r .refl .refl (fun x => b (u.sound.trans x)) u v)
#print axioms separate


/- A free tag cannot be lost in a read of a list, even when the
   corresponding entry could be blank. -/
variable {e : A → Nat} {b : A}
def Light (e : A → Nat) (l : List (T A)) := ∀ a ∈ l, mass e a = 0

theorem lightApp {l r : List (T A)} (h : Light e l) (d : Light e r) :
    Light e (l ++ r) := fun _ p => (List.mem_append.mp p).elim (h _) (d _)
theorem noLight (e : A → Nat) : Light e [] := fun _ k => nomatch k
theorem lightDown {l : List (T (Option A))} (h : Light (push e) l) (g : e b = 0) :
    Light e (l.map (ren (down b))) := by
  intro t r
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp r
  have eq : (fun x => e (down b x)) = push e := by
    funext j
    cases j with
    | none => exact g
    | some => rfl
  rw [renMass,eq]
  exact h _ u

theorem lightRead (Z : T A) (w : mass e Z = 0) (g : e b = 0) :
    Light e (Hd b Z) ∧ Light e (St b Z) ∧ Light e (Tl b Z) := by
  induction Z with
  | var => simp only [Hd,St,Tl,scan]; exact ⟨noLight _,noLight _,noLight _⟩
  | lam d ih =>
    rw [hdL]
    refine ⟨lightDown (ih (b := some b) w g).2.1 g,?_,?_⟩
    · simp only [St,scan]; exact noLight _
    · simp only [Tl,scan]; exact noLight _
  | app k t u v =>
    rw [mass] at w
    have h := u (by omega) g
    have j := v (by omega) g
    rw [hdA,stA]
    refine ⟨?_, lightApp h.1 j.2.2,?_⟩
    · intro a l; cases List.mem_singleton.mp l; omega
    · by_cases s : Zero k
      · rw [tlA _ _ _ s]; exact lightApp h.2.1 j.2.2
      · rw [tlStop _ _ _ s]; exact noLight _

theorem wMass (e : A → Nat) (m : T A) : mass (push e) (w m) = mass e m :=
  renMass m some (push e)

theorem noLoss (a : Full c p) (h : Red (list c m) Z) (g : mass e Z = 0) :
    ∃ t, Red m t ∧ nodes t < nodes Z ∧ mass e t = 0 := by
  obtain ⟨Y,rfl,u⟩ := Shorten.binder h
  obtain ⟨l,m',r,d,_,b,_⟩ := whole none (uniBinder a.row) u
  have w : m' ∈ St none Y := by rw [d]; simp
  have small := (bounded none Y).2.1 _ w
  have k := (lightRead Y (e := push e) g (b := none) rfl).2.1 _ w
  obtain ⟨_,rfl,i⟩ := varArg b
  obtain ⟨t,z,rfl⟩ := unrename _ i
  change mass (push e) (var none ·ₗ Stages.w t) = 0 at k
  rw [mass,wMass] at k
  simp only [nodes,nodesRen] at small
  exact ⟨_,z,by rw [nodes]; omega,by omega⟩

theorem noF (a : Full c p) (h : Red (f c v m) Z) (g : mass e Z = 0) :
    ∃ t, Red m t ∧ nodes t < nodes Z ∧ mass e t = 0 := by
  obtain ⟨_,i,k,r⟩ := noLoss a h g
  obtain ⟨_,_,rfl,t,_⟩ := exposePacket i
  simp only [packet,w,nodes,nodesRen] at k
  simp only [packet,mass,wMass] at r
  exact ⟨_,t,by omega,by omega⟩

theorem never {Z v : T A} (a : Full c p) (q : e b ≠ 0)
    (h : Red (V c p v (var b)) Z) (g : mass e Z = 0) : False := by
  rcases casesV h with ⟨_,_,rfl,w⟩ | l
  · have u : ∀ {i}, Red (var b) i → i = var b := by
      intro _ k
      have j : Rigid (var b) := by intro _ f; cases f; rfl
      exact j.eq k
    rw [u w,mass,mass] at g
    omega
  · obtain ⟨_,i,_,r⟩ := noF a l g
    exact never a q i r
termination_by nodes Z


theorem fullLift (a : Full c p) : Full (lift c) (w p) := by
  have b := a.install (fun i => var (some i))
  rwa [instSome,←BohmSeed.renAsSub] at b

theorem survives (a : Full c p) :
    ¬Beta (V (lift c) (w p) (w p) (var none)) (w p) := by
  intro d
  obtain ⟨_,i,j⟩ := churchRosser.mp d
  obtain ⟨_,_,rfl⟩ := unrename _ j
  apply never (fullLift a) (e := fee 1) (b := none) (Nat.succ_ne_zero 0) i
  rw [renMass]
  exact zeroMass _

theorem firstDbl {Y : T (Option A)} (a : Full c p)
    (g : ¬Beta m (packet p p)) (r : Red (dbl c m n) (lam Y)) :
    ∃ x, Chosen (packet p p) Y x ∧ Red m x := by
  obtain ⟨_,eq,i⟩ := Shorten.binder r
  cases lam.inj eq
  obtain ⟨_,_,_,l,x,t,q,s,b,_⟩ := (readAll none Y).1 (uniBinder a.row) i
  have bad : ¬Beta x (wrap (packet p p)) := fun e => noWrap g (b.sound.trans e)
  have f : first (wrap (packet p p)) (St none Y) = some x := by
    rw [q,skip s,firstHit bad]
  obtain ⟨_,rfl,z⟩ := varArg b
  obtain ⟨_,k,rfl⟩ := unrename _ z
  exact ⟨_,f,k⟩

theorem different (a : Full c p) (h : ¬Beta m (packet p p))
    (v : ¬Beta o (packet p p)) (q : ¬Beta m o) : ¬Beta (dbl c m n) (list c o) := by
  intro j
  obtain ⟨_,l,r⟩ := churchRosser.mp j
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  obtain ⟨_,s,d⟩ := firstDbl a h l
  exact q (d.sound.trans (chosenOld a.row r v s).sound.symm)

theorem splitTest (a : Full c p) :
    ¬Beta (dbl (lift c) (packet (V (lift c) (w p) (w p) (var none)) (w p))
        (packet (var none) (var none))) (diag (lift c) (var none)) := by
  have u : ¬Beta (var none) (w p) := by
    intro g
    obtain ⟨_,l,r⟩ := churchRosser.mp g
    have d : Rigid (var (none : Option A)) := by intro _ f; cases f; rfl
    cases d.eq l
    obtain ⟨q,_,i⟩ := unrename _ r
    cases q <;> cases i
  exact different (fullLift a) (fun d => survives a (parts d).1)
    (fun d => u (parts d).2) (fun d => u (parts d).2.symm)

def pert (c : FirstLive.Data A) (p t z : T A) :=
  dbl c (packet (V c p p (t ·ₗ z)) p) (packet z z)
def perturb (c : FirstLive.Data A) (p t : T A) :=
  lam (pert (lift c) (w p) (w t) (var none))
def D (c : FirstLive.Data A) := lam (diag (lift c) (var none))
def I : T A := lam (var none)
def K : T A := lam I

theorem pertSub (ρ : A → T B) (c : FirstLive.Data A) (p t v : T A) :
    sub ρ (pert c p t v) = pert (inst ρ c) (sub ρ p) (sub ρ t) (sub ρ v) := by
  simp only [pert,dblSub,packetSub,vSub,sub]
theorem perturbSub (ρ : A → T B) (c : FirstLive.Data A) (p t : T A) :
    sub ρ (perturb c p t) = perturb (inst ρ c) (sub ρ p) (sub ρ t) := by
  simp only [perturb,sub,pertSub,instLift,w,BohmSeed.shift,up]
theorem submit (c : FirstLive.Data A) (p t z : T A) :
    Beta (perturb c p t ·ₗ z) (pert c p t z) := by
  apply Beta.trans .root
  simp only [pertSub,w,cancelLift,sub,cancel,plug]
  exact .refl
theorem submitD (c : FirstLive.Data A) (v : T A) : Beta (D c ·ₗ v) (diag c v) := by
  apply Beta.trans .root
  rw [diag,fSubst,cancelLift,sub]
  exact .refl

theorem neutral (a : Full c p) (h : Only c p) (t : T A) :
    Beta (perturb c p t ·ₗ p) p :=
  (submit _ _ _ _).trans ((dblBeta c (packetBeta (returns a h _) .refl) .refl).trans
    ((a.left _).trans a.fixed))
theorem base (a : Full c p) (h : Only c p) : Beta (perturb c p K) (D c) := by
  have b : Beta (w (@K A) ·ₗ var none) (w I) := .root
  have q : Beta (V (lift c) (w p) (w p) (w I)) (w p) := by
    have d := delivered a h (fun i => var (some i)) I
    simpa only [w,instSome,←BohmSeed.renAsSub] using d
  exact .lam ((dblBeta (lift c) (packetBeta ((Beta.app .refl b).trans q) .refl)
    .refl).trans ((fullLift a).left _))

theorem perturbed (a : Full c p) :
    ¬Beta (w (perturb c p I) ·ₗ var none) (w (D c) ·ₗ var none) := by
  intro e
  have wu : w (perturb c p I) = perturb (lift c) (w p) I := by
    rw [w,BohmSeed.renAsSub,perturbSub,instSome,←BohmSeed.renAsSub]
    rfl
  have wd : w (D c) = D (lift c) := by
    rw [w,BohmSeed.renAsSub,D,sub,diag,fSubst,instLift,instSome]; rfl
  rw [wu,wd] at e
  exact splitTest a ((dblBeta (lift c) (packetBeta
    (Beta.app .refl (show Beta (I ·ₗ var (none : Option A)) (var none) from .root))
    .refl) .refl).symm.trans ((submit _ _ _ _).symm.trans (e.trans (submitD _ _))))
#print axioms survives
#print axioms perturbed


def rowMap (c : FirstLive.Data A) (p : T A) :=
  lam (f (lift c) (w p) (var none))
def response (c : FirstLive.Data A) (p Y q : T A) := Y ·ₗ controller c q ·ₗ p
def family (c : FirstLive.Data A) (p Y : T A) :=
  lam (response (lift c) (w p) (w Y) (perturb (lift c) (w p) (var none)))
theorem useRow (c : FirstLive.Data A) (p v : T A) :
    Beta (rowMap c p ·ₗ v) (f c p v) := by
  apply Beta.trans .root
  simp only [fSubst,w,cancelLift,sub,cancel,plug]
  exact .refl
theorem runFamily (c : FirstLive.Data A) (p Y t : T A) :
    Beta (family c p Y ·ₗ t) (response c p Y (perturb c p t)) := by
  apply Beta.trans .root
  simp only [response,sub,ctrlSub,perturbSub,cancelLift,w,cancel,plug]
  exact .refl

theorem respect (h : Beta q s) (c : FirstLive.Data A) :
    Beta (controller c q) (controller c s) :=
  .lam (.lam (fBeta _ .refl (.app .refl (.app (betaRen some (betaRen some h)) .refl))))

section Actual
variable {c : FirstLive.Data Empty} {p q s Y : Closed}
def Choice (Y : Closed) := ∀ G, Fixed G (Y ·ₗ G)
theorem fixedAt (g : Choice Y) (e : Beta (q ·ₗ p) p) :
    Fixed (rowMap c p) (response c p Y q) := by
  have b := g (controller c q)
  have d := Beta.app b (Beta.refl (m := p))
  have u := Beta.app (firstSupply c q (Y ·ₗ controller c q)).par.sound
    (Beta.refl (m := p))
  have v := u.trans (lastSupply _ _ _ _).par.sound
  exact (useRow c p _).trans ((fBeta c .refl (Beta.app .refl e.symm)).trans
    (v.symm.trans d))
theorem familyPoint (a : Full c p) (h : Only c p) (g : Choice Y) (t : Closed) :
    Fixed (rowMap c p) (family c p Y ·ₗ t) := by
  have d := runFamily c p Y t
  exact (Beta.app .refl d).trans ((fixedAt g (neutral a h t)).trans d.symm)

theorem runCalled (q Y : Closed) (c : FirstLive.Data Empty) :
    atState c q (Choices.call Y) p = response c p Y q := by
  have u : (fun _ => controller c q) = plug (controller c q) := by
    funext j
    cases j with | none => rfl | some a => nomatch a
  simp only [atState,run,Choices.call,u,sub,cancel,Choices.fresh,plug]
  rfl

/-- Finite count forces every closed choice on the advancing equation
    to specialize to the diagonal solution. -/
theorem finiteForces (a : Full c p) (h : Only c p) (g : Choice Y)
    (fin : ¬Infinite (rowMap c p)) :
    Beta (response c p Y (D c)) p := by
  obtain ⟨z,k⟩ := Flexible.finite fin
  have l (t : Closed) : Beta (family c p Y ·ₗ z) (response c p Y (perturb c p t)) :=
    (k _ _ (familyPoint a h g z) (familyPoint a h g t)).trans (runFamily c p Y t)
  have b := (l K).trans (Beta.app (Beta.app .refl (respect (base a h) c)) .refl)
  have eq : Beta (response c p Y (perturb c p I)) (response c p Y (D c)) :=
    (l I).symm.trans b
  rw [← runCalled,← runCalled] at eq
  have u := ClosedChoices.Peel.toBody (ClosedChoices.Peel.ofFixed g)
  have d := (separate a (neutral a h I) ((submitD c p).trans a.fixed) u u eq).resolve_right
    (perturbed a)
  rw [runCalled] at d
  exact b.symm.trans ((l I).trans d)

theorem infiniteIfOther (a : Full c p) (h : Only c p) (g : Choice Y)
    (u : ¬Beta (response c p Y (D c)) p) :
    Infinite (rowMap c p) := Classical.byContradiction fun fin => u (finiteForces a h g fin)

#print axioms finiteForces
#print axioms infiniteIfOther
end Actual
end FrontierResearch.Recover


```
