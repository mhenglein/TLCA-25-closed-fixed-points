import FrontierResearch.Tail

/-! Before reaching a fixed point, observe finite iterates on Ω.
    A single universal padding term covers any missing closed subtree. -/
namespace FrontierResearch.FiniteIterates
open T Factor BohmSeed Bohm Recurrence Generator AllPoints
open Injective (it itCongr itAdd)
open Probes (sol solFixed)
open Tail (readSeed trunc truncClosed)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F H X Y D Z : Closed} {i j n : Nat} {v : T Bool}

def varies (F H : Closed) := ∀ k, ∃ X Y : Closed,
  ¬ Beta (H ·ₗ it F k X) (H ·ₗ it F k Y)

def full (F H : Closed) (n : Nat) :=
  ∀ W, Beta (H ·ₗ it F n omegaTerm) W → Universal W

/-- A closed occurrence survives substitution for the free variables. -/
theorem partSub {m : T A} (h : Part D m) (s : A → T B) : Part D (sub s m) := by
  induction h generalizing B with
  | here => rw [closedSub]; exact .here
  | left _ ih => exact .left (ih s)
  | right _ ih => exact .right (ih s)
  | under _ ih => exact .under (ih _)

theorem generatesSub {m : T A} (h : Generates m D) (s : A → T B) :
    Generates (sub s m) D := by
  obtain ⟨q,r,w⟩ := h
  exact ⟨_,Probes.subRed s r,partSub w s⟩

/-- Keep one ordinary variable separate from the seed generations. -/
def ordinary (_ : Unit) : Option Nat := none

def putSlots (X : Closed) (u : Nat → Closed) : Option Nat → Closed
  | none => X
  | some d => u d

theorem markedSol (F : Closed) (j : Nat) :
    Track (compile F) j ordinary some (closedIn (sol F j)) (readSeed F j (var (some 0))) := by
  have t := (Tail.tracked F j).rename (u := Empty.elim) (v := some) (f' := ordinary)
    (g' := some) (fun x => nomatch x) (fun _ => rfl)
  rw [renAsSub some, Tail.readSeedSub] at t
  exact t

/-- Erase all generations, leaving the ordinary input arbitrary.
    No test for membership in a β-class is made by a λ-term. -/
theorem transfer {m : T Unit} {l : T (Option Nat)}
    (a : Track (compile F) j ordinary some m l)
    (b : Beta (sub (fun _ => omegaTerm) m) Z) (g : Generates (seed (compile F) j : Closed) D)
    (h : ¬ Generates Z D) :
    ∃ k, ∀ X : Closed, ∀ s t : Nat → Closed, Chain (compile F) j id s k →
      Chain (compile F) j id t k → Beta (sub (putSlots X s) l) (sub (putSlots X t) l) := by
  obtain ⟨_,r,f⟩ := churchRosser.mp b
  obtain ⟨q,d,e⟩ := Probes.pullRed (s := fun _ : Unit => omegaTerm) (fun _ => .inr rfl) r
  have miss : ¬ Generates q D := by
    intro u
    have w := generatesSub u (fun _ => omegaTerm)
    rw [e] at w
    exact h (generatesBack f w)
  obtain ⟨_,p,k,w⟩ := a.red d
  rw [noMarks p (lacksFromMissing g miss)] at w
  refine ⟨k,?_⟩
  intro X s t hs ht
  have u := w (putSlots X s) (fun d a => hs d a)
  have z := w (putSlots X t) (fun d a => ht d a)
  rw [subRen] at u z
  exact u.trans z.symm

/-- In the first coordinate a free variable, in the second
    the chosen tagged fixed point. -/
theorem rightCut (b : Beta (sub (fill omegaTerm (sol F j)) v) Z)
    (g : Generates (seed (compile F) j : Closed) D) (h : ¬ Generates Z D) :
    ∃ k, ∀ m, k ≤ m → ∀ X Y : Closed,
      Beta (sub (fill X (it F (m+1) Y)) v) (sub (fill X (sol F j)) v) := by
  have a : Track (compile F) j ordinary some
      (sub (fill (var ()) (closedIn (sol F j))) v)
      (sub (fill (var none) (readSeed F j (var (some 0)))) v) := by
    apply trackSub
    intro x
    cases x with
    | false => exact .sym ()
    | true => exact markedSol _ _
  have e : Beta (sub (fun _ => omegaTerm) (sub (fill (var ()) (closedIn (sol F j))) v)) Z := by
    rw [subFill,closedSub,closedSelf,sub]; exact b
  obtain ⟨k,w⟩ := transfer a e g h
  refine ⟨k,?_⟩
  intro m p X Y
  have u := w X _ (fun _ => seed (compile F) j) (nestChain _ _ (pack Y) p)
    (fun _ _ => seedUnfold _ _)
  rw [subFill,subFill,Tail.readSeedSub,Tail.readSeedSub,sub,sub,sub,sub] at u
  have eq : readSeed F j (seed (compile F) j : Closed) = sol F j := by
    simp only [readSeed,closedSelf]; rfl
  change Beta (sub (fill X (trunc F j m Y)) v)
    (sub (fill X (readSeed F j (seed (compile F) j))) v) at u
  rw [eq] at u
  exact (betaFill .refl (truncClosed _ _ _ _).symm _).trans u

def rev (v : T Bool) := sub (fill (var true) (var false)) v

theorem revSub (X Y : Closed) (v : T Bool) :
    sub (fill X Y) (rev v) = sub (fill Y X) v := by
  rw [rev,subFill]; rfl

theorem leftCut (b : Beta (sub (fill (sol F i) omegaTerm) v) Z)
    (g : Generates (seed (compile F) i : Closed) D) (h : ¬ Generates Z D) :
    ∃ k, ∀ m, k ≤ m → ∀ X Y : Closed,
      Beta (sub (fill (it F (m+1) X) Y) v) (sub (fill (sol F i) Y) v) := by
  rw [← revSub] at b
  obtain ⟨k,w⟩ := rightCut b g h
  exact ⟨k,fun m a x y => by rw [← revSub,← revSub y (sol F i)]; exact w m a y x⟩

/-- One cutoff for all pairs. Cutting in the two possible orders gives
    equality of the observed values after the same number of iterations. -/
theorem collapse (p : ∀ X : Closed,
    Beta (sub (fill X (sol F j)) v) (H ·ₗ it F n X) ∧
    Beta (sub (fill (sol F i) X) v) (H ·ₗ it F n X))
    (b : Beta (H ·ₗ it F n omegaTerm) Z)
    (gi : Generates (seed (compile F) i : Closed) D)
    (gj : Generates (seed (compile F) j : Closed) D)
    (h : ¬ Generates Z D) : ¬ varies F H := by
  obtain ⟨k,r⟩ := rightCut ((p _).1.trans b) gj h
  obtain ⟨l,s⟩ := leftCut ((p _).2.trans b) gi h
  let m := max k l
  intro d
  obtain ⟨x,y,a⟩ := d ((m+1)+n)
  rw [itAdd F (m+1) n x,itAdd F (m+1) n y] at a
  have u := r m (Nat.le_max_left ..) (it F (m+1) x) y
  have w := s m (Nat.le_max_right ..) x (it F (m+1) y)
  exact a ((u.trans (p _).1).symm.trans (w.trans (p _).2))

/-- A repeated solution imposes one threshold even when the observer
    is chosen later, with knowledge of n. -/
def eventual (F : Closed) := ∃ k, ∀ n, k ≤ n → ∀ H : Closed, varies F H → full F H n

theorem collision (eq : Beta (sol (pad F U) i) (sol (pad F U) j)) (ne : i ≠ j) :
    eventual F := by
  let G := pad F U
  have p : Beta G F := constApply _ _
  obtain ⟨k,a⟩ := Probes.axes eq ne
  refine ⟨k+1,?_⟩
  rintro (_ | n) b
  · cases b
  intro H d W e D
  obtain ⟨v,c⟩ := a n (Nat.le_of_succ_le_succ b)
  have r (X : Closed) :
      Beta (sub (fill X (sol G j)) (closedIn H ·ₗ v)) (H ·ₗ it G (n+1) X) ∧
      Beta (sub (fill (sol G i) X) (closedIn H ·ₗ v)) (H ·ₗ it G (n+1) X) := by
    simp only [sub,closedSub,closedSelf]
    exact ⟨.app .refl (c X).1,.app .refl (c X).2⟩
  have move : varies G H := by
    intro n
    obtain ⟨x,y,w⟩ := d n
    refine ⟨x,y,fun z => w ?_⟩
    exact (Beta.app .refl (itCongr p.symm n .refl)).trans
      (z.trans (.app .refl (itCongr p n .refl)))
  have gen (i : Nat) : Generates (seed (compile G) i : Closed) D :=
    throughTerm (seedGenerates F U i) (universalU D)
  exact Classical.byContradiction fun miss =>
    collapse r ((Beta.app .refl (itCongr p (n+1) .refl)).trans e)
      (gen i) (gen j) miss move

/-- The fixed sequence depends only on F, even if each finite test
    picks its own observer, representative, and missing subtree. -/
def candidate (F : Closed) (i : Nat) := sol (pad F U) i

theorem fixedCandidate (F : Closed) (i : Nat) : Fixed F (candidate F i) :=
  unpadFixed (solFixed _ _)

theorem separate (q : ¬ eventual F) (h : Beta (candidate F i) (candidate F j)) : i = j := by
  by_cases p : i = j
  · exact p
  exact (q (collision h p)).elim

theorem alternatives (F : Closed) : eventual F ∨ Infinite F := by
  by_cases h : eventual F
  · exact .inl h
  exact .inr ⟨candidate F,fixedCandidate F,fun _ _ d => separate h d⟩

theorem unbounded (p : ∀ k, ∃ n, k ≤ n ∧ ∃ H : Closed, varies F H ∧ ¬ full F H n) :
    Infinite F := by
  rcases alternatives F with ⟨k,a⟩ | u
  · obtain ⟨n,b,H,h,d⟩ := p k
    exact (d (a n b H h)).elim
  exact u

theorem identityVaries (h : ¬ Unique F) : varies F ident := by
  intro n
  apply Classical.byContradiction
  intro d
  apply h
  refine ⟨point F,pointFixed _,fun y hy => ?_⟩
  have w : Beta (ident ·ₗ it F n y) (ident ·ₗ it F n (point F)) :=
    Classical.byContradiction (fun v => d ⟨_,_,v⟩)
  exact ((identFixed _).trans (Tail.fixedIter hy n)).symm.trans
    (w.trans ((identFixed _).trans (Tail.fixedIter (pointFixed F) n)))

theorem necessary (a : ¬ Unique F) (b : ¬ Infinite F) :
    ∃ k, ∀ n, k ≤ n → ∀ W, Beta (it F n omegaTerm) W → Universal W := by
  obtain ⟨k,u⟩ := (alternatives F).resolve_right b
  exact ⟨k,fun n h W d => u n h ident (identityVaries a) W ((identFixed _).trans d)⟩

/-! A test where the observation is essential. All positive iterates
    are universal, but decoding the pair gives a rigid finite term on Ω. -/
theorem rawUniversal (F : Closed) (n : Nat) : full (transform F) ident (n+1) := by
  intro W h
  have e := (identFixed _).symm.trans h
  exact (fromReducts ((putTake _ _).symm.trans e) (fun _ => putRed)).1

theorem sizePart {m : T A} (h : Part D m) : nodes D ≤ nodes m := by
  induction h with
  | here => rw [closedIn,nodesRen]; exact Nat.le_refl _
  | left _ ih | right _ ih | under _ ih => rw [nodes]; omega

theorem notFullRigid (h : Rigid X) : ¬ Universal X := by
  intro p
  let e := compile ident
  obtain ⟨_,r,w⟩ := p (seed e (nodes X))
  rw [Rigid.eq h r] at w
  exact Nat.not_lt_of_le (sizePart w) (seedLarge _ _)

def extract : Closed := lam (var none ·ₗ ren some (const ident))

theorem extractApply (X : Closed) : Beta (extract ·ₗ X) (take ident X) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]; exact .refl

theorem skipAll (n : Nat) (X : Closed) :
    Beta (extract ·ₗ it (transform ident) n X) (take ident X) := by
  induction n with
  | zero => exact extractApply _
  | succ n ih =>
    apply Beta.trans (extractApply _)
    apply Beta.trans (takeCongr _ (putTake _ _))
    exact (takePut _ _).trans ((identFixed _).trans ((extractApply _).symm.trans ih))

theorem extractVaries : varies (transform ident) extract := by
  have u (i : Nat) (n : Nat) :=
    (skipAll n (put (witness i))).trans ((takePut _ _).trans (identFixed _))
  intro n
  refine ⟨put (witness 0),put (witness 1),fun h => ?_⟩
  cases witnessDistinct 0 1 ((u _ _).symm.trans (h.trans (u _ _)))

theorem observedRigid : Rigid (take ident omegaTerm) := by
  intro n h
  cases h with
  | app l r =>
    rw [omegaControl.2.1 _ (.step l .refl),normalRigid (m := const ident) rfl r]
    rfl

theorem lostAfterObservation (n : Nat) : ¬ full (transform ident) extract n :=
  fun h => notFullRigid observedRigid (h _ (skipAll _ _))

theorem byObservation : Infinite (transform ident) :=
  unbounded (fun k => ⟨k,Nat.le_refl _,_,extractVaries,lostAfterObservation k⟩)

theorem identityControl : Infinite ident := by
  apply unbounded
  intro k
  have h : ¬ Unique ident := by
    rintro ⟨z,_,p⟩
    cases witnessDistinct 0 1 ((p _ (identFixed _)).trans (p _ (identFixed _)).symm)
  refine ⟨k,Nat.le_refl _,_,identityVaries h,fun d => ?_⟩
  have r : Rigid omegaTerm := fun t => omegaControl.2.1 _ (.step t .refl)
  exact notFullRigid r (d _ ((identFixed _).trans (Tail.fixedIter (identFixed _) k)))

theorem constantControl (H X : Closed) : ¬ varies (const X) H := by
  intro p
  obtain ⟨x,y,h⟩ := p 1
  exact h (.app .refl ((constApply _ _).trans (constApply _ _).symm))

end FrontierResearch.FiniteIterates
