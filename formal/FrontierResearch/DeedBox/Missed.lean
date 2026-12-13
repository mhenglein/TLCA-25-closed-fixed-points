import FrontierResearch.Histories
import FrontierResearch.Interpret
import FrontierResearch.FiniteIterates

namespace FrontierResearch.DeedBox.Missed
open T Data D Histories FiniteIterates Factor BohmSeed
local infixl:70 " •ₗ " => T.app
variable {F A B X Y : Closed} {P Q : Closed → Prop}

def Hit (F X : Closed) := ∃ i, Beta X (candidate F i)
def Listed (l : List Closed) (X : Closed) := ∃ Y ∈ l, Beta X Y
def ClosedUnder (P : Closed → Prop) := ∀ {x y}, Beta x y → P x → P y

theorem hitClosed (F : Closed) : ClosedUnder (Hit F) := by
  rintro x y e ⟨i,h⟩
  exact ⟨i,e.symm.trans h⟩

theorem listClosed (l : List Closed) : ClosedUnder (Listed l) := by
  rintro x y e ⟨u,m,h⟩
  exact ⟨u,m,e.symm.trans h⟩

theorem listSearch (l : List Closed) : Search (Listed l) := by
  induction l with
  | nil =>
    have e : Listed [] = fun _ => False := by funext x; simp [Listed]
    rw [e]; exact emptySearch
  | cons y l ih =>
    have h : Search (fun x => Beta x y) :=
      ⟨fun x s => comparison.verify (p (p x (syntaxOf y)) s),
        comparison.build.after (.pair (.pair (.left .input) (.fixed _)) (.right .input)),
        fun x => comparison.correct x y⟩
    have e : Listed (y::l) = fun x => Beta x y ∨ Listed l x := by
      funext x
      simp [Listed]
    rw [e]; exact h.union ih

/-- At any depth the tag binds its own spine variable. -/
def tagCode (d : D) := p z (power (p z z) d (p z z))

theorem tagBuild : Build tagCode :=
  .pair (.fixed _) ((powerBuild _).two .input (.fixed _))

theorem tagCorrect {U : Type} (f : U → D) (d : D) :
    enc f (tag (depth d)) = tagCode d := by
  have h : enc (liftD f) (spine none (depth d)) = power (p z z) d (p z z) := by
    induction d with
    | z => rfl
    | p a b _ ih => rw [depth,spine,enc,power,ih]; rfl
  exact congrArg (p z) h

theorem halfBuild (e : Program) :
    Build (fun d => syntaxOf (half e (depth d))) := by
  simp only [syntaxOf,half,layer,const,emit,ren,tagRen,enc,tagCorrect]
  repeat' first | exact tagBuild | exact Build.fixed _ | apply Build.pair

theorem candidateBuild (F : Closed) :
    Build (fun d => syntaxOf (candidate F (depth d))) := by
  let e := compile (Generator.pad F AllPoints.U)
  have h := halfBuild e
  have t : Build (fun d => syntaxOf (tag (depth d))) := by
    simp only [syntaxOf,tagCorrect]
    exact tagBuild
  exact .pair (.pair (.pair (.pair h h) t) (.fixed (syntaxOf run)))
    (.fixed (syntaxOf (dataTerm e)))

theorem hitSearch (F : Closed) : Search (Hit F) := by
  let check := fun x s => comparison.verify (p (p x
    (syntaxOf (candidate F (depth (l s))))) (r s))
  refine ⟨check,comparison.build.after (.pair (.pair (.left .input)
    ((candidateBuild F).after (.left (.right .input)))) (.right (.right .input))),?_⟩
  intro X
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨s,h⟩ := (comparison.correct _ _).mp e
    exact ⟨p (unary i) s,by simp only [check,l,r,depthUnary]; exact h⟩
  · rintro ⟨s,h⟩
    exact ⟨_,(comparison.correct _ _).mpr ⟨_,h⟩⟩

def Route (A B : Closed) (P Q R : Closed → Prop) (X : Closed) :=
  ∃ H : Closed, P (H •ₗ A) ∧ Q (H •ₗ B) ∧ R (H •ₗ X)

variable {R : Closed → Prop}

/-- The first certificate component selects a closed operator. The
    remaining three are independent witnesses for the three outputs. -/
theorem routeSearch (A B : Closed) (p₀ : Search P) (q₀ : Search Q) (r₀ : Search R)
    (cp : ClosedUnder P) (cq : ClosedUnder Q) (cr : ClosedUnder R) :
    Search (Route A B P Q R) := by
  obtain ⟨f,hf,u⟩ := p₀
  obtain ⟨g,hg,v⟩ := q₀
  obtain ⟨h,hh,w⟩ := r₀
  let op := fun s => syntaxOf (Interpret.term (l s))
  let bad := p z z
  let test := fun x s => pick (f (p (op s) (syntaxOf A)) (l (r s)))
    (pick (g (p (op s) (syntaxOf B)) (l (r (r s))))
      (h (p (op s) x) (r (r (r s)))) bad) bad
  have t : Build (fun d => op (r d)) := Interpret.codeBuild.after (.left (.right .input))
  refine ⟨test,.casesD (hf.two (.pair t (.fixed _)) (.left (.right (.right .input))))
    (.casesD (hg.two (.pair t (.fixed _)) (.left (.right (.right (.right .input)))))
      (hh.two (.pair t (.left .input)) (.right (.right (.right (.right .input)))))
      (.fixed _)) (.fixed _),?_⟩
  intro x
  constructor
  · rintro ⟨H,a,b,c⟩
    obtain ⟨d,e⟩ := Interpret.covers H
    obtain ⟨i,y⟩ := (u _).mp (cp (Beta.app e.symm .refl) a)
    obtain ⟨j,k⟩ := (v _).mp (cq (Beta.app e.symm .refl) b)
    obtain ⟨m,n⟩ := (w _).mp (cr (Beta.app e.symm .refl) c)
    refine ⟨p d (p i (p j m)),?_⟩
    change pick (f (syntaxOf (Interpret.term d •ₗ A)) i)
      (pick (g (syntaxOf (Interpret.term d •ₗ B)) j)
        (h (syntaxOf (Interpret.term d •ₗ x)) m) bad) bad = z
    rw [y,k]; exact n
  · rintro ⟨s,e⟩
    let H := Interpret.term (l s)
    change pick (f (syntaxOf (H •ₗ A)) (l (r s)))
      (pick (g (syntaxOf (H •ₗ B)) (l (r (r s))))
        (h (syntaxOf (H •ₗ x)) (r (r (r s)))) bad) bad = z at e
    cases i : f (syntaxOf (H •ₗ A)) (l (r s)) with
    | p => rw [i] at e; cases e
    | z =>
      rw [i,pick] at e
      cases j : g (syntaxOf (H •ₗ B)) (l (r (r s))) with
      | p => rw [j] at e; cases e
      | z =>
        rw [j,pick] at e
        exact ⟨H,(u _).mpr ⟨_,i⟩,(v _).mpr ⟨_,j⟩,(w _).mpr ⟨_,e⟩⟩

def Gap (A B : Closed) (P Q : Closed → Prop) (X : Closed) :=
  ∀ H : Closed, P (H •ₗ A) → Q (H •ₗ B) → ¬ P (H •ₗ X) ∧ ¬ Q (H •ₗ X)

theorem diagonal (a : Fixed F A) (b : Fixed F B)
    (p₀ : Search P) (q₀ : Search Q) (cp : ClosedUnder P) (cq : ClosedUnder Q)
    (dis : ∀ x, P x → ¬ Q x) :
    ∃ x, Back F x ∧ Gap A B P Q (x 0) := by
  have l : Safe F A (Route A B P Q Q) := by
    rintro n X e ⟨H,u,_,v⟩
    exact dis _ u (cq (Beta.app .refl (e.trans (Tail.fixedIter a n))) v)
  have r : Safe F B (Route A B P Q P) := by
    rintro n X e ⟨H,_,u,v⟩
    exact dis _ (cp (Beta.app .refl (e.trans (Tail.fixedIter b n))) v) u
  obtain ⟨x,t,m,n⟩ := avoid listing (routeSearch A B p₀ q₀ q₀ cp cq cq)
    (routeSearch A B p₀ q₀ p₀ cp cq cp) l r
  exact ⟨x,t,fun H u v => ⟨fun g => n ⟨H,u,v,g⟩,fun g => m ⟨H,u,v,g⟩⟩⟩

open Injective (it itCongr)

def Outside (F : Closed) (l : List Closed) (X : Closed) :=
  Fixed F X ∧ ¬ Hit F X ∧ ¬ Listed l X

def CleanList (F : Closed) (l : List Closed) :=
  ∀ Y ∈ l, Fixed F Y ∧ ¬ Hit F Y

variable {l : List Closed}

theorem disjoint (c : CleanList F l) : ∀ x, Hit F x → ¬ Listed l x := by
  rintro x u ⟨y,m,e⟩
  exact (c y m).2 (hitClosed F e u)

theorem transport (e : Beta X Y) (f : Fixed F X) : Fixed F Y :=
  (Beta.app .refl e.symm).trans (f.trans e)

theorem hitFixed (h : Hit F X) : Fixed F X := by
  obtain ⟨i,q⟩ := h
  exact transport q.symm (fixedCandidate _ _)

theorem listFixed (c : CleanList F l) (h : Listed l X) : Fixed F X := by
  obtain ⟨y,m,e⟩ := h
  exact transport e.symm (c y m).1

def post (F H : Closed) : Closed := lam (ren some F •ₗ (ren some H •ₗ var none))

theorem applyPost (F H x : Closed) : Beta (post F H •ₗ x) (F •ₗ (H •ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,sub,cancel]
  exact .refl

theorem iterateMap (F H : Closed) (n : Nat) :
    ∃ K : Closed, ∀ x, Beta (K •ₗ x) (it F n (H •ₗ x)) := by
  induction n with
  | zero => exact ⟨H,fun _ => .refl⟩
  | succ n ih =>
    obtain ⟨K,e⟩ := ih
    exact ⟨post F K,fun x => (applyPost _ _ _).trans (.app .refl (e x))⟩

/-- Any successful return to a fixed point produces an additional
    missed class. H and n may be chosen after seeing the whole history. -/
theorem challenge (c : CleanList F l) (a : Fixed F A) (b : Fixed F B) :
    ∃ x, Back F x ∧ ∀ H : Closed, Hit F (H •ₗ A) → Listed l (H •ₗ B) →
      ∀ n, Fixed F (it F n (H •ₗ x 0)) → Outside F l (it F n (H •ₗ x 0)) := by
  obtain ⟨x,t,g⟩ := diagonal a b (hitSearch F) (listSearch l)
    (hitClosed F) (listClosed l) (disjoint c)
  refine ⟨x,t,?_⟩
  intro H u v n f
  obtain ⟨K,e⟩ := iterateMap F H n
  have s := g K (hitClosed F ((e A).trans (Tail.fixedIter (hitFixed u) n)).symm u)
    (listClosed l ((e B).trans (Tail.fixedIter (listFixed c v) n)).symm v)
  exact ⟨f,fun q => s.1 (hitClosed F (e _).symm q),
    fun q => s.2 (listClosed l (e _).symm q)⟩

def Routes (F A B : Closed) :=
  ∀ x, Back F x → ∃ H : Closed, Beta (H •ₗ A) A ∧ Beta (H •ₗ B) B ∧ Ends F (H •ₗ x 0)

theorem extra (c : CleanList F l) (a : Hit F A) (b : Listed l B)
    (r : Routes F A B) : ∃ Y, Outside F l Y := by
  obtain ⟨x,t,q⟩ := challenge c (hitFixed a) (listFixed c b)
  obtain ⟨H,u,v,h⟩ := r x t
  obtain ⟨n,f⟩ := (endsIff _ _).mp h
  exact ⟨_,q H (hitClosed F u.symm a) (listClosed l v.symm b) n f⟩

/-- If the finite list really is exhaustive, a single history defeats
    every such operator, even with unbounded time to reach a fixed point. -/
theorem obstruction (c : CleanList F l) (a : Hit F A) (b : Listed l B)
    (all : ∀ Y, Fixed F Y → Hit F Y ∨ Listed l Y) :
    ∃ x, Back F x ∧ ∀ H : Closed, Hit F (H •ₗ A) → Listed l (H •ₗ B) →
      ¬ Ends F (H •ₗ x 0) := by
  obtain ⟨x,t,q⟩ := challenge c (hitFixed a) (listFixed c b)
  refine ⟨x,t,?_⟩
  intro H u v h
  obtain ⟨n,f⟩ := (endsIff _ _).mp h
  have e := q H u v n f
  exact (all _ f).elim e.2.1 e.2.2

/-- Extract a finite list from the repository's negative finiteness premise. -/
theorem finiteCover (fin : ¬ Infinite F) :
    ∃ l, ∀ X, Fixed F X → Listed l X := by
  apply Classical.byContradiction
  intro z
  have fresh (s : List Closed) : ∃ Y, Fixed F Y ∧ ¬ Listed s Y := by
    apply Classical.byContradiction
    intro h
    exact z ⟨s,fun Y f => Classical.byContradiction fun e => h ⟨Y,f,e⟩⟩
  let pickOne := fun s => Classical.choose (fresh s)
  let rows : Nat → List Closed := Nat.rec [] (fun _ s => pickOne s :: s)
  let seq := fun i => pickOne (rows i)
  have h (i) : Fixed F (seq i) ∧ ¬ Listed (rows i) (seq i) :=
    Classical.choose_spec (fresh _)
  have before (i j : Nat) (a : i < j) : seq i ∈ rows j := by
    induction j with
    | zero => omega
    | succ j ih =>
      change seq i ∈ seq j :: rows j
      by_cases e : i = j
      · subst j; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih (by omega))
  apply fin
  refine ⟨seq,fun i => (h i).1,?_⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with p | p | p
  · exact ((h j).2 ⟨_,before i j p,e.symm⟩).elim
  · exact p
  · exact ((h i).2 ⟨_,before j i p,e⟩).elim

/-- No enumeration of the fixedness predicate itself is required. -/
theorem partition (fin : ¬ Infinite F) (cp : ClosedUnder P) :
    ∃ s, (∀ Y ∈ s, Fixed F Y ∧ ¬ P Y) ∧
      ∀ Y, Fixed F Y → P Y ∨ Listed s Y := by
  classical
  obtain ⟨s,h⟩ := finiteCover fin
  refine ⟨s.filter (fun Y => decide (Fixed F Y ∧ ¬ P Y)),?_,?_⟩
  · intro Y m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  intro Y f
  by_cases t : P Y
  · exact .inl t
  obtain ⟨Z,m,e⟩ := h Y f
  exact .inr ⟨Z,List.mem_filter.mpr ⟨m,decide_eq_true ⟨transport e f,
    fun q => t (cp e.symm q)⟩⟩,e⟩

/-- An operator total into a finite fixed set cannot separate any two inputs. -/
theorem constantFamily (fin : ¬ Infinite F) {H : Closed}
    (h : ∀ X, Fixed F (H •ₗ X)) (a b : Closed) : Beta (H •ₗ a) (H •ₗ b) := by
  apply Classical.byContradiction
  intro ne
  let s := [H •ₗ a]
  obtain ⟨t,d,v⟩ := partition fin (listClosed s)
  have l : Listed s (H •ₗ a) := ⟨_,List.mem_cons_self,.refl⟩
  have r : Listed t (H •ₗ b) := by
    apply (v _ (h b)).resolve_left
    rintro ⟨Y,m,e⟩
    have g : Y = H •ₗ a := List.mem_singleton.mp m
    exact ne (g ▸ e.symm)
  have dis : ∀ X, Listed s X → ¬ Listed t X := by
    rintro X u ⟨Y,m,e⟩
    exact (d _ m).2 (listClosed s e u)
  obtain ⟨x,_,w⟩ := diagonal (identFixed a) (identFixed b) (listSearch s)
    (listSearch t) (listClosed s) (listClosed t) dis
  exact (v _ (h (x 0))).elim (w H l r).1 (w H l r).2

/-- Parameterize the actual compiled loop by an arbitrary tag. -/
def halfAt {U : Type} (e : Program) (t : T U) : T U :=
  lam (const (emit e (var none •ₗ var none •ₗ ren some t)))

def loopAt {U : Type} (e : Program) (t : T U) : T U :=
  halfAt e t •ₗ halfAt e t •ₗ t

theorem halfSubAt {U V : Type} (e : Program) (t : T U) (s : U → T V) :
    sub s (halfAt e t) = halfAt e (sub s t) := by
  unfold halfAt const
  rw [sub,sub,BohmSeed.shift,emitSub,sub,BohmSeed.shift]; rfl

theorem loopAtFixed (e : Program) (t : Closed) : Fixed (later e) (loopAt e t) := by
  have q : Beta (halfAt e t •ₗ halfAt e t) (const (emit e (loopAt e t))) := by
    apply Beta.trans Beta.root
    unfold const
    rw [sub,BohmSeed.shift,emitSub,sub,cancel]
    exact .refl
  exact (packRead e _).symm.trans ((Beta.app q .refl).trans (constApply _ _)).symm

def family (e : Program) : Closed :=
  lam (loopAt e (var none) •ₗ run •ₗ dataTerm e)

theorem familyRun (e : Program) (t : Closed) :
    Beta (family e •ₗ t) (read e (loopAt e t)) := by
  apply Beta.trans Beta.root
  simp only [loopAt,sub,halfSubAt,run,up,dataTerm,subFold]
  exact .refl

def prog (F : Closed) := compile (Generator.pad F AllPoints.U)

theorem familyFixed (F t : Closed) : Fixed F (family (prog F) •ₗ t) :=
  transport (familyRun _ _).symm (Generator.unpadFixed (readFixed (loopAtFixed _ _)))

theorem exactTag (F : Closed) (i : Nat) :
    Beta (family (prog F) •ₗ tag i) (candidate F i) := by
  apply (familyRun _ _).trans
  simp only [loopAt,halfAt,tagRen]
  exact .refl

theorem allHitEqual (fin : ¬ Infinite F) (a : Hit F A) (b : Hit F B) : Beta A B := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact (u.trans (exactTag _ i).symm).trans
    ((constantFamily fin (familyFixed F) _ _).trans ((exactTag _ j).trans v.symm))

theorem actualHit (F : Closed) (i : Nat) : Hit F (candidate F i) := ⟨i,.refl⟩

theorem someMiss (fin : ¬ Infinite F) (two : ¬ Unique F) :
    ∃ B, Fixed F B ∧ ¬ Hit F B := by
  apply Classical.byContradiction
  intro h
  apply two
  exact ⟨_,fixedCandidate F 0,fun Y f => allHitEqual fin
    (Classical.byContradiction fun e => h ⟨Y,f,e⟩) (actualHit F 0)⟩

/-- No hit can distinguish the size of the missed part under finiteness.
    Every other fixed class is missed. -/
theorem finiteObstruction (fin : ¬ Infinite F) (a : Hit F A)
    (b : Fixed F B) (ne : ¬ Beta B A) :
    ∃ x, Back F x ∧ ∀ H : Closed, Beta (H •ₗ A) A →
      Fixed F (H •ₗ B) → ¬ Beta (H •ₗ B) A → ¬ Ends F (H •ₗ x 0) := by
  obtain ⟨s,c,h⟩ := partition fin (hitClosed F)
  have z (Y : Closed) (f : Fixed F Y) (e : ¬ Beta Y A) : Listed s Y :=
    (h Y f).resolve_left (fun u => e (allHitEqual fin u a))
  obtain ⟨x,t,q⟩ := obstruction c a (z B b ne) h
  exact ⟨x,t,fun H e g d => q H (hitClosed F e.symm a) (z _ g d)⟩

/-- The sufficient condition only asks for an operator on each
    individual history, with no uniformity or definability of the choice. -/
theorem routedInfinite (a : Hit F A) (b : Fixed F B) (ne : ¬ Beta B A)
    (r : Routes F A B) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  obtain ⟨x,t,q⟩ := finiteObstruction fin a b ne
  obtain ⟨H,u,v,h⟩ := r x t
  exact q H u (transport v.symm b) (fun e => ne (v.symm.trans e)) h

/-- A positive control. Identity has a genuine missed class: its
    identity input cannot contain the seed required at any candidate. -/
theorem identityMiss : ¬ Hit ident ident := by
  rintro ⟨i,e⟩
  let G := Generator.pad ident AllPoints.U
  have a : Recurrence.Avoids (compile G) i ident := by
    intro y b
    rw [Rigid.eq (normalRigid (m := ident) rfl) b]
    exact ⟨_,.refl,trivial⟩
  obtain ⟨k,w⟩ := Recurrence.exactTransfer (Tail.tracked G i) e.symm a
  have u := w _ (Bohm.nestChain _ _ (Probes.openPack (witness 1)) (Nat.le_refl k))
  rw [Tail.readSeedSub,sub,Nat.sub_zero,Bohm.closedSelf] at u
  have f : Fixed G (witness 1) := Generator.padFixed _ (identFixed _)
  have q := (Tail.truncClosed G i k (witness 1)).trans (Tail.fixedIter f _)
  exact Nat.zero_ne_one (witnessDistinct 0 1 (u.symm.trans q))

theorem identityControl (c : CleanList ident l) (b : Listed l ident) :
    ∃ Y, Outside ident l Y := by
  apply extra c (actualHit ident 0) b
  intro x _
  exact ⟨ident,identFixed _,identFixed _,_,identFixed _,meets .refl _⟩

theorem growMisses (b : Fixed F B) (m : ¬ Hit F B)
    (next : ∀ p : {l : List Closed // CleanList F l ∧ B ∈ l}, ∃ Y, Outside F p.val Y) :
    ∃ s : Nat → Closed, (∀ i, Fixed F (s i) ∧ ¬ Hit F (s i)) ∧
      ∀ i j, Beta (s i) (s j) → i = j := by
  let Pool := {l : List Closed // CleanList F l ∧ B ∈ l}
  let y (p : Pool) := Classical.choose (next p)
  have ok (p : Pool) : Outside F p.val (y p) := Classical.choose_spec (next p)
  let init : Pool := ⟨[B],by
    refine ⟨?_,List.mem_cons_self⟩
    intro Y h
    have e := List.mem_singleton.mp h
    subst Y; exact ⟨b,m⟩⟩
  let add (p : Pool) : Pool := ⟨y p :: p.val,by
    refine ⟨?_,List.mem_cons_of_mem _ p.property.2⟩
    intro Y h
    rcases List.mem_cons.mp h with rfl|u
    · exact ⟨(ok p).1,(ok p).2.1⟩
    · exact p.property.1 _ u⟩
  let pools : Nat → Pool := Nat.rec init (fun _ p => add p)
  let s := fun i => y (pools i)
  have before (i j : Nat) (p : i < j) : s i ∈ (pools j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      change s i ∈ s j :: (pools j).val
      by_cases e : i = j
      · subst j; exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih (by omega))
  refine ⟨s,fun i => ⟨(ok _).1,(ok _).2.1⟩,?_⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with p | p | p
  · exact ((ok (pools j)).2.2 ⟨_,before i j p,e.symm⟩).elim
  · exact p
  · exact ((ok (pools i)).2.2 ⟨_,before j i p,e⟩).elim

/-- A history-dependent choice suffices for infinitely many genuinely
    missed classes, even if the padded family also has infinite range. -/
theorem infinitelyMissed (a : Hit F A) (b : Fixed F B) (m : ¬ Hit F B)
    (r : Routes F A B) :
    ∃ s : Nat → Closed, (∀ i, Fixed F (s i) ∧ ¬ Hit F (s i)) ∧
      ∀ i j, Beta (s i) (s j) → i = j := by
  exact growMisses b m (fun p =>
    extra p.property.1 a (show Listed p.val B from ⟨_,p.property.2,.refl⟩) r)

/-- Interpolation by a total family suffices. The selector here only
    needs to hit the two anchors at two arbitrary inputs. -/
theorem interpolate {H : Closed} (a : Hit F A) (b : Fixed F B) (m : ¬ Hit F B)
    (total : ∀ t, Fixed F (H •ₗ t)) (u : Beta (H •ₗ X) A) (v : Beta (H •ₗ Y) B) :
    ∃ s : Nat → Closed, (∀ i, Fixed F (s i) ∧ ¬ Hit F (s i)) ∧
      ∀ i j, Beta (s i) (s j) → i = j := by
  have step (p : {l : List Closed // CleanList F l ∧ B ∈ l}) :
      ∃ Z, Outside F p.val Z := by
    obtain ⟨x,_,g⟩ := diagonal (identFixed X) (identFixed Y) (hitSearch F)
      (listSearch p.val) (hitClosed F) (listClosed p.val) (disjoint p.property.1)
    exact ⟨_,total (x 0),g H (hitClosed F u.symm a) ⟨_,p.property.2,v⟩⟩
  -- Use the same list extension argument as for history-dependent returns.
  exact growMisses b m step

end FrontierResearch.DeedBox.Missed
