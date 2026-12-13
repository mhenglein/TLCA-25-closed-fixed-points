import FrontierResearch.Bohm

/-! When the other seed can be eliminated, an observation in the collision
    argument can be replaced by an exact open equation. -/
namespace FrontierResearch.Recurrence
open T Factor BohmView BohmSeed Bohm
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n p q : T A} {x y : A}

def Recurrent (m : T A) : Prop := ∀ n, Red m n → Red n m

theorem unrenameStep (m : T A) {r : A → B} {t : T B} (h : Par (ren r m) t) :
    ∃ z, Par m z ∧ t = ren r z := by
  induction m generalizing B with
  | var => cases h; exact ⟨_,.var _,rfl⟩
  | lam _ ih =>
    cases h with
    | lam a =>
      obtain ⟨_,u,rfl⟩ := ih a
      exact ⟨_,.lam u,rfl⟩
  | app a b ih jh =>
    rw [ren] at h
    generalize e : ren r a = l at h
    cases h with
    | app u w =>
      rw [← e] at u
      obtain ⟨_,p,rfl⟩ := ih u
      obtain ⟨_,q,rfl⟩ := jh w
      exact ⟨_,.app p q,rfl⟩
    | root u w =>
      obtain ⟨_,q,rfl⟩ := jh w
      cases a with
      | var | app => contradiction
      | lam a =>
        rw [ren] at e
        cases e
        obtain ⟨_,p,d⟩ := ih (.lam u)
        cases p with
        | lam p =>
          rw [ren] at d
          cases d
          exact ⟨_,.root p q,(contractRen _ _ _).symm⟩

theorem unrename (m : T A) {r : A → B} {t : T B} (h : Red (ren r m) t) :
    ∃ z, Red m z ∧ t = ren r z := by
  generalize e : ren r m = a at h
  induction h generalizing m with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨_,p,w⟩ := unrenameStep _ a
    obtain ⟨_,q,z⟩ := ih _ w.symm
    exact ⟨_,.step p q,z⟩

theorem packStep (X : Closed) {Y : Closed} (h : Par (pack X) Y) :
    ∃ Z, Par X Z ∧ Y = pack Z := by
  cases h with
  | lam a =>
    cases a with
    | app l r =>
      cases l
      obtain ⟨_,p,rfl⟩ := unrenameStep X r
      exact ⟨_,p,rfl⟩

theorem packRed (X : Closed) {Y : Closed} (h : Red (pack X) Y) :
    ∃ Z, Red X Z ∧ Y = pack Z := by
  generalize e : pack X = a at h
  induction h generalizing X with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step a _ ih =>
    rw [← e] at a
    obtain ⟨_,p,w⟩ := packStep _ a
    obtain ⟨_,q,z⟩ := ih _ w.symm
    exact ⟨_,.step p q,z⟩

theorem packRecurrent {X : Closed} (h : Recurrent X) : Recurrent (pack X) := by
  intro Y r
  obtain ⟨Z,p,rfl⟩ := packRed X r
  exact .lam (.app .refl ((h Z p).map (fun d => d.rename some)))

/-- The opposite direction to Mask.pull. When we reduce the open term,
    an already hidden free head remains hidden. -/
theorem pushStep (d : Mask x m n) (a : Par m p) :
    ∃ q, Par n q ∧ Mask x p q := by
  induction a with
  | var => exact ⟨_,.refl _,d⟩
  | lam _ ih =>
    cases d with
    | hide w => cases w
    | lam b =>
      obtain ⟨_,u,v⟩ := ih b
      exact ⟨_,.lam u,.lam v⟩
  | app u w ih jh =>
    cases d with
    | hide h => exact ⟨_,.refl _,.hide (h.par (.app u w))⟩
    | app l r =>
      obtain ⟨_,p,a⟩ := ih l
      obtain ⟨_,q,b⟩ := jh r
      exact ⟨_,.app p q,.app a b⟩
  | root u w ih jh =>
    cases d with
    | hide h => cases h with | app v => cases v
    | app l r =>
      cases l with
      | hide h => cases h
      | lam l =>
        obtain ⟨_,p,a⟩ := ih l
        obtain ⟨_,q,b⟩ := jh r
        refine ⟨_,.root p q,a.subst rfl ?_⟩
        intro i
        cases i with
        | none => exact b
        | some => exact .var

theorem push (d : Mask x m n) (a : Red m p) :
    ∃ q, Red n q ∧ Mask x p q := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,d⟩
  | step u _ ih =>
    obtain ⟨_,p,a⟩ := pushStep d u
    obtain ⟨_,q,b⟩ := ih a
    exact ⟨_,.step p q,b⟩

theorem pushClosed {X : Closed} (h : Mask x m (closedIn X)) (a : Red m p) :
    ∃ Y : Closed, Mask x p (closedIn Y) := by
  obtain ⟨_,r,d⟩ := push h a
  obtain ⟨_,_,rfl⟩ := unrename X r
  exact ⟨_,d⟩

/-- A free head distinct from the exception survives in the image. -/
theorem visibleHead (d : Head x m) (h : Mask y m n) (a : x ≠ y) : Head x n := by
  induction d generalizing n with
  | var =>
    cases h with
    | hide v => cases v; exact (a rfl).elim
    | var => exact .var
  | app u ih =>
    cases h with
    | hide v =>
      cases v with
      | app w =>
        have eq : ∀ {t : T _}, Head x t → Head y t → x = y := by
          intro t p q
          induction p with
          | var => cases q; rfl
          | app _ k => cases q with | app z => exact k z
        exact (a (eq u w)).elim
    | app p _ => exact .app (ih p)

theorem noFreshHead {f : B → A} (t : T B) (fresh : ∀ i, f i ≠ x) :
    ¬ Head x (ren f t) := by
  induction t with
  | var j => intro e; cases e; exact fresh j rfl
  | lam => intro e; cases e
  | app _ _ l _ => intro e; cases e with | app v => exact l fresh v

theorem maskLam {f : B → A} {t : T (Option A)} {z : T B}
    (a : Mask x (lam t) (ren f z)) :
    ∃ z' : T (Option B), Mask (some x) t (ren (Option.map f) z') := by
  cases z with
  | var | app => rw [ren] at a; cases a with | hide h => cases h
  | lam w =>
    rw [ren] at a
    cases a with
    | hide h => cases h
    | lam u => exact ⟨_,u⟩

theorem maskApp {f : B → A} {z : T B}
    (h : ¬ Head x (app m n)) (a : Mask x (app m n) (ren f z)) :
    ∃ l r : T B, Mask x m (ren f l) ∧ Mask x n (ren f r) := by
  cases z with
  | var | lam => rw [ren] at a; cases a with | hide e => exact (h e).elim
  | app _ _ =>
    rw [ren] at a
    cases a with
    | hide e => exact (h e).elim
    | app l r => exact ⟨_,_,l,r⟩

/-- At a joint reduct both projections have closed images. Hence neither
    free exception can occur first. Bound variables are preserved. -/
theorem fillUnique {f : B → A} {s t : A → T C} (z w : T B)
    (a : Mask x m (ren f z)) (b : Mask y m (ren f w))
    (ne : x ≠ y) (fx : ∀ j, f j ≠ x) (fy : ∀ j, f j ≠ y)
    (eq : ∀ j, s (f j) = t (f j)) : sub s m = sub t m := by
  induction m generalizing B C with
  | var i =>
    cases z with
    | var j =>
      rw [ren] at a
      cases a with
      | hide h => exact (noFreshHead w fx (visibleHead h b ne)).elim
      | var => exact eq j
    | app | lam =>
      rw [ren] at a
      cases a with | hide h => exact (noFreshHead w fx (visibleHead h b ne)).elim
  | lam _ ih =>
    obtain ⟨_,u⟩ := maskLam a
    obtain ⟨_,v⟩ := maskLam b
    apply congrArg lam
    refine ih _ _ u v (fun e => ne (Option.some.inj e)) (avoidSome fx) (avoidSome fy) ?_
    intro j
    cases j with
    | none => rfl
    | some j => exact congrArg (ren some) (eq j)
  | app _ _ ih jh =>
    obtain ⟨_,_,u,v⟩ := maskApp (fun h => noFreshHead w fx (visibleHead h b ne)) a
    obtain ⟨_,_,p,q⟩ := maskApp (fun h => noFreshHead z fy (visibleHead h a (Ne.symm ne))) b
    rw [sub,sub,ih _ _ u p ne fx fy eq,jh _ _ v q ne fx fy eq]

theorem pullClosed {X : Closed} (h : Mask x m n) (a : Beta n (closedIn X)) :
    ∃ p, Red m p ∧ ∃ Y : Closed, Mask x p (closedIn Y) := by
  obtain ⟨_,r,d⟩ := churchRosser.mp a
  obtain ⟨_,_,rfl⟩ := unrename X d
  obtain ⟨_,u,z⟩ := h.pullRed r
  exact ⟨_,u,_,z⟩

theorem perpendicular {m n p : T Bool} {X Y : Closed}
    (left : Mask false m n) (right : Mask true m p)
    (a : Beta n (closedIn X)) (b : Beta p (closedIn Y))
    (s t : Bool → Closed) : Beta (sub s m) (sub t m) := by
  obtain ⟨_,r,_,u⟩ := pullClosed left a
  obtain ⟨_,d,_,w⟩ := pullClosed right b
  obtain ⟨_,v,z⟩ := r.confluent d
  obtain ⟨P,h⟩ := pushClosed u v
  obtain ⟨Q,k⟩ := pushClosed w z
  have eq := fillUnique (s := s) (t := t) P Q h k (by decide)
    (fun x => nomatch x) (fun x => nomatch x) (fun x => nomatch x)
  have lift (f : Bool → Closed) := (r.trans v).map (f := sub f)
    (fun a => a.subst (fun _ => .refl _))
  apply (lift s).sound.trans
  rw [eq]
  exact (lift t).sound.symm

variable {e : Program} {i j : Nat} {X Y Z F : Closed} {t : T Bool}

/-- No literal occurrence of this closed seed, at any binder depth. -/
def Lacks (e : Program) (i : Nat) {A : Type} : T A → Prop
  | var _ => True
  | lam b => Lacks e i b
  | app l r => app l r ≠ seed e i ∧ Lacks e i l ∧ Lacks e i r

/-- Every reduct of X has a further reduct avoiding the seed. -/
def Avoids (e : Program) (i : Nat) (X : Closed) : Prop :=
  ∀ Y, Red X Y → ∃ Z, Red Y Z ∧ Lacks e i Z

/-- The solution may be different for each index. -/
def Available (e : Program) (i : Nat) : Prop :=
  ∃ X, Fixed (later e) X ∧ Avoids e i X

theorem noMarks {f : A → B} {g : Nat → B} {l : T B}
    (h : Track e i f g m l) (a : Lacks e i m) : l = ren f m := by
  induction h with
  | token => exact (a.1 rfl).elim
  | sym => rfl
  | ap _ _ ih jh => rw [ren,ih a.2.1,jh a.2.2]
  | abs _ ih => exact congrArg lam (ih a)

theorem exactTransfer {f : Empty → B} {g : Nat → B} {l : T B}
    (h : Track e i f g Y l) (b : Beta Y X) (a : Avoids e i X) :
    ∃ k, ∀ {C : Type} (s : B → T C), Chain e i g s k → Beta (sub s l) (closedIn X) := by
  obtain ⟨_,u,w⟩ := churchRosser.mp b
  obtain ⟨Z,d,clean⟩ := a _ w
  obtain ⟨_,h',k,j⟩ := h.red (u.trans d)
  rw [noMarks h' clean] at j
  refine ⟨k,?_⟩
  intro C s hs
  have v := j s hs
  rw [subRen] at v
  have p : (fun x : Empty => s (f x)) = fun x => var (Empty.elim x) := by
    funext x; cases x
  rw [p,← renAsSub] at v
  exact v.trans (weaken (w.trans d).sound.symm Empty.elim)

theorem exactRight (h : Recovers e i j t) (hx : Fixed (later e) X)
    (a : Avoids e j X) :
    ∃ k, ∀ N, k ≤ N → Beta (sub (fill (closedIn X) (var true)) (cut e i j N t))
      (closedIn X) := by
  have u : Track e j Empty.elim id (sub (fill (const X) (seed e j)) t)
      (sub (fill (closedIn (const X)) (var 0)) t) := by
    apply trackSub
    intro z
    cases z with
    | false => exact Track.plain _
    | true => exact .token 0
  obtain ⟨k,w⟩ := exactTransfer u (h X hx).1 a
  refine ⟨k,?_⟩
  intro N hN
  have v := w _ (nestChain e j (var true) hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at v
  rw [cutSub]
  exact (betaFill (nestLift hx i N) .refl t).trans v

theorem exactLeft (h : Recovers e i j t) (hx : Fixed (later e) X)
    (a : Avoids e i X) :
    ∃ k, ∀ N, k ≤ N → Beta (sub (fill (var false) (closedIn X)) (cut e i j N t))
      (closedIn X) := by
  have u : Track e i Empty.elim id (sub (fill (seed e i) (const X)) t)
      (sub (fill (var 0) (closedIn (const X))) t) := by
    apply trackSub
    intro z
    cases z with
    | false => exact .token 0
    | true => exact Track.plain _
  obtain ⟨k,w⟩ := exactTransfer u (h X hx).2 a
  refine ⟨k,?_⟩
  intro N hN
  have v := w _ (nestChain e i (var false) hN)
  rw [subFill,closedSub,sub,Nat.sub_zero] at v
  rw [cutSub]
  exact (betaFill .refl (nestLift hx j N) t).trans v

theorem availableUnique (eq : Beta (loop e i) (loop e j)) (ne : i ≠ j)
    (ai : Available e i) (aj : Available e j) : Unique (later e) := by
  obtain ⟨X,hx,ax⟩ := ai
  obtain ⟨Y,hy,ay⟩ := aj
  obtain ⟨t,h⟩ := collision eq ne
  obtain ⟨k,u⟩ := exactLeft h hx ax
  obtain ⟨l,w⟩ := exactRight h hy ay
  let N := max k l
  have m : Mask false (cut e i j N t)
      (sub (fill (closedIn Y) (var true)) (cut e i j N t)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have n : Mask true (cut e i j N t)
      (sub (fill (var false) (closedIn X)) (cut e i j N t)) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  refine ⟨X,hx,?_⟩
  intro Z hz
  have s := perpendicular m n (w N (Nat.le_max_right ..)) (u N (Nat.le_max_left ..))
    (fill Z (loop e j)) (fill X (loop e j))
  exact (recoverCut h hz N).symm.trans (s.trans (recoverCut h hx N))

theorem availableSequence (f : Nat → Nat) (inj : ∀ i j, f i = f j → i = j)
    (h : ∀ k, Available e (f k)) : Unique (later e) ∨ Infinite (later e) := by
  by_cases a : Unique (later e)
  · exact .inl a
  refine .inr ⟨fun k => loop e (f k), fun _ => loopFixed _ _,?_⟩
  intro i j eq
  by_cases same : f i = f j
  · exact inj _ _ same
  · exact (a (availableUnique eq same (h i) (h j))).elim

def nodes {A : Type} : T A → Nat
  | var _ => 1
  | lam b => nodes b + 1
  | app l r => nodes l + nodes r + 1

theorem nodesRen (m : T A) (f : A → B) : nodes (ren f m) = nodes m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih jh => rw [ren,nodes,nodes,ih,jh]
  | lam _ ih => rw [ren,nodes,nodes,ih]

theorem tagLarge (i : Nat) : i < nodes (tag i : T A) := by
  have p : i < nodes (spine (none : Option A) i) := by
    induction i with
    | zero => exact Nat.zero_lt_succ _
    | succ k ih => rw [spine,nodes]; omega
  rw [tag,nodes]; omega

theorem seedLarge (e : Program) (i : Nat) : i < nodes (seed e i : T A) := by
  have a := tagLarge (A := Option A) i
  simp only [seed,half,layer,const,emit,nodes,nodesRen]
  omega

theorem smallLacks (e : Program) (h : nodes m ≤ i) : Lacks e i m := by
  induction m with
  | var => trivial
  | lam _ ih => rw [nodes] at h; exact ih (by omega)
  | app l r ih jh =>
    refine ⟨fun d => ?_,ih ?_,jh ?_⟩
    · rw [d] at h
      exact Nat.not_lt_of_le h (seedLarge e i)
    · rw [nodes] at h; omega
    · rw [nodes] at h; omega

theorem recurrentAvoids (e : Program) (a : Recurrent X) (h : nodes X ≤ i) :
    Avoids e i X := fun Y b => ⟨X,a Y b,smallLacks e h⟩

/-- No assumption about whether X reduces to an abstraction or a normal form. -/
theorem recurrentPoint (h : Fixed F X) (a : Recurrent X) : Unique F ∨ Infinite F := by
  let f := fun k => nodes (pack X) + k
  have h' : ∀ k, Available (compile F) (f k) := fun k =>
    ⟨pack X,packFixed h,recurrentAvoids _ (packRecurrent a) (Nat.le_add_right ..)⟩
  exact (availableSequence f (fun _ _ e => Nat.add_left_cancel e) h').imp uniqueBack infiniteBack

theorem recurrentOrInfinite (h : Fixed F X) (a : Recurrent X) (k : Fixed F Y)
    (ne : ¬ Beta X Y) : Infinite F := by
  cases recurrentPoint h a with
  | inr p => exact p
  | inl p =>
    obtain ⟨_,_,u⟩ := p
    exact (ne ((u _ h).trans (u _ k).symm)).elim

/-- The two diverging points in the observation control now suffice. -/
theorem divergenceTest : Infinite ident := by
  obtain ⟨h,k,_,ne⟩ := sameViewsNotBeta
  apply recurrentOrInfinite h _ k ne
  intro _ r
  rw [omegaRigid.eq r]
  exact .refl

/-- Packing provides a recurrent point that starts with a binder,
    yet contains a redex that cannot disappear. -/
theorem binderTest :
    let X := pack omegaTerm
    let G := later (compile ident)
    Fixed G X ∧ Recurrent X ∧ normal X = false ∧ (Unique G ∨ Infinite G) := by
  have a : Recurrent omegaTerm := by
    intro _ r
    rw [omegaRigid.eq r]
    exact .refl
  have b := packFixed (identFixed omegaTerm)
  exact ⟨b,packRecurrent a,rfl,recurrentPoint b (packRecurrent a)⟩

/-- The quantifiers allow the initial reduct to depend on the seed index
    as well as the chosen solution. -/
def Forced (e : Program) (i : Nat) : Prop :=
  ∀ X, Fixed (later e) X → ∃ Y, Red X Y ∧ ∀ Z, Red Y Z → ¬ Lacks e i Z

theorem availableIff : Available e i ↔ ¬ Forced e i := by
  constructor
  · rintro ⟨X,h,a⟩ p
    obtain ⟨Y,r,w⟩ := p X h
    obtain ⟨Z,j,k⟩ := a Y r
    exact w Z j k
  · intro h
    apply Classical.byContradiction
    intro u
    apply h
    intro X hx
    apply Classical.byContradiction
    intro b
    apply u
    refine ⟨X,hx,?_⟩
    intro Y r
    apply Classical.byContradiction
    intro w
    exact b ⟨Y,r,fun Z d k => w ⟨Z,d,k⟩⟩

/-- With r > 1 fixed classes, at most r seed indices fail to be forced. -/
theorem exceptionalInjection (many : ¬ Unique (later e)) :
    ∃ k : {i // ¬ Forced e i} → Classes (later e), ∀ a b, k a = k b → a = b := by
  refine ⟨fun i => cls _ _ (loopFixed e i.val),?_⟩
  intro a b eq
  apply Subtype.ext
  by_cases h : a.val = b.val
  · exact h
  · exact (many (availableUnique (Quotient.exact eq) h
      (availableIff.mpr a.property) (availableIff.mpr b.property))).elim

end FrontierResearch.Recurrence
