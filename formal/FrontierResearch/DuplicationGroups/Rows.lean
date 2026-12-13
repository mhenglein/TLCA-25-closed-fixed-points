import FrontierResearch.DuplicationGroups.Normal

/-! Rule out jumps along the actual list head steps. The argument inspects
    only the shapes and operands of the head redex at each row. All edits
    inside a pending body and its arguments remain permitted. -/
namespace FrontierResearch.DuplicationGroups.Rows
open T Stages Recurrence Bohm BohmSeed
open Jump (Rule Fits)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n p u : T A} {r : Rule} {c : Stages.Data} {k : Nat}
variable {M V : Closed} {R Z : Body}

def Triple (r : Rule) :=
  ∀ {A : Type}, ∃ v, (closedIn r.half : T A) = lam (lam (lam (var none ·ₗ v)))

theorem three (t : Triple r) (h : Fits r m) :
    ∃ v, Red m (lam (lam (lam (var none ·ₗ v)))) := by
  obtain ⟨_,e⟩ := t (A := A)
  exact ⟨_,e ▸ Jump.actual h⟩

theorem two (t : Triple r) (h : Fits r m) (n : T A) :
    ∃ v, Red (m ·ₗ n) (lam (lam (var none ·ₗ v))) := by
  obtain ⟨_,w⟩ := three t h
  exact ⟨_,(w.app .refl).trans (.step (.root (.refl _) (.refl _)) .refl)⟩

theorem one (t : Triple r) (h : Fits r m) (n p : T A) :
    ∃ v, Red (m ·ₗ n ·ₗ p) (lam (var none ·ₗ v)) := by
  obtain ⟨_,w⟩ := two t h n
  exact ⟨_,(w.app .refl).trans (.step (.root (.refl _) (.refl _)) .refl)⟩

theorem head {x : A} (l : Red (var x ·ₗ m) n) :
    ∃ y, n = var x ·ₗ y := by
  obtain ⟨_,p,d⟩ := WeakHead.factor l
  cases p with
  | step e => cases e with | left k => cases k
  | refl => cases d with | app a _ => cases a; exact ⟨_,rfl⟩

theorem mismatch {a u : T (Option A)} (h : Red (lam (var none ·ₗ a)) (lam u)) :
    ∃ v, u = var none ·ₗ v := by
  obtain ⟨_,e,d⟩ := Shorten.binder h
  cases T.lam.inj e
  exact head d

theorem noD (t : Triple r) : ¬ Fits r (D : T A) := by
  intro h
  obtain ⟨_,d⟩ := three t h
  obtain ⟨_,e,u⟩ := Shorten.binder d
  cases T.lam.inj e
  obtain ⟨_,g⟩ := mismatch u
  cases g

theorem noUnrolled (t : Triple r) (b : T (Option A)) : ¬ Fits r (lam (var none ·ₗ b)) := by
  intro h
  obtain ⟨_,d⟩ := three t h
  obtain ⟨_,e⟩ := mismatch d
  cases e

theorem noIdentity {a : Body} (d : Beta (lam (var none ·ₗ a)) ident) : False := by
  obtain ⟨_,l,k⟩ := churchRosser.mp d
  cases Rigid.eq (Factor.normalRigid (m := ident) rfl) k
  obtain ⟨_,e⟩ := mismatch l
  cases e

theorem noData (t : Triple r) {d : FrontierResearch.Data.D}
    (b : Beta V (FrontierResearch.Data.lit d)) : ¬ Fits r V := by
  intro h
  have k : ∃ p, Beta (V ·ₗ ident ·ₗ p) ident := by
    cases d with
    | z =>
      exact ⟨ident,(Beta.app (.app b .refl) .refl).trans (FrontierResearch.Data.onZ _ _)⟩
    | p x y =>
      refine ⟨const (const ident),(Beta.app (.app b .refl) .refl).trans
        ((FrontierResearch.Data.onP x y _ _).trans ?_)⟩
      exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  obtain ⟨p,g⟩ := k
  obtain ⟨_,l⟩ := one t h ident p
  exact noIdentity (l.sound.symm.trans g)

theorem noIndex (t : Triple r) (m : Choices.Menu) (k : Nat) :
    ¬ Fits r (w (Stages.index (FrontierResearch.Canonical.data m) k)) := by
  intro h
  have g := Jump.fitsSub h (plug ident)
  rw [w,cancel] at g
  exact noData t (FrontierResearch.Canonical.numeral m k) g

theorem noF (t : Triple r) (c : Stages.Data) : ¬ Fits r (F c) := by
  intro h
  obtain ⟨_,d⟩ := one t h (w (Stages.index c 0)) (a ·ₗ w ident)
  have j : ∃ u, Red (stage c 0 ident a) (a ·ₗ u) :=
    ⟨_,(d.app .refl).trans (.step (.root (.refl _) (.refl _)) .refl)⟩
  obtain ⟨_,v⟩ := j
  exact (Views.current (Views.darker (Exclusion.hidden _ _ _ _) v)).2 _ (.app .var)

theorem noG (t : Triple r) (c : Stages.Data) : ¬ Fits r (G c) := by
  intro h
  obtain ⟨_,d⟩ := two t h (w (Stages.index c 0))
  have b := (left (reachG c) (w (Stages.index c 0))).red.trans (.step (finalG c 0).par .refl)
  obtain ⟨_,l,k⟩ := d.confluent b
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  obtain ⟨_,_,e,_⟩ := nonempty k
  cases e

theorem noCurrent (t : Triple r) (M : Closed) : ¬ Fits r (a ·ₗ w M) := by
  intro h
  obtain ⟨_,d⟩ := three t h
  obtain ⟨_,e⟩ := head d
  cases e

theorem noLast (t : Triple r) (c : Stages.Data) (k : Nat) (M : Closed) :
    ¬ Fits r (lam (row c k M)) := by
  intro h
  obtain ⟨_,d⟩ := two t h a
  exact noLam (((left (reachRow c k M) a).red).trans d)

structure Only (r : Rule) (m n : T A) : Prop where
  ordinary : WeakHead.Head m n
  unique : ∀ {z}, Jump.Head r m z → n = z

theorem guarded {b : T (Option A)} (h : ¬ Fits r (lam b) ∨ ¬ Fits r m)
    (e : sub (plug m) b = n) : Only r (lam b ·ₗ m) n := by
  cases e
  refine ⟨.root,?_⟩
  intro z d
  cases d with
  | root => rfl
  | left g => cases g
  | jump l k => exact (h.elim (fun f => f l) (fun f => f k)).elim

theorem under (h : Only r m n) (x : T A) : Only r (m ·ₗ x) (n ·ₗ x) := by
  refine ⟨.left h.ordinary,?_⟩
  intro z d
  cases d with
  | root => cases h.ordinary
  | jump => cases h.ordinary
  | left g => rw [h.unique g]

inductive Block (r : Rule) : T A → T A → Prop where
  | refl {x : T A} : Block r x x
  | step {a b c : T A} : Only r a b → Block r b c → Block r a c

theorem seq (a : Block r m n) (b : Block r n p) : Block r m p := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

theorem along (a : Block r m n) (x : T A) : Block r (m ·ₗ x) (n ·ₗ x) := by
  induction a with
  | refl => exact .refl
  | step h _ ih => exact .step (under h _) ih

theorem start (t : Triple r) (x : T A) : Block r (Y ·ₗ x) (x ·ₗ (Y ·ₗ x)) :=
  .step (under (guarded (.inr (noD t)) rfl) _) (.step (guarded (.inl (noUnrolled t _)) rfl) .refl)

theorem firstF (t : Triple r) (c : Stages.Data) :
    Block r (F c) (fstAux c ·ₗ F c ·ₗ G c) := by
  refine seq (start t _) (.step (guarded (.inr (noF t c)) ?_) .refl)
  simp only [sub,w,plug,cancel]
  rfl

theorem firstG (t : Triple r) (c : Stages.Data) :
    Block r (G c) (sndAux c ·ₗ F c ·ₗ G c) := by
  refine seq (start t _) (.step (guarded (.inr (noG t c)) ?_) .refl)
  simp only [F,fixF,sub,w,plug,BohmSeed.shift,cancel]
  rfl

theorem nextF (t : Triple r) (c : Stages.Data) (x : Body) (h : ¬ Fits r x) :
    Block r (fstAux c ·ₗ F c ·ₗ G c ·ₗ x) (a3 a (w c.e) (w c.s) (F c) (G c) x) := by
  unfold fstAux auxA
  apply Block.step (under (under (guarded (.inr (noF t c)) rfl) _) _)
  simp only [sub,a3Sub,w,BohmSeed.shift,up,plug,cancel]
  apply Block.step (under (guarded (.inr (noG t c)) rfl) _)
  simp only [sub,a3Sub,BohmSeed.shift,up,plug,cancel]
  apply Block.step (guarded (.inr h) rfl)
  simp only [a3Sub,sub,plug,cancel]
  exact .refl

theorem nextG (t : Triple r) (c : Stages.Data) :
    Block r (sndAux c ·ₗ F c ·ₗ G c) (beforeG c) := by
  unfold sndAux auxB beforeG
  apply Block.step (under (guarded (.inr (noF t c)) rfl) _)
  simp only [sub,b2Sub,w,BohmSeed.shift,up,plug,cancel]
  apply Block.step (guarded (.inr (noG t c)) rfl)
  simp only [sub,b2Sub,plug,cancel]
  exact .refl

theorem opRows (t : Triple r) (c : Stages.Data) (k : Nat)
    (h : ¬ Fits r (w (Stages.index c k))) (M : Closed) :
    Block r (op c k M) (lam (row c k M)) := by
  have u := seq (along (firstF t c) _) (nextF t c _ h)
  refine seq (along u _) (.step (guarded (.inr (noCurrent t M)) ?_) .refl)
  simp only [w,sub,BohmSeed.shift,plug,up,cancel]
  rfl

theorem gRows (t : Triple r) (c : Stages.Data) (k : Nat)
    (h : ¬ Fits r (w (Stages.index c k))) :
    Block r (gAt c k) (item c (k+1) (twice c k) ·ₗ gAt c k) := by
  refine seq (along (seq (firstG t c) (nextG t c)) _) (.step (guarded (.inr h) ?_) .refl)
  simp only [w,sub,cancel,plug]
  rfl

inductive Steps (r : Rule) : Nat → T A → T A → Prop where
  | refl {x : T A} : Steps r 0 x x
  | step {a b c : T A} {n : Nat} :
      Jump.Head r a b → Steps r n b c → Steps r (n+1) a c

theorem countSteps (h : Jump.Path r m n) : ∃ i, Steps r i m n := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | step l _ ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,.step l g⟩

theorem pass {i : Nat} (b : Block r m n) (h : Steps r i m p) :
    WeakHead.Path m p ∨ (WeakHead.Path m n ∧ ∃ j, j ≤ i ∧ Steps r j n p) := by
  induction b generalizing i with
  | refl => exact .inr ⟨.refl,_,Nat.le_refl _,h⟩
  | step s _ ih =>
    cases h with
    | refl => exact .inl .refl
    | step a u =>
      cases s.unique a
      rcases ih u with t | ⟨t,_,d,k⟩
      · exact .inl (.step s.ordinary t)
      · exact .inr ⟨.step s.ordinary t,_,Nat.le.step d,k⟩

theorem stageSafe {i : Nat} (t : Triple r) (h : ¬ Fits r (w (Stages.index c k)))
    (M : Closed) (R : Body) (p : Steps r i (stage c k M R) Z) :
    WeakHead.Path (stage c k M R) Z := by
  rcases pass (along (opRows t c k h M) R) p with l | ⟨l,_,d,u⟩
  · exact l
  cases u with
  | refl => exact l
  | step e s =>
    have w := guarded (.inl (noLast t c k M)) (fill c k M R)
    cases w.unique e
    exact l.trans (.step w.ordinary (stageSafe t h _ _ s))
termination_by i
decreasing_by omega

theorem project {i : Nat} {x y b z : Body} (p : Steps r i x z) (e : y ·ₗ b = x) :
    (∃ u, z = u ·ₗ b ∧ Jump.Path r y u) ∨ (∃ q, Jump.Path r y (lam q)) := by
  induction p generalizing y with
  | refl => exact .inl ⟨_,e.symm,.refl⟩
  | step k _ ih =>
    cases e
    cases k with
    | root | jump => exact .inr ⟨_,.refl⟩
    | left s =>
      rcases ih rfl with ⟨_,g,d⟩ | ⟨_,d⟩
      · exact .inl ⟨_,g,.step s d⟩
      · exact .inr ⟨_,.step s d⟩

theorem itemSafe {i : Nat} (t : Triple r) (h : ¬ Fits r (w (Stages.index c k)))
    (M : Closed) (R : Body) (p : Steps r i (item c k M ·ₗ R) Z) :
    WeakHead.Path (item c k M ·ₗ R) Z := by
  rcases project p rfl with ⟨_,rfl,y⟩ | ⟨_,w⟩
  · obtain ⟨_,s⟩ := countSteps y
    exact left (stageSafe t h _ _ s) R
  · obtain ⟨_,s⟩ := countSteps w
    exact (noLam (stageSafe t h _ _ s).red).elim

theorem actual (t : Triple r) (m : Choices.Menu) : Mixed.Rows r (FrontierResearch.Canonical.data m) := by
  constructor
  · intro k M R Z p
    obtain ⟨_,s⟩ := countSteps p
    exact stageSafe t (noIndex t m k) M R s
  · intro k Z p
    obtain ⟨_,s⟩ := countSteps p
    rcases pass (gRows t _ k (noIndex t m k)) s with d | ⟨d,_,_,u⟩
    · exact d
    exact d.trans (itemSafe t (noIndex t m (k+1)) _ _ u)

end FrontierResearch.DuplicationGroups.Rows
