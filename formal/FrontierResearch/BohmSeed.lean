import FrontierResearch.BohmView

/-! A specialized guarded recursion with an unused formal parameter.
    We give a name to each unfolding so that a finite trace can later
    be replayed with a different terminal value. -/
namespace FrontierResearch.BohmSeed
open T Factor BohmView
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n : T A}

def tag (i : Nat) : T A := lam (spine none i)

theorem tagRen (i : Nat) (f : A → B) : ren f (tag i) = tag i := by
  have h : ren (Option.map f) (spine none i) = spine none i := by
    induction i with
    | zero => rfl
    | succ _ ih => rw [spine,ren,ih]; rfl
  exact congrArg lam h

theorem tagSub (i : Nat) (s : A → T B) : sub s (tag i) = tag i := by
  have h : sub (up s) (spine none i) = spine none i := by
    induction i with
    | zero => rfl
    | succ _ ih => rw [spine,sub,ih]; rfl
  exact congrArg lam h

theorem tagNormal (i : Nat) : normal (tag i : T A) = true := by
  change normal (spine (none : Option A) i) = true
  induction i with
  | zero => rfl
  | succ _ ih => rw [spine,normal,ih]; rfl

theorem tagInj (i j : Nat) (h : (tag i : T A) = tag j) : i = j :=
  spineInj _ _ _ (T.lam.inj h)

theorem shift (s : A → T B) (m : T A) :
    sub (up s) (ren some m) = ren some (sub s m) := by
  rw [subRen,renSub]; rfl

def emit (e : Program) (z : T A) : T A :=
  lam (var none ·ₗ ren some (z ·ₗ run ·ₗ dataTerm e))

def layer (e : Program) (i : Nat) (u : T A) := const (emit e (u ·ₗ tag i))
def half (e : Program) (i : Nat) : T A := lam (layer e i (var none ·ₗ var none))
def seed (e : Program) (i : Nat) : T A := half e i ·ₗ half e i
def loop (e : Program) (i : Nat) : Closed := seed e i ·ₗ tag i

variable {e : Program} {i j : Nat}

theorem emitSub (e : Program) (z : T A) (s : A → T B) :
    sub s (emit e z) = emit e (sub s z) := by
  unfold emit
  rw [sub,sub,shift,sub,sub]
  simp only [dataTerm, run, sub, up, subFold]
  rfl

theorem layerSub (e : Program) (i : Nat) (m : T A) (s : A → T B) :
    sub s (layer e i m) = layer e i (sub s m) := by
  unfold layer const
  rw [sub,shift,emitSub,sub,tagSub]

theorem halfSub (e : Program) (i : Nat) (s : A → T B) :
    sub s (half e i) = half e i := by
  rw [half,sub,layerSub]; rfl

theorem seedSub (e : Program) (i : Nat) (s : A → T B) :
    sub s (seed e i) = seed e i := by
  rw [seed,sub,halfSub]; rfl

theorem renAsSub (f : A → B) (m : T A) : ren f m = sub (fun x => var (f x)) m :=
  (subId _).symm.trans (subRen _ _ _)

theorem seedRen (e : Program) (i : Nat) (f : A → B) :
    ren f (seed e i) = seed e i := by rw [renAsSub,seedSub]

theorem emitCongr (e : Program) (h : Beta m n) : Beta (emit e m) (emit e n) :=
  .lam (.app .refl (weaken (.app (.app h .refl) .refl) some))

theorem constCongr (h : Beta m n) : Beta (const m) (const n) := .lam (weaken h some)

theorem seedUnfold (e : Program) (i : Nat) :
    Beta (seed e i : T A) (layer e i (seed e i)) := by
  unfold seed
  refine Beta.trans (Beta.root (m := layer e i (var none ·ₗ var none))) ?_
  rw [layerSub]; exact .refl

theorem seedConst (e : Program) (i : Nat) : Beta (seed e i : Closed) (const (loop e i)) := by
  have h : Beta (loop e i) (emit e (loop e i)) :=
    (Beta.app (seedUnfold e i) .refl).trans (constApply _ _)
  exact (seedUnfold e i).trans (constCongr h.symm)

theorem loopFixed (e : Program) (i : Nat) : Fixed (later e) (loop e i) := by
  have h : Beta (loop e i) (emit e (loop e i)) :=
    (Beta.app (seedUnfold e i) .refl).trans (constApply _ _)
  exact (packRead _ _).symm.trans h.symm

theorem fixedLayer {z : Closed} (h : Fixed (later e) z) (i : Nat) :
    Beta (const z) (layer e i (const z)) := by
  apply constCongr
  have g : Beta (emit e z) z := (packRead _ _).trans h
  exact g.symm.trans (emitCongr _ (constApply z (tag i)).symm)

theorem normalRen (r : A → B) (m : T A) : normal (ren r m) = normal m := by
  induction m generalizing B with
  | var => rfl
  | lam _ ih => exact ih _
  | app a b l k =>
    have h : absHead (ren r a) = absHead a := by cases a <;> rfl
    rw [ren,normal,normal,h,l,k]

theorem halfNormal (e : Program) (i : Nat) : normal (half e i : T A) = true := by
  change normal (ren some (emit e (app (app (var (none : Option A)) (var none)) (tag i)))) = true
  rw [normalRen,emit,normal,normal,normalRen]
  have hd : normal (dataTerm e : T (Option A)) = true := foldNormal _ _ _ _ e
  simp only [normal, absHead, tagNormal, hd]
  rfl

theorem seedInj (h : (seed e i : T A) = seed e j) : i = j := by
  have h' := (T.app.inj h).1
  simp only [half,layer,const,emit,ren,tagRen,T.lam.injEq,T.app.injEq,true_and,and_true] at h'
  exact tagInj _ _ h'

/-- f embeds the ordinary variables. g d names a marked seed of generation d.
    The marker is free and is shifted past every binder. -/
inductive Track (e : Program) (i : Nat) :
    {A B : Type} → (A → B) → (Nat → B) → T A → T B → Prop where
  | token {A B : Type} {f : A → B} {g : Nat → B} (d : Nat) :
      Track e i f g (seed e i) (var (g d))
  | sym {A B : Type} {f : A → B} {g : Nat → B} (x : A) :
      Track e i f g (var x) (var (f x))
  | ap {A B : Type} {f : A → B} {g : Nat → B} {a b : T A} {l r : T B} :
      Track e i f g a l → Track e i f g b r → Track e i f g (app a b) (app l r)
  | abs {A B : Type} {f : A → B} {g : Nat → B} {a : T (Option A)} {b : T (Option B)} :
      Track e i (Option.map f) (some ∘ g) a b → Track e i f g (lam a) (lam b)

variable {D : Type} {f : A → B} {g : Nat → B} {l r : T B}

theorem Track.plain (m : T A) : Track e i f g m (ren f m) := by
  induction m generalizing B with
  | var => exact .sym _
  | app _ _ ih jh => exact .ap ih jh
  | lam _ ih => exact .abs ih

theorem Track.rename (h : Track e i f g m l) {u : A → C} {v : B → D} {f' : C → D}
    {g' : Nat → D} (hu : ∀ a, v (f a) = f' (u a)) (hv : ∀ d, v (g d) = g' d) :
    Track e i f' g' (ren u m) (ren v l) := by
  induction h generalizing C D with
  | token d => rw [seedRen,ren,hv]; exact .token d
  | sym a => rw [ren,ren,hu]; exact .sym _
  | ap _ _ ih jh => exact .ap (ih hu hv) (jh hu hv)
  | abs _ ih =>
    apply Track.abs
    apply ih
    · intro x
      cases x with
      | none => rfl
      | some x => exact congrArg some (hu x)
    · exact fun d => congrArg some (hv d)

theorem Track.subst (h : Track e i f g m l) {u : A → T C} {v : B → T D}
    {f' : C → D} {g' : Nat → D}
    (hu : ∀ a, Track e i f' g' (u a) (v (f a))) (hv : ∀ d, v (g d) = var (g' d)) :
    Track e i f' g' (sub u m) (sub v l) := by
  induction h generalizing C D with
  | token d => rw [seedSub,sub,hv]; exact .token d
  | sym a => exact hu a
  | ap _ _ ih jh => exact .ap (ih hu hv) (jh hu hv)
  | abs _ ih =>
    apply Track.abs
    apply ih
    · intro x
      cases x with
      | none => exact .sym _
      | some a => exact (hu a).rename (u := some) (v := some) (fun _ => rfl) (fun _ => rfl)
    · intro d
      simp only [Function.comp_apply,up,hv,ren]

theorem Track.contract {a : T (Option A)} {b : T (Option B)}
    (h : Track e i (Option.map f) (some ∘ g) a b) (k : Track e i f g m l) :
    Track e i f g (sub (plug m) a) (sub (plug l) b) := by
  apply h.subst
  · intro x
    cases x with
    | none => exact k
    | some => exact .sym _
  · intro; rfl

theorem Track.emit (h : Track e i f g m l) :
    Track e i f g (BohmSeed.emit e m) (BohmSeed.emit e l) := by
  have a : Track e i f g run run := Track.plain (run : T A)
  have b : Track e i f g (dataTerm e) (dataTerm e) := by
    have k : Track e i f g (dataTerm e) (ren f (dataTerm e)) := Track.plain _
    simp only [dataTerm,ren,renFold] at k
    exact k
  exact .abs (.ap (.sym none) ((Track.ap (.ap h a) b).rename
    (u := some) (v := some) (fun _ => rfl) (fun _ => rfl)))

theorem Track.layer (h : Track e i f g m l) :
    Track e i f g (BohmSeed.layer e i m) (BohmSeed.layer e i l) := by
  have a : Track e i f g (tag i) (tag i) := by
    have k : Track e i f g (tag i) (ren f (tag i)) := Track.plain _
    rw [tagRen] at k; exact k
  exact .abs ((Track.ap h a).emit.rename (u := some) (v := some) (fun _ => rfl) (fun _ => rfl))

/-- Only finitely many unfoldings need to be honored on a finite trace. -/
def Chain (e : Program) (i : Nat) (g : Nat → B) (s : B → T C) (k : Nat) : Prop :=
  ∀ d, d < k → Beta (s (g d)) (layer e i (s (g (d+1))))

def Replay (e : Program) (i : Nat) (g : Nat → B) (l r : T B) : Prop :=
  ∃ k, ∀ {C : Type} (s : B → T C), Chain e i g s k → Beta (sub s l) (sub s r)

theorem Chain.shorter {s : B → T C} {k k' : Nat} (h : Chain e i g s k') (p : k ≤ k') :
    Chain e i g s k := fun d a => h d (Nat.lt_of_lt_of_le a p)

theorem Chain.lift {s : B → T C} {k : Nat} (h : Chain e i g s k) :
    Chain e i (some ∘ g) (up s) k := by
  intro d a
  have t := weaken (h d a) some
  rw [renAsSub some (layer _ _ _),layerSub,← renAsSub] at t
  exact t

theorem Replay.id (l : T B) : Replay e i g l l := ⟨0, fun _ _ => .refl⟩

theorem Replay.trans {u : T B} (a : Replay e i g l r) (b : Replay e i g r u) :
    Replay e i g l u := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,w⟩ := b
  exact ⟨max k j, fun s t =>
    (h s (t.shorter (Nat.le_max_left ..))).trans (w s (t.shorter (Nat.le_max_right ..)))⟩

theorem Replay.app {p q : T B} (a : Replay e i g l r) (b : Replay e i g p q) :
    Replay e i g (T.app l p) (T.app r q) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨j,w⟩ := b
  exact ⟨max k j, fun s t =>
    .app (h s (t.shorter (Nat.le_max_left ..))) (w s (t.shorter (Nat.le_max_right ..)))⟩

theorem Replay.lam {a b : T (Option B)} (h : Replay e i (some ∘ g) a b) :
    Replay e i g (T.lam a) (T.lam b) := by
  obtain ⟨k,w⟩ := h
  exact ⟨k, fun s t => .lam (w _ t.lift)⟩

theorem Replay.contract {a b : T (Option B)} (h : Replay e i (some ∘ g) a b)
    (k : Replay e i g l r) : Replay e i g (T.app (T.lam a) l) (sub (plug r) b) := by
  apply (h.lam.app k).trans
  refine ⟨0, ?_⟩
  intro C s _
  rw [contractSub]
  exact .root

theorem Replay.unfoldAt (d : Nat) : Replay e i g (var (g d))
    (layer e i (var (g (d+1)))) := by
  refine ⟨d+1, ?_⟩
  intro C s hs
  rw [layerSub]
  exact hs d (Nat.lt_succ_self _)

theorem Track.step (h : Track e i f g m l) (p : Par m n) :
    ∃ r, Track e i f g n r ∧ Replay e i g l r := by
  induction h with
  | @token A B f g d =>
    have hn := halfNormal (A := A) e i
    cases p with
    | app a b =>
      rw [normalRigid hn a, normalRigid hn b]
      exact ⟨_,.token d,.id _⟩
    | root a b =>
      rw [normalRigid hn b]
      have bod : normal (BohmSeed.layer e i (var (none : Option A) ·ₗ var none)) = true := hn
      rw [normalRigid bod a,layerSub]
      exact ⟨_,(Track.token (e := e) (i := i) (f := f) (g := g) (d+1)).layer,
        .unfoldAt d⟩
  | sym x => cases p; exact ⟨_,.sym x,.id _⟩
  | abs _ ih =>
    cases p with
    | lam a =>
      obtain ⟨_,w,z⟩ := ih a
      exact ⟨_,.abs w,z.lam⟩
  | ap left _ ih jh =>
    cases p with
    | app a b =>
      obtain ⟨_,u,v⟩ := ih a
      obtain ⟨_,w,z⟩ := jh b
      exact ⟨_,.ap u w,v.app z⟩
    | root a b =>
      cases left with
      | abs t =>
        obtain ⟨_,u,v⟩ := ih (.lam a)
        obtain ⟨_,w,z⟩ := jh b
        cases u with
        | abs u' =>
          apply Exists.intro _
          refine ⟨u'.contract w, ?_⟩
          exact (v.app z).trans (Replay.contract (.id _) (.id _))

theorem Track.red (h : Track e i f g m l) (p : Red m n) :
    ∃ r, Track e i f g n r ∧ Replay e i g l r := by
  induction p generalizing l with
  | refl => exact ⟨_,h,.id _⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.step a
    obtain ⟨_,w,z⟩ := ih u
    exact ⟨_,w,v.trans z⟩

theorem seedHidden {v : View A} (h : See none f (seed e i) v) : v = .hole := by
  cases h with
  | skip => rfl
  | ap d l _ =>
    obtain ⟨_,w⟩ := l.headed d
    cases w

/-- A token cannot overlap any part of the observed variable spine. -/
theorem Track.see (h : Track e i f g m l) {v : View A} (k : See none id m v) :
    See none f l v := by
  induction h with
  | token d => rw [seedHidden k]; exact .skip
  | sym _ =>
    cases k with
    | skip => exact .skip
    | sym => exact .sym
  | ap _ _ ih jh =>
    cases k with
    | skip => exact .skip
    | ap a b c => exact .ap a (ih b) (jh c)
  | @abs A B f g a b _ ih =>
    cases k with
    | skip => exact .skip
    | abs w =>
      have eq : Option.map (@id A) = id := by funext x; cases x <;> rfl
      rw [eq] at w
      exact .abs (ih w)

theorem Track.transfer {m : Closed} {f : Empty → B} {v : View Empty}
    (h : Track e i f g m l) (a : Reads m v) :
    ∃ k, ∀ {C : Type} (s : B → T C), Chain e i g s k →
      Observes Empty.elim (sub s l) v := by
  obtain ⟨_,u,w⟩ := a
  obtain ⟨_,z,k,j⟩ := h.red u
  refine ⟨k,?_⟩
  intro C s t
  have hs := (z.see w).instantiate (g := (Empty.elim : Empty → C)) (s := s) (fun x => nomatch x)
  exact Observes.beta ⟨_, .refl, hs⟩ (j s t).symm

theorem Track.unchanged (h : Track e i f g m l) (a : normal m = true) : l = ren f m := by
  induction h with
  | token => contradiction
  | sym => rfl
  | abs _ ih => exact congrArg lam (ih a)
  | ap _ _ ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp a
    rw [ren, ih (Bool.and_eq_true_iff.mp u).2, jh v]

theorem Track.other (h : Track e i f g m l) (a : m = seed e j) (ne : i ≠ j) :
    l = seed e j := by
  cases h with
  | token => exact (ne (seedInj a)).elim
  | sym | abs => contradiction
  | ap u v =>
    unfold seed at a
    cases a
    rw [u.unchanged (halfNormal _ _),v.unchanged (halfNormal _ _)]
    exact seedRen e j f

/-- The two independent records can be expressed by a single term t.
    Filling the other hole with its unmodified seed recovers each record. -/
def Together (e : Program) (i j : Nat) (f : A → B) (g : Nat → B)
    (u : A → D) (x y : D) (l r : T B) (t : T D) : Prop :=
  ∀ {C : Type} (s : D → T C) (z : B → T C), (∀ a, s (u a) = z (f a)) →
    (s y = seed e j → (∀ d, z (g d) = s x) → sub s t = sub z l) ∧
    (s x = seed e i → (∀ d, z (g d) = s y) → sub s t = sub z r)

theorem Track.join (a : Track e i f g m l) (b : Track e j f g m r)
    (ne : i ≠ j) (u : A → D) (x y : D) :
    ∃ t, Together e i j f g u x y l r t := by
  induction a generalizing D with
  | token d =>
    rw [b.other rfl (Ne.symm ne)]
    refine ⟨var x, ?_⟩
    intro C s z _
    rw [seedSub,sub,sub]
    exact ⟨fun _ h => (h d).symm, fun h _ => h⟩
  | sym w =>
    cases b
    refine ⟨var (u w), ?_⟩
    intro C s z hs
    exact ⟨fun _ _ => hs w, fun _ _ => hs w⟩
  | ap l r ih jh =>
    cases b with
    | token d =>
      have eq := (Track.ap l r).other (j := j) rfl ne
      rw [eq]
      refine ⟨var y, ?_⟩
      intro C s z _
      rw [seedSub,sub,sub]
      exact ⟨fun h _ => h,fun _ h => (h d).symm⟩
    | ap l' r' =>
      obtain ⟨a, ha⟩ := ih l' u x y
      obtain ⟨b, hb⟩ := jh r' u x y
      refine ⟨app a b, ?_⟩
      intro C s z hs
      obtain ⟨p,q⟩ := ha s z hs
      obtain ⟨w,t⟩ := hb s z hs
      constructor
      · intro e h; rw [sub,sub,p e h,w e h]
      · intro e h; rw [sub,sub,q e h,t e h]
  | abs _ ih =>
    cases b with
    | abs v =>
      obtain ⟨a, ha⟩ := ih v (Option.map u) (some x) (some y)
      refine ⟨lam a, ?_⟩
      intro C s z hs
      obtain ⟨p,q⟩ := ha (up s) (up z) (by
        intro w
        cases w with
        | none => rfl
        | some w => exact congrArg (ren some) (hs w))
      constructor
      · intro e h
        apply congrArg lam
        apply p
        · rw [up,e,seedRen]
        · exact fun d => congrArg (ren some) (h d)
      · intro e h
        apply congrArg lam
        apply q
        · rw [up,e,seedRen]
        · exact fun d => congrArg (ren some) (h d)

/-- Before unfolding, the only marked occurrence has generation zero. -/
theorem loopTrack (e : Program) (i : Nat) :
    Track e i (Empty.elim : Empty → Nat) id (loop e i) (var 0 ·ₗ tag i) := by
  have a : Track e i Empty.elim id (tag i : Closed) (ren Empty.elim (tag i)) :=
    Track.plain _
  rw [tagRen] at a
  exact .ap (.token 0) a

def fill (l r : T A) : Bool → T A
  | false => l
  | true => r

/-- Instantiate a recorded unfolding by the constant K X at every depth. -/
theorem Replay.fixed {X : Closed} {p : T Nat} (h : Fixed (later e) X)
    (t : Replay e i _root_.id (var 0 ·ₗ tag i) p) :
    Beta (sub (fun _ => const X) p) X := by
  obtain ⟨k,r⟩ := t
  have a := r (fun _ => const X) (fun _ _ => fixedLayer h i)
  rw [sub,tagSub] at a
  exact a.symm.trans (constApply _ _)

theorem collision (eq : Beta (loop e i) (loop e j)) (ne : i ≠ j) :
    ∃ t : T Bool, ∀ X, Fixed (later e) X →
      Beta (sub (fill (const X) (seed e j)) t) X ∧
      Beta (sub (fill (seed e i) (const X)) t) X := by
  obtain ⟨_,a,b⟩ := churchRosser.mp eq
  obtain ⟨_,l,r⟩ := (loopTrack e i).red a
  obtain ⟨_,w,z⟩ := (loopTrack e j).red b
  obtain ⟨t,ht⟩ := l.join w ne Empty.elim false true
  refine ⟨t,?_⟩
  intro X hX
  constructor
  · rw [(ht (fill (const X) (seed e j)) (fun _ => const X) (fun x => nomatch x)).1
      rfl (fun _ => rfl)]
    exact r.fixed hX
  · rw [(ht (fill (seed e i) (const X)) (fun _ => const X) (fun x => nomatch x)).2
      rfl (fun _ => rfl)]
    exact z.fixed hX

end FrontierResearch.BohmSeed
