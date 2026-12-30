# Align.lean

Historical Lean input for coordinator/route-mass. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence

/- Question: across arbitrarily different prefixes, does substituting
   zeroes separately still allow alignment at one common exterior?
   Can one then choose independent finite lists at copied sites? -/
namespace RouteTest
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A B C D I J : Type} {k d : Nat}

def lift (P : A → T B → Prop) : Option A → T (Option B) → Prop
 | none,u => u=var none
 | some a,u => ∃ t, P a t ∧ u=ren some t

inductive Fill : {A B : Type} → (A → T B → Prop) → T A → T B → Prop where
 | leaf {A B : Type} {P : A → T B → Prop} {a : A} {u : T B} : P a u → Fill P (var a) u
 | branch {A B : Type} {P : A → T B → Prop} {m n : T A} {u v : T B} :
     Fill P m u → Fill P n v → Fill P (app m n) (app u v)
 | binder {A B : Type} {P : A → T B → Prop} {m : T (Option A)} {u : T (Option B)} :
     Fill (lift P) m u → Fill P (lam m) (lam u)

variable {P : A → T B → Prop} {R : C → T D → Prop} {m m' : T A} {u u' : T B}

theorem Fill.shift (a : Fill P m u) (f : A → C) (g : B → D)
    (h : ∀ i w, P i w → R (f i) (ren g w)) :
    Fill R (ren f m) (ren g u) := by
  induction a generalizing C D with
  | leaf e => exact .leaf (h _ _ e)
  | branch _ _ l r => exact .branch (l _ _ h) (r _ _ h)
  | binder _ ih =>
    refine .binder (ih _ _ ?_)
    rintro (_|i) w e
    · change w=var none at e
      subst w
      exact rfl
    · obtain ⟨t,a,rfl⟩ := e
      refine ⟨_,h i t a,?_⟩
      rw [renRen,renRen]
      rfl

theorem Fill.inst (a : Fill P m u) (f : A → T C) (g : B → T D)
    (h : ∀ i w, P i w → Fill R (f i) (sub g w)) :
    Fill R (sub f m) (sub g u) := by
  induction a generalizing C D with
  | leaf e => exact h _ _ e
  | branch _ _ l r => exact .branch (l _ _ h) (r _ _ h)
  | binder _ ih =>
    refine .binder (ih _ _ ?_)
    rintro (_|i) w e
    · change w=var none at e
      subst w
      exact .leaf rfl
    · obtain ⟨t,a,rfl⟩ := e
      rw [subRen]
      have g₁ := (h i t a).shift some some (R:=lift R)
        (fun _ _ b => ⟨_,b,rfl⟩)
      rw [renSub] at g₁
      exact g₁

theorem Fill.put {b : T (Option A)} {e : T (Option B)}
    (a : Fill (lift P) b e) (j : Fill P m u) :
    Fill P (sub (plug m) b) (sub (plug u) e) := by
  refine a.inst _ _ ?_
  rintro (_|i) w p
  · change w=var none at p
    subst w;exact j
  · obtain ⟨t,s,rfl⟩ := p
    rw [cancel];exact .leaf s

structure Quiet (P : A → T B → Prop) : Prop where
  noHead : ∀ {i} {t : T (Option B)}, P i (lam t) → False
  keep : ∀ {i t s}, P i t → Par t s → P i s

theorem Quiet.up (h : Quiet P) : Quiet (lift P) := by
  constructor
  · rintro (_|i) t q
    · cases q
    · obtain ⟨u,j,e⟩ := q
      cases u with
      | lam _ => exact h.noHead j
      | _ => cases e
  · rintro (_|i) t s p k
    · change t=var none at p
      subst t;cases k;exact rfl
    · obtain ⟨u,j,rfl⟩ := p
      obtain ⟨_,z,rfl⟩ := Recurrence.unrenameStep u k
      exact ⟨_,h.keep j z,rfl⟩

theorem Fill.back (h : Quiet P) (a : Fill P m u) (q : Par u u') :
    ∃ t, Par m t ∧ Fill P t u' := by
  induction q generalizing A with
  | var =>
    cases a with
    | leaf g => exact ⟨_,.var _,.leaf g⟩
  | lam r ih =>
    cases a with
    | leaf g => exact False.elim (h.noHead g)
    | binder g =>
      obtain ⟨_,p,z⟩ := ih h.up g
      exact ⟨_,.lam p,.binder z⟩
  | app r s ih jh =>
    cases a with
    | leaf g => exact ⟨_,.var _,.leaf (h.keep g (.app r s))⟩
    | branch g t =>
      obtain ⟨_,p,z⟩ := ih h g
      obtain ⟨_,b,k⟩ := jh h t
      exact ⟨_,.app p b,.branch z k⟩
  | root r s ih jh =>
    cases a with
    | leaf g => exact ⟨_,.var _,.leaf (h.keep g (.root r s))⟩
    | branch g t =>
      cases g with
      | leaf j => exact False.elim (h.noHead j)
      | binder j =>
        obtain ⟨_,p,z⟩ := ih h.up j
        obtain ⟨_,b,k⟩ := jh h t
        exact ⟨_,.root p b,z.put k⟩

theorem Fill.forth (a : Fill P m u) (q : Par m m') :
    ∃ t, Par u t ∧ Fill P m' t := by
  induction q generalizing B with
  | var =>exact ⟨_,.refl _,a⟩
  | lam _ ih =>
    cases a with
    | binder e =>
      obtain ⟨_,p,z⟩ := ih e
      exact ⟨_,.lam p,.binder z⟩
  | app _ _ ih jh =>
    cases a with
    | branch g t =>
      obtain ⟨_,p,z⟩ := ih g
      obtain ⟨_,b,k⟩ := jh t
      exact ⟨_,.app p b,.branch z k⟩
  | root _ _ ih jh =>
    cases a with
    | branch g t =>
      cases g with
      | binder j =>
        obtain ⟨_,p,z⟩ := ih j
        obtain ⟨_,b,k⟩ := jh t
        exact ⟨_,.root p b,z.put k⟩

theorem Fill.pull (h : Quiet P) (a : Fill P m u) (q : Red u u') :
    ∃ t, Red m t ∧ Fill P t u' := by
  induction q generalizing m with
  | refl => exact ⟨_,.refl,a⟩
  | step r _ ih =>
    obtain ⟨_,b,d⟩ := a.back h r
    obtain ⟨_,f,g⟩ := ih d
    exact ⟨_,.step b f,g⟩

theorem Fill.push (a : Fill P m u) (q : Red m m') :
    ∃ t, Red u t ∧ Fill P m' t := by
  induction q generalizing u with
  | refl => exact ⟨_,.refl,a⟩
  | step r _ ih =>
    obtain ⟨_,b,d⟩ := a.forth r
    obtain ⟨_,f,g⟩ := ih d
    exact ⟨_,.step b f,g⟩

theorem common (f : I → T A) (red : ∀ i, Red m (f i)) (ls : List I) :
    ∃ r, Red m r ∧ ∀ i ∈ ls, Red (f i) r := by
  induction ls with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons i l ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨v,u,w⟩ := Red.confluent b (red i)
    refine ⟨v,b.trans u,?_⟩
    intro j h
    rcases List.mem_cons.mp h with e|e
    · exact e.symm ▸ w
    · exact (c _ e).trans u

theorem align {P : I → A → T B → Prop} {e s : I → T B}
    (ls : List I) (cov : ∀ i, i ∈ ls)
    (quiet : ∀ i, Quiet (P i)) (form : ∀ i, Fill (P i) m (e i))
    (p : ∀ i, Red (e i) (s i)) :
    ∃ t, Red m t ∧ ∀ i, ∃ u, Red (s i) u ∧ Fill (P i) t u := by
  let c := fun i => (form i).pull (quiet i) (p i)
  let f := fun i => Classical.choose (c i)
  have f₁ : ∀ i, Red m (f i) ∧ Fill (P i) (f i) (s i) :=
    fun i => Classical.choose_spec (c i)
  obtain ⟨t,a,b⟩ := common f (fun i => (f₁ i).1) ls
  exact ⟨t,a,fun i => (f₁ i).2.push (b _ (cov i))⟩

abbrev Path := Nat → Bool
def rest (q : Path) : Path := fun n => q (n+1)
def Hit {A : Type} (z : A) (q : Path) : T A → Prop
 | var x => x=z
 | app x y => if q 0 then Hit z (rest q) y else Hit z (rest q) x
 | lam t => Hit (some z) q t

theorem hitShift (q : Path) (v : T A) (z : A) (r : A → B)
    (inj : ∀ a b, r a = r b → a=b) :
    Hit (r z) q (ren r v) ↔ Hit z q v := by
  induction v generalizing B q with
  | var x => exact ⟨inj x z,congrArg r⟩
  | app _ _ l m =>
    simp only [ren,Hit,l _ _ _ inj,m _ _ _ inj]
  | lam _ ih =>
    refine ih q (some z) (Option.map r) ?_
    rintro (_|a) (_|b) e
    · rfl
    · cases e
    · cases e
    · exact congrArg some (inj _ _ (Option.some.inj e))

-- Rows are independent readings. Within each one choose a list J,
-- before any particular route is presented.
def Bounded (z : A) (f : I → J → T A) (k : Nat) :=
  ∀ q : Path, ∃ l : List (I × J), l.length ≤ k ∧
    ∀ i j, Hit z q (f i j) → (i,j) ∈ l

def Bundle (J : Type) (z : A) (s : I → T A) (k : Nat) :=
  ∃ f : I → J → T A, (∀ i j, Red (s i) (f i j)) ∧ Bounded z f k

def Cell (J : Type) (z : B) (P : I → A → T B → Prop) (k : Nat) :=
  ∀ (a : A) (u : I → T B), (∀ i, P i a (u i)) → Bundle J z u k

theorem Cell.binder {P : I → A → T B → Prop} {z : B}
    (h : Cell J z P k) : Cell J (some z) (fun i => lift (P i)) k := by
  rintro (_|a) u e
  · have g : ∀ i, u i = var none := e
    refine ⟨fun i _ => u i,fun _ _ => .refl,fun _ => ⟨[],Nat.zero_le _,?_⟩⟩
    intro i j w
    change Hit _ _ (u i) at w
    rw [g,Hit] at w
    cases w
  · have r : ∀ i, ∃ v, P i a v ∧ u i = ren some v := e
    let v := fun i => Classical.choose (r i)
    have hv : ∀ i, P i a (v i) ∧ u i = ren some (v i) :=
      fun i => Classical.choose_spec (r i)
    obtain ⟨f,s,t⟩ := h a v (fun i => (hv i).1)
    refine ⟨fun i j => ren some (f i j),?_,?_⟩
    · intro i j
      rw [(hv i).2]
      exact (s i j).map (fun p => p.rename some)
    · intro q
      obtain ⟨l,c,w⟩ := t q
      refine ⟨l,c,fun i j g => w _ _ ?_⟩
      exact (hitShift q _ _ some (fun _ _ => Option.some.inj)).mp g

theorem spread {P : I → A → T B → Prop} {z : B} {s : I → T B}
    (h : Cell J z P k) (p : ∀ i, Fill (P i) m (s i)) :
    Bundle J z s k := by
  induction m generalizing B with
  | var x =>
    apply h x
    intro i
    have q := p i
    cases q with
    | leaf a => exact a
  | lam m ih =>
    have w : ∀ i, ∃ t, s i = lam t ∧ Fill (lift (P i)) m t := by
      intro i
      have q := p i
      generalize s i = x at *
      cases q with
      | binder a => exact ⟨_,rfl,a⟩
    let v := fun i => Classical.choose (w i)
    have d := fun i => Classical.choose_spec (w i)
    obtain ⟨f,r,t⟩ := ih h.binder (s:=v) (fun i => (d i).2)
    refine ⟨fun i j => lam (f i j),?_,t⟩
    intro i j
    rw [(d i).1]
    exact (r _ _).lam
  | app m n ih jh =>
    have w : ∀ i, ∃ a b, s i = app a b ∧ Fill (P i) m a ∧ Fill (P i) n b := by
      intro i
      have q := p i
      generalize s i = x at *
      cases q with
      | branch a b => exact ⟨_,_,rfl,a,b⟩
    let x := fun i => Classical.choose (w i)
    let y := fun i => Classical.choose (Classical.choose_spec (w i))
    have d := fun i => Classical.choose_spec (Classical.choose_spec (w i))
    obtain ⟨f,r,t⟩ := ih h (s:=x) (fun i => (d i).2.1)
    obtain ⟨g,l,b⟩ := jh h (s:=y) (fun i => (d i).2.2)
    refine ⟨fun i j => app (f i j) (g i j),?_,?_⟩
    · intro i j
      rw [(d i).1]
      exact (r _ _).app (l _ _)
    · intro q
      simp only [Hit]
      cases hq : q 0 with
      | false => simpa only [Bool.false_eq_true,if_false] using t (rest q)
      | true => simpa only [if_true] using b (rest q)

-- Exclusivity of whole paths entering tags, including atoms at R^infinity.
def Tick (q : Path) : Nat → Prop
 | 0 => ¬(q 0 = true ∧ q 1 = true)
 | n+1 => q 0 = true ∧ q 1 = true ∧ Tick (rest (rest q)) n

theorem tickUnique {q : Path} {i j : Nat} (a : Tick q i) (b : Tick q j) : i=j := by
  induction i generalizing q j with
  | zero =>
    cases j with
    | zero => rfl
    | succ => exact False.elim (a ⟨b.1,b.2.1⟩)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (b ⟨a.1,a.2.1⟩)
    | succ => exact congrArg Nat.succ (ih a.2.2 b.2.2)

def Clear (z : A) (v : T A) := ∀ q, ¬Hit z q v

theorem clearRen {z : B} (v : T A) (f : A → B) (h : ∀ a, f a ≠ z) :
    Clear z (ren f v) := by
  induction v generalizing B with
  | var a => exact fun _ => h a
  | app _ _ l r =>
    intro q a
    simp only [ren,Hit] at a
    split at a
    · exact r f h _ a
    · exact l f h _ a
  | lam _ ih =>
    intro q
    refine ih (z:=some z) (Option.map f) ?_ q
    rintro (_|a) e
    · cases e
    · exact h a (Option.some.inj e)

def Rep (g t : T A) : Nat → T A
 | 0 => t
 | i+1 => app g (app g (Rep g t i))

def Block (x : T A) (b : T (Option A)) : T A :=
  app x (lam (app b (app (var none) (var none))))

def Pulse (z : A) (t : T A) :=
  ∀ i, ∃ w, Red t w ∧ ∀ q, Hit z q w → Tick q i

theorem tickRep {z : A} {g x : T A} {b : T (Option A)}
    (h : Clear z g) (i : Nat) (q : Path) (p : Hit z q (Rep g (Block x b) i)) :
    Tick q i := by
  induction i generalizing q with
  | zero =>
    rintro ⟨a,c⟩
    simp only [Rep,Block,Hit,rest,a,c,Nat.zero_add,if_true,ite_self] at p
    cases p
  | succ i ih =>
    simp only [Rep,Hit] at p
    split at p
    · rename_i hq
      split at p
      · rename_i eq
        exact ⟨hq,eq,ih _ p⟩
      · exact False.elim (h _ p)
    · exact False.elim (h _ p)

theorem pulseOfExpansion {z : A} {t g : T A} (h : Clear z g)
    (e : ∀ i, ∃ x b, Red t (Rep g (Block x b) i)) :
    Pulse z t := by
  intro i
  obtain ⟨_,_,p⟩ := e i
  exact ⟨_,p,tickRep h i⟩

def Sparse (z : A) (v : I → T A) :=
  ∀ q i j, Hit z q (v i) → Hit z q (v j) → i=j

def Thin (z : A) (s : I → T A) :=
  ∃ v, (∀ i, Red (s i) (v i)) ∧ Sparse z v

theorem pulseThin {z : A} {s : I → T A} (h : ∀ i, Pulse z (s i))
    (index : I → Nat) (inj : ∀ i j, index i = index j → i=j) : Thin z s := by
  let c := fun i => h i (index i)
  refine ⟨fun i => Classical.choose (c i),fun i => (Classical.choose_spec (c i)).1,?_⟩
  intro q i j a b
  exact inj i j (tickUnique ((Classical.choose_spec (c i)).2 _ a)
    ((Classical.choose_spec (c j)).2 _ b))

theorem throughFill {z : B} {s : I → T B} (f : ∀ i, Fill P m (s i))
    (thin : ∀ a (v : I → T B), (∀ i, P a (v i)) → Thin z v) : Thin z s := by
  induction m generalizing B with
  | var x =>
    apply thin x
    intro i
    have q := f i
    cases q with
    | leaf a => exact a
  | lam m ih =>
    have w : ∀ i, ∃ t, s i = lam t ∧ Fill (lift P) m t := by
      intro i
      have q := f i
      generalize s i = x at *
      cases q with
      | binder a => exact ⟨_,rfl,a⟩
    let v := fun i => Classical.choose (w i)
    have d := fun i => Classical.choose_spec (w i)
    have c : ∀ a (u : I → T (Option B)), (∀ i, lift P a (u i)) → Thin (some z) u := by
      rintro (_|a) u e
      · have g : ∀ i, u i = var none := e
        refine ⟨u,fun _ => .refl,?_⟩
        intro q i j a _
        rw [g,Hit] at a
        cases a
      · have r : ∀ i, ∃ v, P a v ∧ u i = ren some v := e
        let v := fun i => Classical.choose (r i)
        have hv : ∀ i, P a (v i) ∧ u i = ren some (v i) :=
          fun i => Classical.choose_spec (r i)
        obtain ⟨g,b,t⟩ := thin a v (fun i => (hv i).1)
        refine ⟨fun i => ren some (g i),?_,?_⟩
        · intro i
          rw [(hv i).2]
          exact (b i).map (fun p => p.rename some)
        · intro q i j a r
          exact t q i j ((hitShift q _ _ some (fun _ _ => Option.some.inj)).mp a)
            ((hitShift q _ _ some (fun _ _ => Option.some.inj)).mp r)
    obtain ⟨g,r,t⟩ := ih (s:=v) (fun i => (d i).2) c
    refine ⟨fun i => lam (g i),?_,t⟩
    intro i
    rw [(d i).1]
    exact (r _).lam
  | app m n ih jh =>
    have w : ∀ i, ∃ a b, s i = app a b ∧ Fill P m a ∧ Fill P n b := by
      intro i
      have q := f i
      generalize s i = x at *
      cases q with
      | branch a b => exact ⟨_,_,rfl,a,b⟩
    let x := fun i => Classical.choose (w i)
    let y := fun i => Classical.choose (Classical.choose_spec (w i))
    have d := fun i => Classical.choose_spec (Classical.choose_spec (w i))
    obtain ⟨g,r,t⟩ := ih (s:=x) (fun i => (d i).2.1) thin
    obtain ⟨h,l,b⟩ := jh (s:=y) (fun i => (d i).2.2) thin
    refine ⟨fun i => app (g i) (h i),?_,?_⟩
    · intro i
      rw [(d i).1]
      exact (r _).app (l _)
    · intro q i j a c
      simp only [Hit] at a c
      cases hq : q 0 with
      | true =>
        simp only [hq,if_true] at a c
        exact b _ _ _ a c
      | false =>
        simp only [hq,Bool.false_eq_true,if_false] at a c
        exact t _ _ _ a c

-- When different input paths have first been cut to possibly
-- different open reducts of one power, both the common exterior
-- and independent right delays can be recovered.
theorem suppress {z : B} {s : I → T B} {e : T A}
    (ls : List I) (cov : ∀ i, i ∈ ls)
    (index : I → Nat) (inj : ∀ i j, index i = index j → i=j)
    (cut : ∀ i, ∃ j u, Red e j ∧ Red (s i) u ∧ Fill (fun _ => Pulse z) j u) :
    Thin z s := by
  let c := fun i => Classical.choose_spec (cut i)
  let a := fun i => Classical.choose_spec (c i)
  obtain ⟨h,_,p⟩ := common (fun i => Classical.choose (cut i)) (fun i => (a i).1) ls
  let b := fun i => ((a i).2.2).push (p i (cov i))
  obtain ⟨u,v,w⟩ := throughFill (m:=h) (s:=fun i => Classical.choose (b i))
    (fun i => (Classical.choose_spec (b i)).2) (fun _ _ t => pulseThin t index inj)
  refine ⟨u,fun i => ?_,w⟩
  exact (a i).2.1.trans ((Classical.choose_spec (b i)).1.trans (v i))

def Listed (I : Type) := ∃ l : List I, ∀ i, i ∈ l

theorem FinListed (n : Nat) : Listed (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

theorem Listed.product (f : Listed I) (g : Listed J) : Listed (I × J) := by
  obtain ⟨l,h⟩ := f
  obtain ⟨m,k⟩ := g
  refine ⟨l.flatMap (fun i => m.map (Prod.mk i)),?_⟩
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,h i,List.mem_map_of_mem (k j)⟩

theorem Listed.select (h : Listed I) (p : I → Prop) : Listed {i : I // p i} := by
  classical
  obtain ⟨l,m⟩ := h
  let f : I → Option {i : I // p i} := fun i =>
    if w : p i then some ⟨i,w⟩ else none
  refine ⟨l.filterMap f,?_⟩
  rintro ⟨i,h⟩
  exact List.mem_filterMap.mpr ⟨i,m i,by simp [f,h]⟩

def Blocks (z : A) (Y : T A → Prop) :=
  ∀ (I : Type) (s : I → T A), Listed I → (∀ i, Y (s i)) →
    ∃ (D : Type) (e : T D), ∀ i, ∃ j u,
      Red e j ∧ Red (s i) u ∧ Fill (fun _ => Pulse z) j u

theorem Blocks.separate {z : A} {Y : T A → Prop} (h : Blocks z Y)
    (s : I → T A) (finite : Listed I) (w : ∀ i, Y (s i)) : Thin z s := by
  classical
  obtain ⟨_,_,p⟩ := h I s finite w
  obtain ⟨l,g⟩ := finite
  apply suppress l g (fun i => l.idxOf i) _ p
  intro i j e
  have b : ∀ k : I, l[l.idxOf k]? = some k := by
    intro k
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (g k)),
        List.getElem_idxOf]
  apply Option.some.inj
  exact (b i).symm.trans ((congrArg (fun n : Nat => l[n]?) e).trans (b j))

def Pack (J : Type) (z : A) (s : T A) (k : Nat) :=
  ∃ g : J → T A, (∀ j, Red s (g j)) ∧
    ∀ q : Path, ∃ l : List J, l.length ≤ k ∧ ∀ j, Hit z q (g j) → j ∈ l

-- One active row at a fixed site, all other rows from possibly
-- different edited calls. The cost one is shared by all those rows.
theorem site {z : A} {Y : T A → Prop} {s : I → T A}
    (iFin : Listed I) (jFin : Listed J)
    (h : Blocks z Y) (o : I) (a : Pack J z (s o) k)
    (p : ∀ i, i ≠ o → Y (s i)) : Bundle J z s (k+1) := by
  classical
  let S := {r : I × J // r.1 ≠ o}
  have sf : Listed S := (iFin.product jFin).select (fun x => x.1 ≠ o)
  obtain ⟨x,g,r⟩ := a
  obtain ⟨y,d,t⟩ := h.separate (fun v : S => s v.val.1) sf
      (fun v => p _ v.property)
  let f := fun (i : I) (j : J) =>
    if hi : i=o then x j else y ⟨(i,j),hi⟩
  refine ⟨f,?_,?_⟩
  · intro i j
    by_cases e : i=o
    · subst i;simpa only [f,dif_pos rfl] using g j
    · simp only [f,dif_neg e]
      exact d ⟨(i,j),e⟩
  intro q
  obtain ⟨l,n,w⟩ := r q
  let m := l.map (Prod.mk o)
  have size : m.length ≤ k := by simpa [m] using n
  have hit : ∀ j, Hit z q (f o j) → (o,j) ∈ m := by
    intro j e
    simp only [f,dif_pos rfl] at e
    exact List.mem_map_of_mem (w j e)
  by_cases e : ∃ v, Hit z q (y v)
  · obtain ⟨v,e⟩ := e
    refine ⟨v.val :: m,Nat.succ_le_succ size,?_⟩
    intro i j a
    by_cases b : i=o
    · subst i;exact List.mem_cons_of_mem _ (hit j a)
    · simp only [f,dif_neg b] at a
      exact List.mem_cons.mpr (.inl (congrArg Subtype.val (t q ⟨(i,j),b⟩ v a e)))
  · refine ⟨m,Nat.le.step size,?_⟩
    intro i j a
    by_cases b : i=o
    · subst i;exact hit j a
    · simp only [f,dif_neg b] at a
      exact False.elim (e ⟨⟨(i,j),b⟩,a⟩)

def Runs (b l : Nat) : Nat → Type
  | 0 => Fin l
  | d+1 => Fin b × Runs b l d

theorem runsListed (b l d : Nat) : Listed (Runs b l d) := by
  induction d with
  | zero => exact FinListed l
  | succ _ ih => exact (FinListed b).product ih

-- Input required from the histories. H is the exterior of the
-- outermost marks. An owner supplies a power at the remaining budget.
def Readings (E : Nat → T A) (Y : T A → Prop) (b p : Nat) :=
  ∀ n, p ≤ n → ∃ (D : Type) (H : T D) (P : Fin b → D → T A → Prop)
    (s : Fin b → T A),
    (∀ i, Quiet (P i)) ∧ (∀ i, Fill (P i) H (s i)) ∧
    (∀ i, Beta (s i) (E n)) ∧
    ∀ a, ∃ o j, j ≤ p ∧ (∀ t, P o a t → Beta t (E (n-j))) ∧
                          ∀ i, i≠o → ∀ t, P i a t → Y t

theorem count {z : A} {Y : T A → Prop} {E : Nat → T A} {b p : Nat}
    (blocks : Blocks z Y) (read : Readings E Y b p) (l d n : Nat)
    (large : d*p ≤ n) {e : T A} (eq : Beta e (E n)) :
    Pack (Runs b l d) z e (l+d) := by
  induction d generalizing e n with
  | zero =>
    exact ⟨fun _ => e,fun _ => .refl,fun _ =>
      ⟨List.finRange l,Nat.le_of_eq (List.length_finRange (n:=l)),fun j _ => List.mem_finRange j⟩⟩
  | succ d ih =>
    rw [Nat.succ_mul] at large
    obtain ⟨D,H,P,s,quiet,sh,q,a⟩ := read n (by omega)
    have c := fun i => churchRosser.mp ((q i).trans eq.symm)
    let w := fun i => Classical.choose (c i)
    have r : ∀ i, Red (s i) (w i) ∧ Red e (w i) :=
      fun i => Classical.choose_spec (c i)
    obtain ⟨_,_,v⟩ := align (List.finRange b) List.mem_finRange quiet sh
        (s:=w) (fun i => (r i).1)
    let g := fun i => Classical.choose (v i)
    have m := fun i => Classical.choose_spec (v i)
    have h : Cell (Runs b l d) z P (l+d+1) := by
      intro x u j
      obtain ⟨o,f,bnd,fst,snd⟩ := a x
      exact site (FinListed b) (runsListed b l d) blocks o
        (ih (n-f) (by omega) (fst _ (j o))) (fun i ni => snd i ni _ (j i))
    obtain ⟨f,sr,q⟩ := spread h (s:=g) (fun i => (m i).2)
    refine ⟨fun (ij : Fin b × Runs b l d) => f ij.1 ij.2,?_,?_⟩
    · rintro ⟨i,j⟩
      exact (r i).2.trans ((m i).1.trans (sr i j))
    · intro u
      obtain ⟨ls,h,j⟩ := q u
      refine ⟨ls,h,?_⟩
      rintro ⟨i,t⟩
      exact j i t
#print axioms align
#print axioms spread
#print axioms pulseOfExpansion
#print axioms suppress
#print axioms count

end RouteTest


```
