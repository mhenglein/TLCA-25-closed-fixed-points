# Callback.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Can a supplied callback make an unguarded state survive an arbitrary
   comparison? We track the maximum depth of binder histories and project
   a chosen comparison over work that may exceed its rank. The target is
   cofinality of the guard, not permanence at every intermediate term. -/
namespace FrontierResearch.Callback
variable {A B C : Type}

inductive L : Type → Type 1 where
  | name {A : Type} : Nat → A → L A
  | ap {A : Type} : Nat → L A → L A → L A
  | abs {A : Type} : Nat → L (Option A) → L A
open L
open T

def read {A : Type} : L A → T A
  | name _ x => var x
  | ap _ m n => app (read m) (read n)
  | abs _ b => lam (read b)

def fresh {A : Type} : T A → L A
  | var x => name 0 x
  | app m n => ap 0 (fresh m) (fresh n)
  | lam b => abs 0 (fresh b)

theorem readFresh (t : T A) : read (fresh t) = t := by
  induction t with
  | var => rfl
  | app _ _ a b => simp only [fresh,read,a,b]
  | lam _ a => simp only [fresh,read,a]

def liftAt (i : Nat) : L A → L A
  | name j x => name (max i j) x
  | ap j m n => ap (max i j) m n
  | abs j b => abs (max i j) b
theorem liftRead (i : Nat) (m : L A) : read (liftAt i m) = read m := by
  cases m <;> rfl
theorem liftZero (m : L A) : liftAt 0 m = m := by
  cases m <;> simp only [liftAt,Nat.zero_max]
theorem liftLift (i j : Nat) (m : L A) :
    liftAt i (liftAt j m) = liftAt (max i j) m := by
  cases m <;> simp only [liftAt,Nat.max_assoc]

def rn {A B : Type} (r : A → B) : L A → L B
  | name i x => name i (r x)
  | ap i m n => ap i (rn r m) (rn r n)
  | abs i b => abs i (rn (Option.map r) b)
def upAt (s : A → L B) : Option A → L (Option B)
  | none => name 0 none
  | some x => rn some (s x)
def inst {A B : Type} (s : A → L B) : L A → L B
  | name i x => liftAt i (s x)
  | ap i m n => ap i (inst s m) (inst s n)
  | abs i b => abs i (inst (upAt s) b)
def at0 (n : L A) : Option A → L A
  | none => n
  | some x => name 0 x

theorem rnLift (r : A → B) (i : Nat) (t : L A) :
    rn r (liftAt i t) = liftAt i (rn r t) := by cases t <;> rfl
theorem instLift (r : A → L B) (i : Nat) (t : L A) :
    inst r (liftAt i t) = liftAt i (inst r t) := by
  cases t with
  | name => exact (liftLift _ _ _).symm
  | _ => rfl
theorem rnRead (r : A → B) (t : L A) : read (rn r t) = ren r (read t) := by
  induction t generalizing B with
  | name => rfl
  | ap _ _ _ a b => simp only [rn,read,ren,a,b]
  | abs _ _ a => simp only [rn,read,ren,a]
theorem instRead (r : A → L B) (t : L A) :
    read (inst r t) = sub (fun x => read (r x)) (read t) := by
  induction t generalizing B with
  | name => exact liftRead _ _
  | ap _ _ _ a b => simp only [inst,read,sub,a,b]
  | @abs A _ _ a =>
    simp only [inst,read,sub,a]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some => exact rnRead _ _
theorem rnRn (m : L A) (r : A → B) (s : B → C) :
    rn s (rn r m) = rn (fun x => s (r x)) m := by
  induction m generalizing B C with
  | name => rfl
  | ap _ _ _ a b => simp only [rn,a,b]
  | abs _ _ a =>
    simp only [rn,a]
    congr 2
    funext x
    cases x <;> rfl
theorem rnId (m : L A) : rn id m = m := by
  induction m with
  | name => rfl
  | ap _ _ _ a b => simp only [rn,a,b]
  | @abs A _ _ a =>
    have e : Option.map (@id A) = id := by funext x; cases x <;> rfl
    rw [rn,e,a]
theorem instRn (m : L A) (r : A → B) (s : B → L C) :
    inst s (rn r m) = inst (fun x => s (r x)) m := by
  induction m generalizing B C with
  | name => rfl
  | ap _ _ _ a b => simp only [rn,inst,a,b]
  | abs _ _ a =>
    simp only [rn,inst,a]
    congr 2
    funext x
    cases x <;> rfl
theorem rnInst (m : L A) (s : A → L B) (r : B → C) :
    rn r (inst s m) = inst (fun x => rn r (s x)) m := by
  induction m generalizing B C with
  | name => exact rnLift _ _ _
  | ap _ _ _ a b => simp only [rn,inst,a,b]
  | abs _ _ a =>
    simp only [rn,inst,a]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some => simp only [upAt,rnRn]; rfl
theorem instInst (m : L A) (s : A → L B) (t : B → L C) :
    inst t (inst s m) = inst (fun x => inst t (s x)) m := by
  induction m generalizing B C with
  | name => exact instLift _ _ _
  | ap _ _ _ a b => simp only [inst,a,b]
  | abs _ _ a =>
    simp only [inst,a]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some => simp only [upAt,instRn,rnInst]
theorem instId (m : L A) : inst (name 0) m = m := by
  induction m with
  | name => simp only [inst,liftAt,Nat.max_zero]
  | ap _ _ _ a b => simp only [inst,a,b]
  | @abs A _ _ a =>
    have h : @upAt A A (name 0) = name 0 := by funext x; cases x <;> rfl
    rw [inst,h,a]
theorem atRn (m : L (Option A)) (n : L A) (r : A → B) :
    rn r (inst (at0 n) m) = inst (at0 (rn r n)) (rn (Option.map r) m) := by
  rw [rnInst,instRn]
  congr 1
  funext x
  cases x <;> rfl
theorem atInst (m : L (Option A)) (n : L A) (s : A → L B) :
    inst s (inst (at0 n) m) = inst (at0 (inst s n)) (inst (upAt s) m) := by
  rw [instInst,instInst]
  congr 1
  funext x
  cases x with
  | none => exact (liftZero _).symm
  | some x =>
    change liftAt 0 (s x) = inst _ (rn some (s x))
    rw [liftZero,instRn]
    exact (instId _).symm

def pay (a p : Nat) (m : L (Option A)) (n : L A) : L A :=
  liftAt a (liftAt (p+1) (inst (at0 (liftAt (p+1) n)) m))
theorem payRead (a p : Nat) (m : L (Option A)) (n : L A) :
    read (pay a p m n) = sub (plug (read n)) (read m) := by
  rw [pay,liftRead,liftRead,instRead]
  congr 1
  funext x
  cases x with
  | none => exact liftRead _ _
  | some => rfl


abbrev Policy := Nat → Prop
def all : Policy := fun _ => True
def low (b : Nat) : Policy := fun i => i ≤ b
inductive One (c : Policy) : {A : Type} → L A → L A → Prop where
  | atom {A : Type} (a : Nat) (x : A) : One c (name a x) (name a x)
  | pair {A : Type} {a : Nat} {m n p q : L A} :
      One c m p → One c n q → One c (ap a m n) (ap a p q)
  | bind {A : Type} {a : Nat} {m n : L (Option A)} :
      One c m n → One c (abs a m) (abs a n)
  | root {A : Type} {a p : Nat} {m n : L (Option A)} {u v : L A} :
      c p → One c m n → One c u v → One c (ap a (abs p m) u) (pay a p n v)

variable {c d : Policy} {a b k i j : Nat} {m n r s t u : L A}
theorem One.self (m : L A) : One c m m := by
  induction m with
  | name => exact .atom _ _
  | ap _ _ _ l h => exact .pair l h
  | abs _ _ e => exact .bind e
theorem One.rootUp (h : One c m n) (i : Nat) : One c (liftAt i m) (liftAt i n) := by
  cases h with
  | atom => exact .atom _ _
  | pair l r => exact .pair l r
  | bind e => exact .bind e
  | root p l r => rw [pay,liftLift]; exact .root p l r

theorem One.unlift (h : One c (liftAt i m) n) :
    ∃ t, One c m t ∧ n = liftAt i t := by
  cases m with
  | name => cases h; exact ⟨_,.atom _ _,rfl⟩
  | abs => cases h with | bind e => exact ⟨_,.bind e,rfl⟩
  | ap =>
    cases h with
    | pair l r => exact ⟨_,.pair l r,rfl⟩
    | root p l r => exact ⟨_,.root p l r,by simp only [pay,liftLift,Nat.max_assoc]⟩

theorem One.renamed (h : One c m n) (f : A → B) : One c (rn f m) (rn f n) := by
  induction h generalizing B with
  | atom => exact .atom _ _
  | pair _ _ l r => exact .pair (l _) (r _)
  | bind _ e => exact .bind (e _)
  | root p _ _ l r =>
    rw [pay,rnLift,rnLift,atRn,rnLift]
    exact .root p (l _) (r _)

theorem upOne {f g : A → L B} (h : ∀ x, One c (f x) (g x)) :
    ∀ x, One c (upAt f x) (upAt g x)
  | none => .atom _ _
  | some x => (h x).renamed some
theorem One.filled (h : One c m n) {f g : A → L B} (e : ∀ x, One c (f x) (g x)) :
    One c (inst f m) (inst g n) := by
  induction h generalizing B with
  | atom _ x => exact (e x).rootUp _
  | pair _ _ l r => exact .pair (l e) (r e)
  | bind _ b => exact .bind (b (upOne e))
  | root p _ _ l r =>
    rw [pay,instLift,instLift,atInst,instLift]
    exact .root p (l (upOne e)) (r e)
theorem One.paid {x y : L (Option A)} (h : One c x y) (e : One c m n) (a p : Nat) :
    One c (pay a p x m) (pay a p y n) := by
  apply One.rootUp
  apply One.rootUp
  apply h.filled
  intro i
  cases i with
  | none => exact e.rootUp _
  | some => exact .atom _ _
theorem One.stripRead (h : One c m n) : Par (read m) (read n) := by
  induction h with
  | atom => exact .var _
  | pair _ _ l r => exact .app l r
  | bind _ e => exact .lam e
  | root _ _ _ l r => rw [payRead]; exact .root l r
theorem One.change (h : One c m n) (e : ∀ p, c p → d p) : One d m n := by
  induction h with
  | atom => exact .atom _ _
  | pair _ _ l r => exact .pair l r
  | bind _ b => exact .bind b
  | root p _ _ l r => exact .root (e _ p) l r

/-- Each outgoing side keeps the binder bound of the opposite incoming side. -/
theorem One.square (h : One c m n) (g : One d m r) : ∃ t, One d n t ∧ One c r t := by
  induction h with
  | atom => cases g; exact ⟨_,.atom _ _,.atom _ _⟩
  | bind _ ih =>
    cases g with
    | bind f =>
      obtain ⟨_,l,r⟩ := ih f
      exact ⟨_,.bind l,.bind r⟩
  | pair x _ il ir =>
    cases g with
    | pair a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,.pair l r,.pair l' r'⟩
    | root p a b =>
      cases x
      obtain ⟨_,l,l'⟩ := il (.bind a)
      obtain ⟨_,r,r'⟩ := ir b
      cases l' with
      | bind u => cases l with | bind v => exact ⟨_,.root p v r,u.paid r' _ _⟩
  | root p _ _ il ir =>
    cases g with
    | pair a b =>
      cases a with
      | bind u =>
        obtain ⟨_,l,l'⟩ := il u
        obtain ⟨_,r,r'⟩ := ir b
        exact ⟨_,l.paid r _ _,.root p l' r'⟩
    | root _ a b =>
      obtain ⟨_,l,l'⟩ := il a
      obtain ⟨_,r,r'⟩ := ir b
      exact ⟨_,l.paid r _ _,l'.paid r' _ _⟩


inductive Walk (c : Policy) : L A → L A → Prop where
  | here {m : L A} : Walk c m m
  | step {m n t : L A} : One c m n → Walk c n t → Walk c m t
theorem One.forward (h : One c m n) : Walk c m n := .step h .here
theorem Walk.trans (h : Walk c m n) (g : Walk c n r) : Walk c m r := by
  induction h with
  | here => exact g
  | step f _ ih => exact .step f (ih g)
theorem Walk.mapped {f : L A → L B} (h : Walk c m n)
    (e : ∀ {s t}, One c s t → One d (f s) (f t)) : Walk d (f m) (f n) := by
  induction h with
  | here => exact .here
  | step g _ ih => exact .step (e g) ih
theorem Walk.rootUp (h : Walk c m n) (i : Nat) : Walk c (liftAt i m) (liftAt i n) :=
  h.mapped (fun x => x.rootUp _)
theorem Walk.unlift (h : Walk c (liftAt i m) n) :
    ∃ t, Walk c m t ∧ n = liftAt i t := by
  generalize e : liftAt i m = x at h
  induction h generalizing m with
  | here => exact ⟨_,.here,e.symm⟩
  | step g _ ih =>
    cases e
    obtain ⟨_,v,rfl⟩ := g.unlift
    obtain ⟨_,u,f⟩ := ih rfl
    exact ⟨_,.step v u,f⟩
theorem Walk.under (a : Nat) {p q : L (Option A)} (h : Walk c p q) :
    Walk c (abs a p) (abs a q) := h.mapped (fun e => .bind e)
theorem Walk.pair (a : Nat) (h : Walk c m n) (g : Walk c r s) : Walk c (ap a m r) (ap a n s) :=
  (h.mapped (f:=fun x => ap a x r) (fun e => .pair e (.self _))).trans
    (g.mapped (f:=ap a n) (fun e => .pair (.self _) e))
theorem Walk.see (h : Walk c m n) : Red (read m) (read n) := by
  induction h with
  | here => exact .refl
  | step g _ ih => exact .step g.stripRead ih
theorem Walk.change (h : Walk c m n) (e : ∀ p, c p → d p) : Walk d m n :=
  h.mapped (f:=id) (fun g => g.change e)
theorem Walk.raise (h : Walk (low i) m n) (e : i ≤ j) : Walk (low j) m n :=
  h.change (fun _ f => Nat.le_trans f e)
theorem Walk.strip (h : Walk c m n) (g : One d m r) :
    ∃ t, One d n t ∧ Walk c r t := by
  induction h generalizing r with
  | here => exact ⟨_,g,.here⟩
  | step e _ ih =>
    obtain ⟨_,a,f⟩ := e.square g
    obtain ⟨_,u,v⟩ := ih a
    exact ⟨_,u,.step f v⟩
theorem Walk.rectangle (h : Walk c m n) (g : Walk d m r) :
    ∃ t, Walk d n t ∧ Walk c r t := by
  induction h generalizing r with
  | here => exact ⟨_,g,.here⟩
  | step e _ ih =>
    obtain ⟨_,a,f⟩ := g.strip e
    obtain ⟨_,u,v⟩ := ih f
    exact ⟨_,u,.step a v⟩

theorem inflate {x y : T A} (h : Par x y) (e : read m = x) :
    ∃ b n, One (low b) m n ∧ read n = y := by
  induction h with
  | var x => cases m <;> cases e; exact ⟨0,_,.atom _ _,rfl⟩
  | lam _ ih =>
    cases m <;> cases e
    obtain ⟨_,_,u,rfl⟩ := ih rfl
    exact ⟨_,_,.bind u,rfl⟩
  | app _ _ l r =>
    cases m <;> cases e
    obtain ⟨i,_,u,rfl⟩ := l rfl
    obtain ⟨j,_,v,rfl⟩ := r rfl
    exact ⟨max i j,_,.pair (u.change (fun _ t => Nat.le_trans t (Nat.le_max_left _ _)))
      (v.change (fun _ t => Nat.le_trans t (Nat.le_max_right _ _))),rfl⟩
  | root _ _ l r =>
    cases m with
    | ap a x y =>
      cases x with
      | abs p z =>
        cases e
        obtain ⟨i,_,u,rfl⟩ := l rfl
        obtain ⟨j,_,v,rfl⟩ := r rfl
        refine ⟨max p (max i j),_,.root (Nat.le_max_left _ _) (u.change ?_) (v.change ?_),
          payRead _ _ _ _⟩
        · intro _ d; unfold low at *; omega
        · intro _ d; unfold low at *; omega
      | _ => cases e
    | _ => cases e

theorem inflateMany {x y : T A} (h : Red x y) (e : read m = x) :
    ∃ b n, Walk (low b) m n ∧ read n = y := by
  induction h generalizing m with
  | refl => exact ⟨0,m,.here,e⟩
  | step p _ ih =>
    obtain ⟨i,v,u,f⟩ := inflate p e
    obtain ⟨j,_,g,h⟩ := ih f
    exact ⟨max i j,_,(u.forward.raise (Nat.le_max_left _ _)).trans (g.raise (Nat.le_max_right _ _)),h⟩
theorem freeMany {x : T A} (h : Red (read m) x) :
    ∃ n, Walk all m n ∧ read n = x := by
  obtain ⟨_,_,d,e⟩ := inflateMany h rfl
  exact ⟨_,d.change (fun _ _ => trivial),e⟩
#print axioms Walk.rectangle
#print axioms inflateMany


/- A test on the erased term. Its extra ways of passing are only used
   at atoms. The structure must propagate at ordinary syntax. -/
abbrev Test := {A : Type} → A → T A → Prop
structure Plain (P : Test) : Prop where
  other : ∀ {A : Type} {z i : A}, i ≠ z → P z (var i)
  lambda : ∀ {A : Type} {z : A} {m : T (Option A)}, P (some z) m → P z (lam m)
  pair : ∀ {A : Type} {z : A} {m n : T A}, P z m → P z n → P z (app m n)

variable {P : Test} {z : A}
def Safe (P : Test) (b : Nat) (z : A) (m : L A) : Prop :=
  ∃ n, Walk all m n ∧ ∀ {u}, Walk (low b) n u → P z (read u)
def Shut (b : Nat) (m : L A) : Prop := ∀ {p t}, Walk (low b) m (abs p t) → b < p
def Beam (P : Test) (b : Nat) (z : A) (m : L A) : Prop :=
  ∃ n, Walk all m n ∧ (∀ {u}, Walk (low b) n u → P z (read u)) ∧ Shut b n

theorem Beam.safe (h : Beam @P b z m) : Safe @P b z m := by
  obtain ⟨_,a,u,_⟩ := h
  exact ⟨_,a,u⟩
theorem Safe.prev (h : Safe @P b z m) (g : Walk all r m) : Safe @P b z r := by
  obtain ⟨_,d,t⟩ := h
  exact ⟨_,g.trans d,t⟩
theorem Beam.prev (h : Beam @P b z m) (g : Walk all r m) : Beam @P b z r := by
  obtain ⟨_,d,t⟩ := h
  exact ⟨_,g.trans d,t⟩
theorem Safe.raised (h : Safe @P b z m) (i : Nat) : Safe @P b z (liftAt i m) := by
  obtain ⟨_,d,t⟩ := h
  refine ⟨_,d.rootUp _,?_⟩
  intro u e
  obtain ⟨_,p,rfl⟩ := e.unlift
  rw [liftRead]; exact t p
theorem Shut.raised (h : Shut b m) (i : Nat) : Shut b (liftAt i m) := by
  intro p t g
  obtain ⟨w,d,l⟩ := g.unlift
  cases w <;> cases l
  exact Nat.lt_of_lt_of_le (h d) (Nat.le_max_right _ _)
theorem Beam.raised (h : Beam @P b z m) (i : Nat) : Beam @P b z (liftAt i m) := by
  obtain ⟨_,d,t,v⟩ := h
  refine ⟨_,d.rootUp _,?_,v.raised _⟩
  intro u e
  obtain ⟨_,p,rfl⟩ := e.unlift
  rw [liftRead]; exact t p

theorem Walk.absInv {p : L (Option A)} (h : Walk c (abs a p) m) :
    ∃ r, m = abs a r ∧ Walk c p r := by
  generalize e : abs a p = v at h
  induction h generalizing p with
  | here => exact ⟨_,e.symm,.here⟩
  | step f _ ih =>
    cases e
    cases f with
    | bind g =>
      obtain ⟨_,rfl,u⟩ := ih rfl
      exact ⟨_,rfl,.step g u⟩
theorem Safe.beam {p : L (Option A)} (h : Safe @P b z (abs a p)) (g : b < a) :
    Beam @P b z (abs a p) := by
  obtain ⟨_,d,t⟩ := h
  obtain ⟨_,rfl,_⟩ := d.absInv
  refine ⟨_,d,t,?_⟩
  intro _ _ e
  obtain ⟨_,l,_⟩ := e.absInv
  cases l
  exact g
theorem Safe.abs {p : L (Option A)} (h : Safe @P b (some z) p) (e : Plain @P) (a : Nat) :
    Safe @P b z (abs a p) := by
  obtain ⟨_,d,t⟩ := h
  refine ⟨_,d.under a,?_⟩
  intro u g
  obtain ⟨_,rfl,l⟩ := g.absInv
  exact e.lambda (t l)
theorem Shut.split (h : Shut b m) (d : Walk (low b) (ap a m n) r) :
    ∃ u v, r = ap a u v ∧ Walk (low b) m u ∧ Walk (low b) n v := by
  generalize g : ap a m n = x at d
  induction d generalizing m n with
  | here => exact ⟨_,_,g.symm,.here,.here⟩
  | step e _ ih =>
    cases g
    cases e with
    | root p _ _ => exact (Nat.not_lt.mpr p (h .here)).elim
    | pair l r =>
      obtain ⟨_,_,rfl,u,v⟩ := ih (fun q => h (.step l q)) rfl
      exact ⟨_,_,rfl,.step l u,.step r v⟩

theorem Beam.apply (h : Beam @P b z m) (e : Plain @P) (g : Safe @P b z n) (a : Nat) :
    Beam @P b z (ap a m n) := by
  obtain ⟨_,d,u,f⟩ := h
  obtain ⟨_,j,k⟩ := g
  refine ⟨_,d.pair a j,?_,?_⟩
  · intro _ l
    obtain ⟨_,_,rfl,s,t⟩ := f.split l
    exact e.pair (u s) (k t)
  · intro _ _ l
    obtain ⟨_,_,w,_⟩ := f.split l
    cases w
theorem Safe.answer (h : Safe @P b z m) {x : T A} (g : Walk (low b) m n)
    (l : read n = x) : ∃ y, Red x y ∧ P z y := by
  obtain ⟨_,d,u⟩ := h
  obtain ⟨_,a,e⟩ := g.rectangle d
  cases l
  exact ⟨_,a.see,u e⟩


/- Supply tests lower the remaining depth. We can choose one reduct of
   an expression to certify safety while keeping its untraversed open
   body for the separate supply tests. -/
def Strong (P : Test) (b k : Nat) {A : Type} (z : A) (m : L A) : Prop :=
  ∀ {B : Type} (f : A → B), Function.Injective f →
    Beam @P b (f z) (rn f m) ∨ ∃ p u,
      Walk all (rn f m) (abs p u) ∧ k ≤ p ∧ Safe @P b (f z) (abs p u) ∧
      ∀ q, p ≤ q → k ≤ q → q ≤ b → ∀ n : L B, Strong @P b (q+1) (f z) n →
        Strong @P b (q+1) (f z) (pay 0 q u n)
termination_by b + 1 - k
decreasing_by all_goals omega

def View (P : Test) (b k : Nat) (z : A) (m : L A) : Prop :=
  Beam @P b z m ∨ ∃ p u,
    Walk all m (abs p u) ∧ k ≤ p ∧ Safe @P b z (abs p u) ∧
    ∀ q, p ≤ q → k ≤ q → q ≤ b → ∀ n : L A, Strong @P b (q+1) z n →
      Strong @P b (q+1) z (pay 0 q u n)
theorem introStrong :
    Strong @P b k z m ↔ ∀ {B : Type} (f : A → B), Function.Injective f →
      View @P b k (f z) (rn f m) := by
  rw [Strong]
  rfl
theorem Strong.view (h : Strong @P b k z m) : View @P b k z m := by
  have g := introStrong.mp h id (fun _ _ t => t)
  rw [rnId] at g
  exact g
theorem Strong.shift (h : Strong @P b k z m) (f : A → B) (e : Function.Injective f) :
    Strong @P b k (f z) (rn f m) := by
  apply introStrong.mpr
  intro _ g w
  rw [rnRn]
  exact introStrong.mp h (fun i => g (f i)) (fun _ _ t => e (w t))
theorem Strong.safe (h : Strong @P b k z m) : Safe @P b z m := by
  rcases h.view with v | ⟨_,_,e,_,u,_⟩
  · exact v.safe
  · exact u.prev e
theorem Strong.weaker (h : Strong @P b k z m) (d : i ≤ k) :
    Strong @P b i z m := by
  apply introStrong.mpr
  intro _ f g
  rcases introStrong.mp h f g with v | ⟨p,u,e,w,y,t⟩
  · exact .inl v
  · exact .inr ⟨p,u,e,Nat.le_trans d w,y,fun q l _ => t q l (Nat.le_trans w l)⟩
theorem Strong.raised (h : Strong @P b k z m) (i : Nat) :
    Strong @P b i z (liftAt i m) := by
  apply introStrong.mpr
  intro _ f g
  rw [rnLift]
  rcases introStrong.mp h f g with v | ⟨p,u,e,w,y,t⟩
  · exact .inl (v.raised _)
  · refine .inr ⟨max i p,u,e.rootUp i,Nat.le_max_left _ _,y.raised _,?_⟩
    intro q l _ r a s
    exact t q (by omega) (by omega) r a s
theorem Walk.rn (h : Walk c m n) (f : A → B) : Walk c (rn f m) (rn f n) :=
  h.mapped (fun g => g.renamed f)
theorem View.prev (v : View @P b k z m) (h : Walk all r m) : View @P b k z r := by
  rcases v with v | ⟨p,u,e,w,y,t⟩
  · exact .inl (v.prev h)
  · exact .inr ⟨p,u,h.trans e,w,y,t⟩
theorem Strong.prev (h : Strong @P b k z m) (e : Walk all r m) : Strong @P b k z r := by
  apply introStrong.mpr
  intro _ f g
  exact (introStrong.mp h f g).prev (e.rn f)
theorem appStrong (d : Plain @P) (h : Strong @P b 0 z m) (l : Strong @P b 0 z n) (a : Nat) :
    Strong @P b 0 z (ap a m n) := by
  apply introStrong.mpr
  intro B f g
  rw [rn]
  have r := l.shift f g
  rcases introStrong.mp h f g with v | ⟨p,u,e,_,y,t⟩
  · exact .inl (v.apply d r.safe a)
  · by_cases s : p ≤ b
    · have h' := t p (Nat.le_refl _) (Nat.zero_le _) s _ (r.raised (p+1))
      have eq : pay 0 p u (liftAt (p+1) (rn f n)) =
          liftAt (p+1) (inst (at0 (liftAt (p+1) (rn f n))) u) := by
        rw [pay,liftZero,liftLift,Nat.max_self]
      rw [eq] at h'
      have k := ((h'.raised a).weaker (Nat.zero_le _)).view
      apply k.prev
      exact (e.pair a .here).trans
        (One.forward (.root trivial (.self _) (.self _)))
    · exact .inl (((y.beam (by omega)).prev e).apply d r.safe a)
#print axioms appStrong


theorem Walk.nameInv {x : A} (h : Walk c (name i x) m) : m = name i x := by
  generalize e : name i x = w at h
  induction h with
  | here => rfl
  | step a _ ih => cases e; cases a; exact ih rfl

theorem safeVar {x : A} (q : x ≠ z) (d : Plain @P) (b i : Nat) :
    Strong @P b 0 z (name i x) := by
  apply introStrong.mpr
  intro _ f g
  refine .inl ⟨_,.here,?_,?_⟩
  · intro _ h
    change Walk _ (name i (f x)) _ at h
    rw [h.nameInv]
    exact d.other (fun l => q (g l))
  · intro _ _ h
    change Walk _ (name i (f x)) _ at h
    cases h.nameInv

def supplied (s : A → L B) (v : L B) : Option A → L B
  | none => v
  | some x => s x
theorem supplyBody (s : A → L B) (v : L B) (m : L (Option A)) :
    inst (at0 v) (inst (upAt s) m) = inst (supplied s v) m := by
  rw [instInst]
  congr 1
  funext x
  cases x with
  | none => exact liftZero _
  | some y =>
    change inst (at0 v) (rn some (s y)) = s y
    rw [instRn]
    exact instId _
theorem build (d : Plain @P) {y : B} (m : L A) {s : A → L B}
    (h : ∀ x, Strong @P b 0 y (s x)) : Strong @P b 0 y (inst s m) := by
  induction m generalizing B with
  | name i x => exact ((h x).raised i).weaker (Nat.zero_le _)
  | ap _ _ _ l r => exact appStrong d (l h) (r h) _
  | @abs A i m ih =>
    apply introStrong.mpr
    intro C f g
    rw [rnInst,inst]
    let t := fun x => rn f (s x)
    have ht (x : A) : Strong @P b 0 (f y) (t x) := (h x).shift f g
    refine .inr ⟨i,inst (upAt t) m,.here,Nat.zero_le _,?_,?_⟩
    · apply Safe.abs _ d
      apply Strong.safe (k:=0)
      apply ih
      intro x
      cases x with
      | none => exact safeVar (by intro e; cases e) d _ _
      | some x => exact (ht x).shift some (fun _ _ l => Option.some.inj l)
    · intro q _ _ _ n h
      rw [pay,liftZero,supplyBody]
      apply Strong.raised (k:=0)
      apply ih
      intro x
      cases x with
      | none => exact (h.raised (q+1)).weaker (Nat.zero_le _)
      | some x => exact ht x

theorem cofinal (d : Plain @P) {x : T A} {w : T B} (f : A → T B) (h : Red (sub f x) w)
    (z : B) (g : ∀ b i, Strong @P b 0 z (fresh (f i))) :
    ∃ q, Red w q ∧ P z q := by
  have a : read (inst (fun i => fresh (f i)) (fresh x)) = sub f x := by
    simp only [instRead,readFresh]
  obtain ⟨b,_,u,l⟩ := inflateMany h a
  exact (build d (fresh x) (g b)).safe.answer u l
#print axioms build
#print axioms cofinal


/- Literal callback and its forbidden states. -/
def cb (x : T A) := lam (app (var none) (app (ren some x) (var none)))
def V : T A := lam (cb (var none))
def state (z : A) : Nat → T A
  | 0 => var z
  | i+1 => app (state z i) V
theorem stateRen (z : A) (i : Nat) (f : A → B) :
    ren f (state z i) = state (f z) i := by
  induction i with
  | zero => rfl
  | succ i e => rw [state,ren,e]; rfl
theorem cbRen (x : T A) (f : A → B) : ren f (cb x) = cb (ren f x) := by
  simp only [cb,ren,renRen]; rfl
theorem locked (x : A) : Rigid (var x) := by intro _ h; cases h; rfl
theorem lockedApp {x y : T A} (h : Rigid x) (e : Rigid y)
    (l : ∀ a, x ≠ lam a) : Rigid (app x y) := by
  intro _ d
  cases d with
  | app a b => rw [h a,e b]
  | root => exact (l _ rfl).elim
theorem lockV : Rigid (V : T A) := by
  apply rigidLam
  apply rigidLam
  exact lockedApp (locked _) (lockedApp (locked _) (locked _) (by intro a e; cases e))
    (by intro a e; cases e)
theorem noState (z : A) (i : Nat) : ∀ a, state z i ≠ lam a := by
  intro a e; cases i <;> cases e
theorem lockS (z : A) (i : Nat) : Rigid (state z i) := by
  induction i with
  | zero => exact locked _
  | succ i e => exact lockedApp e lockV (noState _ _)
theorem lockC (z : A) (i : Nat) : Rigid (cb (state z i)) := by
  rw [cb,stateRen]
  exact rigidLam (lockedApp (locked _)
    (lockedApp (lockS _ _) (locked _) (noState _ _)) (by intro a e; cases e))

inductive Pass : {A : Type} → A → T A → Prop where
  | other {A : Type} {z i : A} : i ≠ z → Pass z (var i)
  | lambda {A : Type} {z : A} {m : T (Option A)} : Pass (some z) m → Pass z (lam m)
  | pair {A : Type} {z : A} {m n : T A} : Pass z m → Pass z n → Pass z (app m n)
  | miss {A : Type} {z : A} {m : T A} (i : Nat) : ¬ Beta m V → Pass z (app (state z i) m)
theorem plain : Plain @Pass where
  other := .other
  lambda := .lambda
  pair := .pair
theorem passC (z : A) (i : Nat) : Pass z (cb (state z i)) := by
  rw [cb,stateRen]
  refine .lambda (.pair (.other (by intro e; cases e)) (.miss _ ?_))
  intro e; cases rigidBeta (locked _) lockV e
theorem noPass (z : A) (i : Nat) : ¬ Pass z (state z i) := by
  induction i with
  | zero =>
    intro h; cases h with | other g => exact g rfl
  | succ i ih =>
    rw [state]
    generalize e : state z i = w at *
    intro h
    cases h with
    | pair g _ => exact ih g
    | miss _ g => exact g .refl

theorem badRen {x : T A} (z : A) (h : ¬ Beta x V) (f : A → B)
    (e : Function.Injective f) : ¬ Beta (ren f x) V := by
  classical
  intro g
  let r : B → A := fun y => if u : ∃ t, f t = y then Classical.choose u else z
  have re (i : A) : r (f i) = i := by
    have d : ∃ t, f t = f i := ⟨i,rfl⟩
    unfold r
    rw [dif_pos d]
    exact e (Classical.choose_spec d)
  obtain ⟨_,l,p⟩ := churchRosser.mp g
  cases lockV.eq p
  have q := l.map (f:=ren r) (fun u => u.rename r)
  apply h
  have eq : ren r (ren f x) = x := by
    rw [renRen]
    have w : (fun i => r (f i)) = id := funext re
    rw [w]
    have q : ∀ {A : Type} (x : T A), ren id x = x := by
      intro A x
      induction x with
      | var => rfl
      | app _ _ a b => rw [ren,a,b]
      | @lam A m d =>
        have e : Option.map (@id A) = id := by funext x; cases x <;> rfl
        rw [ren,e,d]
    exact q x
  rw [eq] at q
  exact q.sound
theorem missRed {x y : T A} (z : A) (i : Nat) (h : ¬ Beta x V)
    (u : Red (app (state z i) x) y) :
    Pass z y ∧ (∀ t, y ≠ lam t) := by
  generalize e : app (state z i) x = m at u
  induction u generalizing x with
  | refl => cases e; exact ⟨.miss _ h,by intro t g; cases g⟩
  | step a _ ih =>
    cases e
    generalize s : state z i = w at a
    cases a with
    | app l r =>
      cases s; cases (lockS z i) l; exact ih (fun g => h (r.sound.trans g)) rfl
    | root => exact (noState _ _ _ s).elim
theorem failed {x : T A} (e : read m = app (state z i) x) (h : ¬ Beta x V) :
    Strong @Pass b 0 z m := by
  apply introStrong.mpr
  intro B f g
  have eq : read (rn f m) = app (state (f z) i) (ren f x) := by rw [rnRead,e,ren,stateRen]
  refine .inl ⟨_,.here,?_,?_⟩
  · intro _ d
    have s := d.see
    rw [eq] at s
    exact (missRed _ _ (badRen z h f g) s).1
  · intro j a d
    have s := d.see
    rw [eq] at s
    exact ((missRed _ _ (badRen z h f g) s).2 _ rfl).elim
#print axioms failed


theorem consume {p : L (Option A)} (e : read (abs a p) = cb (state z i)) (n : L A) :
    read (inst (at0 (liftAt (j+1) n)) p) =
      app (read n) (app (state z i) (read n)) := by
  have t := lam.inj e
  change read p = app (var none) (app (ren some (state z i)) (var none)) at t
  have r := payRead 0 j p n
  rw [pay,liftRead,liftRead,t,sub,sub,sub,sub,plug,cancel] at r
  exact r
theorem consumeShape {p : L (Option A)} (e : read (abs a p) = cb (state z i)) (n : L A)
    (j : Nat) :
    ∃ r v,
      inst (at0 (liftAt (j+1) n)) p = ap r (liftAt v (liftAt (j+1) n))
        (inst (at0 (liftAt (j+1) n)) (match p with | ap _ _ y => y | _ => p)) := by
  cases p with
  | ap _ x y =>
    cases x with
    | name _ w =>
      have g := (app.inj (lam.inj e)).1
      cases w <;> cases g
      exact ⟨_,_,rfl⟩
    | _ => cases e
  | _ => cases e
theorem failedSupply {p : L (Option A)} (e : read (abs a p) = cb (state z i))
    (h : Strong @Pass b (j+1) z n) (g : ¬ Beta (read n) V) :
    Strong @Pass b (j+1) z (pay 0 j p n) := by
  have d := consume (j:=j) e n
  obtain ⟨r,v,w⟩ := consumeShape e n j
  rw [w,read] at d
  rw [pay,liftZero,w]
  exact (appStrong plain (((h.raised (j+1)).raised v).weaker (Nat.zero_le _))
    (failed (app.inj d).2 g) r).raised (j+1)
theorem rawSuccess (g : Beta (read n) V) (z : A) (i : Nat) :
    Red (app (read n) (app (state z i) (read n))) (cb (state z (i+1))) := by
  obtain ⟨_,d,f⟩ := churchRosser.mp g
  cases lockV.eq f
  apply Red.trans (d.app (.app .refl d))
  apply Red.step (Par.root (.refl _) (.refl _))
  exact .refl
theorem climb {p : L (Option A)} (e : read (abs a p) = cb (state z i))
    (g : Beta (read n) V) (j : Nat) :
    ∃ r t, Walk all (pay 0 j p n) (abs r t) ∧ j+1 ≤ r ∧
        read (abs r t) = cb (state z (i+1)) := by
  have d := rawSuccess g z i
  rw [← consume (j:=j) e n] at d
  obtain ⟨w,h,x⟩ := freeMany d
  rw [pay,liftZero]
  cases w with
  | abs r t =>
    exact ⟨max (j+1) r,t,h.rootUp _,Nat.le_max_left _ _,x⟩
  | _ => cases x
theorem callSafe (b : Nat) (e : read m = cb (state z i)) : Safe @Pass b z m := by
  refine ⟨_,.here,?_⟩
  intro u d
  have g := d.see
  rw [e] at g
  rw [Rigid.eq (lockC z i) g]
  exact passC _ _
theorem gate {A : Type} {a i k : Nat} {z : A} {p : L (Option A)} (e : read (abs a p) = cb (state z i))
    (g : k ≤ a) : Strong @Pass b k z (abs a p) := by
  apply introStrong.mpr
  intro B f _
  have sf : read (rn f (abs a p)) = cb (state (f z) i) := by rw [rnRead,e,cbRen,stateRen]
  refine .inr ⟨a,rn (Option.map f) p,.here,g,callSafe _ sf,?_⟩
  intro j _ _ hj n h
  change read (abs a (rn (Option.map f) p)) = _ at sf
  by_cases u : Beta (read n) V
  · obtain ⟨r,t,d,x,w⟩ := climb sf u j
    exact (gate w x).prev d
  · exact failedSupply sf h u
termination_by b + 1 - k
decreasing_by omega
theorem input (b : Nat) (z : A) (i : Nat) :
    Strong @Pass b 0 z (fresh (cb (state z i))) :=
  gate (i:=i) (readFresh (cb (state z i))) (Nat.zero_le _)

theorem covered (x : T A) (f : A → T B) (z : B)
    (e : ∀ i, (∃ j, f i = cb (state z j)) ∨ ∃ v, f i = var v ∧ v ≠ z)
    {w : T B} (h : Red (sub f x) w) :
    ∃ y, Red w y ∧ Pass z y := by
  apply cofinal plain f h z
  intro b i
  rcases e i with ⟨j,h⟩ | ⟨v,h,g⟩
  · rw [h]; exact input _ _ _
  · rw [h]; exact safeVar g plain _ _
theorem coveredBeta (x : T A) (f : A → T B) (z : B)
    (e : ∀ i, (∃ j, f i = cb (state z j)) ∨ ∃ v, f i = var v ∧ v ≠ z)
    {w : T B} (h : Beta (sub f x) w) :
    ∃ y, Red w y ∧ Pass z y := by
  obtain ⟨_,t,u⟩ := churchRosser.mp h
  obtain ⟨_,j,k⟩ := covered x f z e t
  exact ⟨_,u.trans j,k⟩
#print axioms climb
#print axioms gate
#print axioms coveredBeta


/-- The state and also any later state remain missing under arbitrary
   beta conversion of a generated parameter. -/
theorem hidden (x : T A) (f : A → T B) (z : B)
    (e : ∀ i, (∃ j, f i = cb (state z j)) ∨ ∃ v, f i = var v ∧ v ≠ z)
    (j : Nat) : ¬ Beta (sub f x) (state z j) := by
  intro t
  obtain ⟨_,u,y⟩ := coveredBeta x f z e t
  cases Rigid.eq (lockS z j) u
  exact noPass _ _ y
theorem advance (z : A) (i : Nat) : Red (app (cb (state z i)) V) (cb (state z (i+1))) := by
  apply Red.step (Par.root (.refl _) (.refl _))
  simp only [sub,plug,cancel]
  apply Red.step (Par.root (.refl _) (.refl _))
  exact .refl
#print axioms hidden
#print axioms advance
end FrontierResearch.Callback


```
