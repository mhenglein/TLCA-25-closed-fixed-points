"""Lean stdin. Test directed two-field projection and rank descent for expanded links."""
print(r"""import FrontierResearch.Directed.Project
import FrontierResearch.Directed.Delay
open FrontierResearch FrontierResearch.T FrontierResearch.Stages
open FrontierResearch.Directed.Budget FrontierResearch.Directed.Project
set_option autoImplicit false
namespace Common
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {m n i j b : Nat} {K W X Y Z R Q : Closed}

def pack (K X : Closed) : Closed := lam (a ·ₗ w K ·ₗ w X)
abbrev inst (c : Data) (X : Closed) := Shorten.out (body c) X
abbrev lay (c : Data) (K X : Closed) := inst c (pack K X)

theorem less (h : Compare i X Y) (u : i ≤ j) : Compare j X Y := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,pad p u,q⟩

theorem bodyFields {K X : Closed} {t : Body}
    (d : Rounds i (a ·ₗ w K ·ₗ w X) t) :
    ∃ v u, t = a ·ₗ v ·ₗ u ∧ Rounds i (w K) v ∧ Rounds i (w X) u := by
  have r : Rigid a := by intro _ e; cases e; rfl
  have no : ∀ {g}, Red a (lam g) → False := by
    intro g e; cases r.eq e
  have spine : ∀ {g}, Red (a ·ₗ w K) (lam g) → False := by
    intro g e
    obtain ⟨_,q⟩ := count e
    obtain ⟨_,_,h,_⟩ := inertApp q no
    cases h
  obtain ⟨l,u,rfl,b,c⟩ := inertApp d spine
  obtain ⟨v,t,rfl,e,f⟩ := inertApp b no
  rw [r.eq (erase e)]
  exact ⟨_,_,rfl,f,c⟩

theorem unweaken {u : Body} (l : Rounds i (w X) u) (r : Rounds j (w Y) u) :
    Compare i X Y := by
  have m : ∀ {s t : Body}, Par s t → Par (sub (plug X) s) (sub (plug X) t) :=
    fun e => e.subst (fun _ => .refl _)
  have g := FrontierResearch.Directed.Budget.map _ m l
  have h := FrontierResearch.Directed.Budget.map _ m r
  rw [w,cancel] at g h
  exact ⟨_,g,erase h⟩

theorem fields (h : Compare i (pack K X) (pack W Y)) :
    Compare i K W ∧ Compare i X Y := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,rfl,d⟩ := binder l
  obtain ⟨_,e,g⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨_,r⟩ := count g
  obtain ⟨_,_,rfl,v,u⟩ := bodyFields d
  obtain ⟨_,_,eq,t,s⟩ := bodyFields r
  cases (app.inj (app.inj eq).1).2
  cases (app.inj eq).2
  exact ⟨unweaken v t,unweaken u s⟩

theorem sameHead {u v : Body} (p : WeakHead.Path X (lam u)) (q : WeakHead.Path X (lam v)) :
    u = v := by
  generalize e : lam u = z at p
  induction p with
  | refl => cases e; cases q with
    | refl => rfl
    | step d _ => cases d
  | step d _ ih => cases q with
    | refl => cases d
    | step g k => cases d.det g; exact ih k e

theorem exactBinder {u v : Body} (p : WeakHead.Path X (lam u)) (q : Red X (lam v)) :
    Red (lam u) (lam v) := by
  obtain ⟨t,d,r⟩ := WeakHead.factor q
  cases r with
  | lam h => cases sameHead p d; exact .lam h

abbrev bad := Factor.omegaTerm
abbrev anchor (c : Data) := inst c bad
def many (e k x : Closed) : Nat → Closed
  | 0 => x
  | n+1 => e ·ₗ pack k (many e k x n)

theorem badHead {z : Body} (h : Beta X bad) (p : Red X (lam z)) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp (p.sound.symm.trans h)
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  cases Factor.omegaControl.2.1 _ r

structure Table (c : Data) (b : Nat) where
  start : Closed
  code : Closed
  row : Nat → Closed → Closed → Prop
  startPrice : Compare b start (anchor c)
  codePrice : ∀ k x, Compare b (code ·ₗ pack k x) (lay c k x)
  next : ∀ {m k x}, row m k x → ∃ y, row m k y ∧ Compare m x (lay c k y)
  unitRule : ∀ k, Beta (lay c k (anchor c)) (anchor c)
  printed : ∀ {m k x}, row m k x → ∃ v, Beta x (many code k v m) ∧
      Beta (lay c k (many code k v m)) (anchor c)
  raw : ∀ {z}, End c z → Beta z bad ∨
    ∃ k x, WeakHead.Path z (pack k x) ∧ (x = start ∨
      ∃ m v, row m k v ∧ x = many code k v m)

variable {T : Table c b}

theorem split {i : Nat} (t : Table c b)
    (h : Compare i (lay c K Y) (inst c Z)) :
    Compare i (pack K Y) Z ∨
    ∃ k x, Compare i K k ∧ Compare i Y x ∧
      (x = t.start ∨ ∃ m v, t.row m k v ∧ x = many t.code k v m) := by
  obtain ⟨M,g,p⟩ := project h
  rcases g with rfl | e
  · exact .inl p
  obtain ⟨_,d,r⟩ := p
  obtain ⟨u,rfl,l⟩ := binder d
  rcases t.raw e with f|⟨k,x,q,s⟩
  · exact (badHead f r).elim
  have z : Compare i (pack K Y) (pack k x) := ⟨_,d,exactBinder q r⟩
  exact .inr ⟨_,_,(fields z).1,(fields z).2,s⟩

theorem change (h : Beta X Y) : Beta (lay c K X) (lay c K Y) := by
  have shift : Beta (w X) (w Y) := by
    obtain ⟨_,g,p⟩ := churchRosser.mp h
    exact (Red.map (fun x => x.rename some) g).sound.trans
      (Red.map (fun x => x.rename some) p).sound.symm
  have r : Beta (pack K X) (pack K Y) := .lam (.app .refl shift)
  have d : Beta (classifier c ·ₗ pack K X) (lay c K X) := .root
  exact d.symm.trans ((Beta.app .refl r).trans Beta.root)

theorem image (h : T.row m K X) : Beta (lay c K X) (anchor c) := by
  obtain ⟨_,p,q⟩ := T.printed h
  exact (change p).trans q

theorem phase (h : T.row m K X) : Beta X (anchor c) := by
  obtain ⟨_,p,q⟩ := T.next h
  exact q.sound.trans (image p)

theorem expand (h : T.row m K X) (n : Nat) :
    Beta (many T.code K X n) (anchor c) := by
  induction n with
  | zero => exact phase h
  | succ _ ih =>
    exact (T.codePrice _ _).sound.trans ((change ih).trans (T.unitRule _))

def Printed (T : Table c b) (k x : Closed) : Prop :=
  x = T.start ∨ ∃ m v, T.row m k v ∧ x = many T.code k v m

theorem value (h : Printed T K X) : Beta X (anchor c) := by
  rcases h with rfl|⟨_,_,g,rfl⟩
  · exact T.startPrice.sound
  · exact expand g _

theorem reflect (t : Table c b) (h : Beta (lay c K X) (anchor c)) :
    Beta X (anchor c) := by
  obtain ⟨_,p⟩ := compareIff.mp h
  rcases split t p with u|⟨k,x,_,q,h⟩
  · exact (badHead u.sound .refl).elim
  · exact q.sound.trans (value (T:=t) (K:=k) h)

theorem kernel (t : Table c b) (g : Beta (lay c K X) (lay c W Y)) :
    Beta X Y ∧ (Beta K W ∨ Beta X (anchor c)) := by
  obtain ⟨_,p⟩ := compareIff.mp g
  rcases split t p with u|⟨k,x,_,q,h⟩
  · obtain ⟨l,r⟩ := fields u
    exact ⟨r.sound,.inl l.sound⟩
  · have a := q.sound.trans (value (T:=t) (K:=k) h)
    have e := reflect t (g.symm.trans ((change a).trans (t.unitRule _)))
    exact ⟨a.trans e.symm,.inr a⟩

variable {A : Type} {a₀ a₁ : A} {r : Nat}

-- When an old key agrees, large levels take a decreasing edge
-- unless that key itself carries a marked call compared to the anchor.
structure Run (T : Table c b) (A : Type) where
  mark : A → Closed → Prop
  rank : A → Closed → Nat
  bounded : ∀ a k, rank a k ≤ b
  release : ∀ {a x i z}, mark a x → Beta x (anchor c) → Compare i x (inst c z) →
    ∃ d k y j, mark d y ∧ j+b < i ∧ Compare j (lay c k y) (inst c z) ∧
     (∀ {m w v}, T.row m w v → Beta k w →
       m ≤ b ∨ rank d w < rank a w ∨ ((∃ e, mark e k) ∧ w = T.start))

variable {P : Run T A}

inductive Target (P : Run T A) (s : A) : Closed → Prop where
  | unit : Target P s T.start
  | stack {m k v r} : T.row m k v → (m ≤ b ∨ P.rank s k < r) →
      Target P s (many T.code k v r)

theorem fresh (P : Run T A) (s : A) (g : Printed T K X) : Target P s X := by
  rcases g with rfl|⟨m,x,u,rfl⟩
  · exact .unit
  · exact .stack u (by have := P.bounded s K; omega)

theorem same (h : Target P a₀ X) : Beta X (anchor c) := by
  cases h with
  | unit => exact T.startPrice.sound
  | stack l _ => exact expand l _

theorem prepare (h : Target P a₀ X) :
    ∃ Z, Compare b X (inst c Z) ∧
      (Z = bad ∨ ∃ k y m r, Z = pack k (many T.code k y r) ∧
        T.row m k y ∧ (m ≤ b ∨ P.rank a₀ k < r+1)) := by
  cases h with
  | unit => exact ⟨_,T.startPrice,.inl rfl⟩
  | @stack m k v r l e =>
    cases r with
    | zero =>
      have u : m ≤ b := by omega
      obtain ⟨y,h,g⟩ := T.next l
      exact ⟨_,less g u,.inr ⟨k,y,m,0,rfl,h,.inl u⟩⟩
    | succ r =>
      exact ⟨_,T.codePrice _ _,.inr ⟨k,v,m,r,rfl,l,e⟩⟩

theorem cheaper (h : P.mark a₀ X) (t : Target P a₀ Y) (p : Compare i X Y) :
    ∃ j d u v, j < i ∧ P.mark d u ∧ Target P d v ∧ Compare j u v := by
  obtain ⟨z,f,ok⟩ := prepare t
  obtain ⟨d,k,y,j,a,n,r,e⟩ := P.release h (p.sound.trans (same t)) (p.right f)
  have low : j < i := by omega
  rcases split T r with o|⟨w,x,_,q,g⟩
  · rcases ok with rfl|⟨w,u,m,r₀,rfl,v,b₀⟩
    · exact (badHead o.sound .refl).elim
    obtain ⟨l,q⟩ := fields o
    rcases e v l.sound with z|z|⟨⟨s,u⟩,rfl⟩
    · exact ⟨_,_,_,_,low,a,.stack v (.inl z),q⟩
    · exact ⟨_,_,_,_,low,a,.stack v (by omega),q⟩
    · exact ⟨_,_,_,_,low,u,.unit,l⟩
  · exact ⟨_,_,_,_,low,a,fresh P d (K:=w) g,q⟩

theorem avoid {a₀ : A} {i : Nat} {X Y : Closed} (h : P.mark a₀ X) (t : Target P a₀ Y) (p : Compare i X Y) : False := by
  obtain ⟨j,_,_,_,n,a,u,q⟩ := cheaper h t p
  exact avoid a u q
termination_by i

theorem outside (h : P.mark a₀ X) : ¬ Beta X (anchor c) := by
  intro e
  obtain ⟨_,d⟩ := compareIff.mp (e.trans T.startPrice.sound.symm)
  exact avoid h .unit d

theorem old (h : P.mark a₀ X) (p : Compare i (lay c K X) (lay c W Y)) :
    Compare i K W ∧ Compare i X Y := by
  rcases split T p with q|⟨w,x,_,q,g⟩
  · exact fields q
  · exact (outside h (q.sound.trans (value (T:=T) (K:=w) g))).elim

open FrontierResearch.Directed.Delay FrontierResearch.Factor
variable {h : Nat} {M N F D S t u : Closed} {v : Body}

-- One charged guard with an arbitrary additional argument that can change.
theorem lastTick (a : Tick M N) (p : Rounds i (M ·ₗ t) (lam v)) :
    ∃ j u, i = j+1 ∧ Red t u ∧ Rounds j (N ·ₗ u) (lam v) := by
  induction i generalizing t with
  | zero => cases p
  | succ k ih =>
    cases p with
    | more d r =>
      cases d with
      | root => cases a.1
      | app l g =>
        rcases a.2 _ l with e|e
        · subst e
          obtain ⟨j,u,b,z,q⟩ := ih r
          exact ⟨k,u,rfl,.step g z,pad q (by omega)⟩
        · subst e
          exact ⟨k,_,rfl,.step g .refl,r⟩

def stem (h : Nat) (U N D S : Closed) :=
  chain h (suspend h U) ·ₗ N ·ₗ D ·ₗ S

theorem cost (h : Nat) (a : normal M = true) (b : normal N = true)
    (c : normal D = true) (s : normal S = true)
    (p : Rounds i (stem h M N D S ·ₗ t) (lam v)) :
    ∃ j u, i = j+h ∧ Red t u ∧ Rounds j (M ·ₗ N ·ₗ D ·ₗ S ·ₗ u) (lam v) := by
  induction h generalizing i t with
  | zero => exact ⟨i,t,rfl,.refl,p⟩
  | succ k ih =>
    rw [stem,chain,suspend] at p
    have tick₀ := ((((tick (suspendNormal k a)).spine k).arg b).arg c).arg s
    obtain ⟨j,u,e,l,t'⟩ := lastTick tick₀ p
    obtain ⟨n,v,g,r,q⟩ := ih t'
    exact ⟨n,v,by omega,l.trans r,q⟩

theorem release (h : Nat) (a : normal M = true) (d : normal N = true)
    (f : normal D = true) (s : normal S = true)
    (p : Compare i (stem h M N D S ·ₗ t) (inst c Z)) :
    ∃ j u, i = j+h ∧ Red t u ∧ Compare j (M ·ₗ N ·ₗ D ·ₗ S ·ₗ u) (inst c Z) := by
  obtain ⟨_,l,r⟩ := p
  rw [inst,outBody] at r
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  obtain ⟨j,u,e,k,w⟩ := cost h a d f s l
  exact ⟨j,u,e,k,_,w,by rw [inst,outBody]; exact r⟩

def Ends (F : Closed) := ∃ g : FrontierResearch.T (Option (Option Empty)), WeakHead.Path F (lam (lam g))

theorem lastApp (q : Ends F) (p : Red (F ·ₗ t) (M ·ₗ N)) : Red t N := by
  obtain ⟨g,q⟩ := q
  obtain ⟨z,d,r⟩ := WeakHead.factor p
  clear p
  generalize e : F ·ₗ t = w at d
  induction d generalizing F with
  | refl => cases e; cases r; assumption
  | step h _ ih =>
    cases e
    cases h with
    | root =>
      cases q with
      | refl =>
        rename_i d
        cases d with
        | refl => cases r
        | step a _ => cases a
      | step a _ => cases a
    | left l =>
      cases q with
      | refl => cases l
      | step a k => cases l.det a; exact ih k r rfl

theorem contact (f : Ends F) (g : Ends D)
    (q : WeakHead.Path (D ·ₗ u) (lam v)) (fee : Compare j (lam v) Z)
    (e : Compare i (F ·ₗ t) (D ·ₗ u)) :
    Beta t u ∨ Compare (i+j) (F ·ₗ t) Z := by
  obtain ⟨r,l,d⟩ := e
  cases r with
  | var e => cases e
  | app m n =>
    exact .inl ((lastApp f (erase l)).sound.trans (lastApp g d).sound.symm)
  | lam w =>
    have q' : Compare i (F ·ₗ t) (lam v) := ⟨_,l,exactBinder q d⟩
    exact .inr (q'.right fee)

-- Strict decrease on a comparison of two tagged outputs.
theorem recover (M N D S : Closed) (a : normal M = true) (d : normal N = true)
    (f : normal D = true) (s : normal S = true) (hh : j < h)
    (l : Ends (stem h M N D S)) (r : Ends F)
    (q : WeakHead.Path (F ·ₗ u) (lam v)) (fee : Compare j (lam v) (lay c W Y))
    (e : Compare i (stem h M N D S ·ₗ t) (F ·ₗ u))
    (run : ∀ t', Red t t' → ∃ k x, Red (M ·ₗ N ·ₗ D ·ₗ S ·ₗ t') (lay c k x) ∧
      P.mark a₀ x) :
    Beta t u ∨ ∃ j' t' k x, j' < i ∧ Red t t' ∧
      Red (M ·ₗ N ·ₗ D ·ₗ S ·ₗ t') (lay c k x) ∧ Compare j' k W ∧ Compare j' x Y := by
  rcases contact l r q fee e with b|z
  · exact .inl b
  obtain ⟨w,t',eq,g,cost⟩ := release h a d f s z
  obtain ⟨k,x,R,A⟩ := run t' g
  exact .inr ⟨w,t',k,x,by omega,g,R,old A (cost.left R)⟩

#print axioms less
#print axioms bodyFields
#print axioms unweaken
#print axioms fields
#print axioms sameHead
#print axioms exactBinder
#print axioms badHead
#print axioms split
#print axioms change
#print axioms image
#print axioms phase
#print axioms expand
#print axioms value
#print axioms reflect
#print axioms kernel
#print axioms fresh
#print axioms same
#print axioms prepare
#print axioms cheaper
#print axioms avoid
#print axioms outside
#print axioms old
#print axioms lastTick
#print axioms cost
#print axioms release
#print axioms lastApp
#print axioms contact
#print axioms recover
end Common
""")
