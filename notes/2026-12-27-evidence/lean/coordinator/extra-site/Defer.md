# Defer.lean

Historical Lean input for coordinator/extra-site. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- C0. Can a step below a closed old child be deferred exactly when there
   are outstanding surrounding supplies? Occurrence-level factorization,
   assuming at most one hole at each open stage. No claim here about the
   controller, the repaired cut, or which reading is minimal. -/
namespace FrontierResearch.Defer
open T
set_option autoImplicit false
variable {A B : Type} {s : A → Option B}

abbrev Path := List Bool
inductive Hit : {A : Type} → T A → Path → T A → Prop where
  | root {A : Type} (m : T (Option A)) (n : T A) :
      Hit (app (lam m) n) [] (sub (plug n) m)
  | left {A : Type} {m n : T A} {r : Path} (t : T A) :
      Hit m r n → Hit (app m t) (false::r) (app n t)
  | right {A : Type} {m n : T A} {r : Path} (t : T A) :
      Hit m r n → Hit (app t m) (true::r) (app t n)
  | under {A : Type} {m n : T (Option A)} {r : Path} :
      Hit m r n → Hit (lam m) (false::r) (lam n)
variable {m n : T A} {p : Path}
theorem Hit.par (h : Hit m p n) : Par m n := by
  induction h with
  | root => exact .root (.refl _) (.refl _)
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih
  | under _ ih => exact .lam ih

theorem Hit.ins (h : Hit m p n) (f : A → T B) :
    Hit (sub f m) p (sub f n) := by
  induction h generalizing B with
  | root => rw [contractSub]; exact .root _ _
  | left _ _ ih => exact .left _ (ih _)
  | right _ _ ih => exact .right _ (ih _)
  | under _ ih => exact .under (ih _)

theorem Hit.back (u : T A) {r : A → B} {v : T B} (h : Hit (ren r u) p v) :
    ∃ t, Hit u p t ∧ v = ren r t := by
  induction u generalizing B p with
  | var => cases h
  | lam _ ih =>
    cases h with
    | under a =>
      obtain ⟨_,q,rfl⟩ := ih a
      exact ⟨_, .under q, rfl⟩
  | app a b l j =>
    rw [ren] at h
    generalize e : ren r a = z at h
    cases h with
    | left _ h =>
      rw [←e] at h
      obtain ⟨_,q,rfl⟩ := l h
      exact ⟨_, .left _ q, rfl⟩
    | right _ h =>
      obtain ⟨_,q,rfl⟩ := j h
      rw [←e]
      exact ⟨_, .right _ q, rfl⟩
    | root _ _ =>
      cases a with
      | var | app => contradiction
      | lam a =>
        rw [ren] at e
        cases e
        exact ⟨_,.root _ _,(contractRen _ _ _).symm⟩

def upHole (s : A → Option B) : Option A → Option (Option B)
  | none => some none
  | some a => (s a).map some

def holes : {A B : Type} → (A → Option B) → T A → Nat
  | _,_,s,var x => if (s x).isSome then 0 else 1
  | _,_,s,app u v => holes s u + holes s v
  | _,_,s,lam u => holes (upHole s) u

inductive At : {A B : Type} → (A → Option B) → T A → Path → Prop where
  | here {A B : Type} {s : A → Option B} {a : A} : s a = none → At s (var a) []
  | left {A B : Type} {s : A → Option B} {u : T A} {r : Path} (v : T A) :
      At s u r → At s (app u v) (false::r)
  | right {A B : Type} {s : A → Option B} {u : T A} {r : Path} (v : T A) :
      At s u r → At s (app v u) (true::r)
  | under {A B : Type} {s : A → Option B} {u : T (Option A)} {r : Path} :
      At (upHole s) u r → At s (lam u) (false::r)

theorem At.pos (h : At s m p) : 0 < holes s m := by
  induction h with
  | here e => simp [holes,e]
  | under _ ih => exact ih
  | left _ _ ih | right _ _ ih => rw [holes];omega

def fill (s : A → Option B) (X : T Empty) (i : A) : T B :=
  match s i with
  | none => ren Empty.elim X
  | some b => var b

theorem fillUp (s : A → Option B) (X : T Empty) :
    up (fill s X) = fill (upHole s) X := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [up,fill,upHole]
    cases s i with
    | some => rfl
    | none =>
      simp only [Option.map_none,renRen]
      congr 1
      funext a
      cases a

variable {X Y : T Empty}
theorem absent (h : holes s m = 0) : sub (fill s X) m = sub (fill s Y) m := by
  induction m generalizing B with
  | var i =>
    cases e : s i with
    | none => simp [holes,e] at h
    | some a => simp [sub,fill,e]
  | lam _ ih =>
    simp only [sub,fillUp]; rw [ih h]
  | app _ _ l r =>
    rw [holes] at h
    obtain ⟨hl,hr⟩ := Nat.add_eq_zero_iff.mp h
    rw [sub,sub,l hl,r hr]

def NoLam (X : T Empty) := ∀ b, X ≠ lam b
theorem no_lift {d : T (Option B)} (h : NoLam X) (s : A → Option B) (i : A) :
    fill s X i ≠ lam d := by
  intro e
  cases v : s i with
  | some a => simp [v,fill] at e
  | none =>
    simp [v,fill] at e
    cases X with
    | var a => cases a
    | lam a => exact h _ rfl
    | app => cases e

theorem split (x : NoLam X) (a : T A) (single : holes s a ≤ 1) {u : T B}
    (h : Hit (sub (fill s X) a) p u) :
    (∃ b, Hit a p b ∧ u = sub (fill s X) b) ∨
    (∃ q r Y, p = q ++ r ∧ At s a q ∧ Hit X r Y ∧ u = sub (fill s Y) a) := by
  induction a generalizing B p with
  | var i =>
    cases e : s i with
    | some b =>
      simp only [sub,fill,e] at h
      cases h
    | none =>
      simp only [sub,fill,e] at h
      obtain ⟨Y,k,d⟩ := Hit.back X h
      exact .inr ⟨[],_,Y,rfl,.here e,k,by simpa only [sub,fill,e]⟩
  | lam a ih =>
    rw [sub,fillUp] at h
    cases h with
    | under h =>
      rcases ih single h with ⟨_,v,rfl⟩|⟨q,r,Y,rfl,v,k,rfl⟩
      · exact .inl ⟨_,.under v,by rw [sub,fillUp]⟩
      · exact .inr ⟨false::q,r,Y,rfl,.under v,k,by rw [sub,fillUp]⟩
  | app a b l j =>
    rw [holes] at single
    rw [sub] at h
    generalize e : sub (fill s X) a = z at h
    cases h with
    | root _ _ =>
      cases a with
      | var i => exact (no_lift x s i e).elim
      | app => contradiction
      | lam a =>
        rw [sub] at e
        cases e
        exact .inl ⟨_,.root _ _,(contractSub _ _ _).symm⟩
    | left _ h =>
      rw [←e] at h
      rcases l (by omega : holes s a ≤ 1) h with ⟨_,v,rfl⟩|⟨q,r,Y,rfl,v,k,rfl⟩
      · exact .inl ⟨_,.left _ v,rfl⟩
      · have hb : holes s b = 0 := by have := v.pos; omega
        exact .inr ⟨false::q,r,Y,rfl,.left _ v,k,by rw [sub,absent (X:=X) (Y:=Y) hb]⟩
    | right _ h =>
      rw [←e]
      rcases j (by omega : holes s b ≤ 1) h with ⟨_,v,rfl⟩|⟨q,r,Y,rfl,v,k,rfl⟩
      · exact .inl ⟨_,.right _ v,rfl⟩
      · have ha : holes s a = 0 := by have := v.pos; omega
        exact .inr ⟨true::q,r,Y,rfl,.right _ v,k,by rw [sub,absent (X:=X) (Y:=Y) ha]⟩

theorem Hit.renamed (h : Hit m p n) (r : A → B) : Hit (ren r m) p (ren r n) := by
  induction h generalizing B with
  | root => rw [contractRen];exact .root _ _
  | left _ _ ih => exact .left _ (ih _)
  | right _ _ ih => exact .right _ (ih _)
  | under _ ih => exact .under (ih _)

theorem hole_ex (full : holes s m = 1) : ∃ q, At s m q := by
  induction m generalizing B with
  | var i =>
    cases e : s i with
    | none => exact ⟨_,.here e⟩
    | some => simp [holes,e] at full
  | lam _ ih =>
    obtain ⟨q,v⟩ := ih full
    exact ⟨_,.under v⟩
  | app a b l j =>
    rw [holes] at full
    by_cases h : holes s a = 1
    · obtain ⟨q,v⟩ := l h
      exact ⟨_,.left _ v⟩
    · obtain ⟨q,v⟩ := j (by omega : holes s b = 1)
      exact ⟨_,.right _ v⟩

theorem At.replay {r : Path} (a : At s m p) (e : holes s m = 1)
    (h : Hit X r Y) :
    Hit (sub (fill s X) m) (p++r) (sub (fill s Y) m) := by
  induction a with
  | here d => simp only [sub,fill,d,List.nil_append]; exact h.renamed _
  | under _ ih =>
    rw [sub,sub,fillUp,fillUp]
    exact .under (ih e)
  | @left A B s u q v a ih =>
    have := a.pos
    rw [holes] at e
    rw [sub,sub,absent (X:=X) (Y:=Y) (by omega : holes s v = 0)]
    exact .left _ (ih (by omega))
  | @right A B s u q v a ih =>
    have := a.pos
    rw [holes] at e
    rw [sub,sub,absent (X:=X) (Y:=Y) (by omega : holes s v = 0)]
    exact .right _ (ih (by omega))

inductive Walk : T A → List Path → T A → Prop where
  | nil (m : T A) : Walk m [] m
  | cons {s t u : T A} {r : Path} {rs : List Path} :
      Hit s r t → Walk t rs u → Walk s (r::rs) u

variable {ps qs rs : List Path}
theorem Walk.red (h : Walk m ps n) : Red m n := by
  induction h with
  | nil => exact .refl
  | cons h _ ih => exact .step h.par ih

theorem Walk.ins (h : Walk m ps n) (f : A → T B) :
    Walk (sub f m) ps (sub f n) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (h.ins f) ih

theorem At.again (a : At s m p) (e : holes s m = 1) (h : Walk X ps Y) :
    Walk (sub (fill s X) m) (ps.map (p++·)) (sub (fill s Y) m) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (a.replay e h) ih

-- Record every original step and the actual hole address before each inner step.
inductive Weave (s : A → Option B) :
    T A → List Path → List Path → List Path → Prop where
  | nil (a : T A) : Weave s a [] [] []
  | ext {a b : T A} {p : Path} {ps qs rs : List Path} :
      Hit a p b → Weave s b ps qs rs → Weave s a (p::ps) (p::qs) rs
  | int {a : T A} {p r : Path} {ps qs rs : List Path} :
      At s a p → Weave s a ps qs rs → Weave s a ((p++r)::ps) qs (r::rs)

def Linear (s : A → Option B) (a : T A) := ∀ b, Red a b → holes s b = 1
def Zero (X : T Empty) := ∀ Y, Red X Y → NoLam Y

theorem factor {v : T B} (a : T A) (lin : Linear s a) (z : Zero X)
    (h : Walk (sub (fill s X) a) ps v) :
    ∃ b Y qs rs, Weave s a ps qs rs ∧ Walk a qs b ∧ Walk X rs Y ∧
                  v = sub (fill s Y) b := by
  generalize e : sub (fill s X) a = u at h
  induction h generalizing a X with
  | nil => exact ⟨_,_,[],[],.nil _,.nil _,.nil _,e.symm⟩
  | cons t _ ih =>
    rw [←e] at t
    rcases split (z _ .refl) a (by rw [lin a .refl]; exact Nat.le_refl _) t with
      ⟨a',g,d⟩ | ⟨q,r,Y,rfl,g,k,d⟩
    · have l : Linear s a' := fun b h => lin _ (.step g.par h)
      obtain ⟨_,_,_,_,wh,o,i,f⟩ := ih a' l z d.symm
      exact ⟨_,_,_,_,.ext g wh,.cons g o,i,f⟩
    · have l : Zero Y := fun b h => z _ (.step k.par h)
      obtain ⟨_,_,_,_,wh,o,i,f⟩ := ih a lin l d.symm
      exact ⟨_,_,_,_,.int g wh,o,.cons k i,f⟩

theorem postpone {v : T B} (a : T A) (lin : Linear s a) (z : Zero X)
    (h : Walk (sub (fill s X) a) ps v) :
    ∃ b qs rs p, Weave s a ps qs rs ∧ Walk a qs b ∧ At s b p ∧
      Walk (sub (fill s X) a) qs (sub (fill s X) b) ∧
      Walk (sub (fill s X) b) (rs.map (p++·)) v := by
  obtain ⟨b,Y,l,r,w,e,d,rfl⟩ := factor a lin z h
  have n := lin b e.red
  obtain ⟨p,hp⟩ := hole_ex n
  exact ⟨_,_,_,p,w,e,hp,e.ins _,hp.again n d⟩
#print axioms postpone
end FrontierResearch.Defer


```
