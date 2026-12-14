import FrontierResearch.FixedTraces.Sync
import FrontierResearch.Canonical

/-! A productivity witness may use a substitution for the open parameters.
    An open binder reduct after installing the operation prevents the raw
    head computation from demanding any such parameter. -/
namespace FrontierResearch.FixedTraces.Demand
open T Stages WeakHead Choices Bohm Probes Put UniformViews.Spine
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {f : A} {c d p q : Body} {X : Closed}

def Live (m : Body) := ∃ S : Body → Prop, S m ∧ ∀ x, S x → ∃ y, S y ∧ Beta x (fresh ·ₗ y)

theorem Live.ofBeta (h : Live p) (e : Beta p q) : Live q := by
  obtain ⟨S,w,u⟩ := h
  refine ⟨fun t => S t ∨ t = q,.inr rfl,?_⟩
  intro t a
  rcases a with a|rfl
  · obtain ⟨_,k,z⟩ := u _ a
    exact ⟨_,.inl k,z⟩
  · obtain ⟨_,k,z⟩ := u _ w
    exact ⟨_,.inl k,e.symm.trans z⟩

theorem Live.peel (h : Live p) : ∃ q, Path p (fresh ·ₗ q) ∧ Live q := by
  obtain ⟨S,w,u⟩ := h
  obtain ⟨q,k,z⟩ := u _ w
  obtain ⟨_,l,r⟩ := churchRosser.mp z
  obtain ⟨_,t,b⟩ := factor r
  cases t with
  | step a _ => cases a with | left e => cases e
  | refl =>
    cases b with
    | app a b =>
      cases a
      obtain ⟨_,d,v⟩ := factor l
      cases v with
      | app c e =>
        cases c
        exact ⟨_,d,(Live.ofBeta ⟨S,k,u⟩ (b.sound.trans e.sound.symm))⟩

theorem Live.one (h : Beta p (fresh ·ₗ p)) : Live p := by
  refine ⟨fun t => t = p,rfl,?_⟩
  rintro _ rfl
  exact ⟨_,rfl,h⟩

def Ans (c : Body) (m : Body) := sub (plug (lam c)) m
def Test (c : Body) (X : Closed) (f : A) (m : T A) :=
  ∃ s : A → Body, s f = fresh ∧ Live (sub s m) ∧ Beta (Ans c (sub s m)) X

def Back (c : Body) (X : Closed) :=
  ∀ y, Beta (lam c ·ₗ y) X → Beta y X

def ShowsRoot (c : Body) (f : A) (m : T A) :=
  ∃ b, Red (put c f m) (lam b)

theorem inst (s : A → T B) (h : Beta m n) : Beta (sub s m) (sub s n) := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact (subRed s l).sound.trans (subRed s r).sound.symm

theorem Test.red (h : Test c X f m) (e : Red m n) : Test c X f n := by
  obtain ⟨s,a,u,v⟩ := h
  exact ⟨s,a,u.ofBeta (subRed _ e).sound,(subRed _ (subRed s e)).sound.symm.trans v⟩

theorem Test.pre {s : B → T A} {n' : T B} (h : Test c X f (sub s n')) {g : B}
    (a : s g = var f) : Test c X g n' := by
  obtain ⟨t,i,u,v⟩ := h
  rw [subSub] at u v
  refine ⟨fun x => sub t (s x),?_,u,v⟩
  exact (congrArg (sub t) a).trans i

theorem Test.closed (h : Test c X f m) :
    ∃ s : A → Closed, Beta (sub s (put c f m)) X := by
  obtain ⟨t,i,u,v⟩ := h
  let s := fun x => sub (plug (lam c)) (t x)
  have e : (fun x => sub s (Put.set f (closedIn (lam c)) x)) = s := by
    funext x
    by_cases p : x = f
    · subst x
      rw [Put.set,if_pos rfl,closedSub,closedSelf]
      unfold s; rw [i]; rfl
    · rw [Put.set,if_neg p]; rfl
  refine ⟨s,?_⟩
  rw [put,subSub,e]
  unfold Ans at v; rw [subSub] at v; exact v

theorem block (d : ShowsRoot c f m) {x : A} (h : BohmView.Head x m) (e : x ≠ f) : False := by
  obtain ⟨_,r⟩ := d
  have a := h.subst (Put.set f (closedIn (lam c))) (putVar c e)
  cases headRed a r

theorem varHead {x : A} {k : Nat} (h : Stack (var x) k m) : BohmView.Head x m := by
  induction h with
  | nil => exact .var
  | push _ ih => exact .app ih

theorem halt {x : A} (h : BohmView.Head x m) (u : WeakHead.Head m n) : False := by
  induction h generalizing n with
  | var => cases u
  | app a k => cases u with | root => cases a | left l => exact k l

theorem pull {s : A → Body} (a : s f = fresh) (h : Path (sub s m) (fresh ·ₗ q))
    (d : ShowsRoot c f m) : ∃ n, Path m (var f ·ₗ n) ∧ sub s n = q := by
  generalize e : sub s m = u at h
  generalize z : fresh ·ₗ q = v at h
  induction h generalizing m with
  | refl =>
    have k := e.trans z.symm
    cases m with
    | var x =>
      by_cases ne : x = f
      · subst x; rw [sub,a] at k; cases k
      · exact (block d .var ne).elim
    | lam => cases k
    | app l r =>
      have y := (app.inj k).1
      cases l with
      | var x =>
        by_cases ne : x = f
        · subst x; exact ⟨_,.refl,(app.inj k).2⟩
        · exact (block d (.app .var) ne).elim
      | app | lam => cases y
  | step g _ ih =>
    rw [← e] at g
    rcases UniformViews.Expose.pull g with ⟨x,k,t⟩|⟨p,b,r⟩
    · have j := varHead t
      by_cases ne : x = f
      · subst x
        have v := j.subst s a
        exact (halt v g).elim
      · exact (block d j ne).elim
    · obtain ⟨w,k⟩ : ShowsRoot c f p := by
        obtain ⟨_,u⟩ := d
        obtain ⟨_,v,y⟩ := ((subRed _ (.step b.par .refl)).confluent u)
        obtain ⟨_,rfl,_⟩ := Shorten.binder y
        exact ⟨_,v⟩
      obtain ⟨_,j,t⟩ := ih ⟨w,k⟩ r z
      exact ⟨_,.step b j,t⟩

theorem present (back : Back c X) (h : Test c X f m) (d : ShowsRoot c f m) :
    ∃ n, Path m (var f ·ₗ n) ∧ Test c X f n := by
  obtain ⟨s,a,u,v⟩ := h
  obtain ⟨q,l,r⟩ := u.peel
  obtain ⟨n,t,rfl⟩ := pull a l d
  exact ⟨n,t,s,a,r,back _ ((subRed (plug (lam c)) l.red).sound.symm.trans v)⟩

end FrontierResearch.FixedTraces.Demand
