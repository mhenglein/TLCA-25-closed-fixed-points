import FrontierResearch.FixedTraces.Demand

/-! Uniform exclusion for open productive terms at two implementations.
    Only the open comparison of individual outputs is implementation specific. -/
namespace FrontierResearch.FixedTraces.Descent
open T Recurrence Stages Bohm Choices Demand Put Record Pairing
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {f : A} {c d p q : Body} {m n r : T A} {X : Closed}

def Ground (X : Closed) (m : T A) := ∃ s : A → Closed, Beta (sub s m) X

def Split (c d : Body) (X : Closed) :=
  ∀ {A : Type} {a b z : T A}, Ground X a → Ground X b →
    Red (out c a) z → Red (out d b) z →
    (∃ u, Red a (lam u)) ∧ (∃ v, Red b (lam v)) ∧
    ∃ y, Red a y ∧ Red b y ∧ nodes y < nodes z

theorem after (h : ShowsRoot c f m) (a : Red m n) : ShowsRoot c f n := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,l,r⟩ := (Probes.subRed _ a).confluent v
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact ⟨_,l⟩

/-- This is syntax supplied to the free variable, never an eta rule. -/
def unary (f : A) := lam (var (some f) ·ₗ var none)
noncomputable def wrap (f : A) (m : T A) := sub (Put.set f (unary f)) m
noncomputable def more (m : Body) := wrap none m

theorem moreStep (p : Body) : Beta (more (fresh ·ₗ p)) (fresh ·ₗ more p) := by
  have k : Put.set none (unary (none : Option Empty)) none = unary none := by
    simp [Put.set]
  unfold more wrap
  rw [sub,fresh,sub,k]
  exact .root

theorem moreLive (h : Live p) : Live (more p) := by
  obtain ⟨S,u,v⟩ := h
  refine ⟨fun t => ∃ w, S w ∧ more w = t,⟨_,u,rfl⟩,?_⟩
  rintro _ ⟨w,a,rfl⟩
  obtain ⟨q,j,t⟩ := v _ a
  exact ⟨_,⟨_,j,rfl⟩,(inst _ t).trans (moreStep q)⟩

theorem moreAns (c p : Body) : Beta (Ans c (more p)) (Ans c p) := by
  unfold Ans more wrap
  rw [subSub]
  apply betaSub
  intro x
  cases x with
  | none =>
    simp only [Put.set,ite_true,unary,sub,up,plug,ren]
    have w : Beta (lam (ren some (lam c) ·ₗ var none)) (lam c) := by
      apply Beta.lam
      rw [ren]
      have e : sub (plug (var (none : Option Empty))) (ren (Option.map some) c) = c := by
        rw [subRen]
        have y : (fun x => plug (var (none : Option Empty)) (Option.map some x)) = var := by
          funext u; cases u with
          | none => rfl
          | some v => cases v
        rw [y,subId]
      exact Beta.root.trans (by rw [e]; exact .refl)
    exact w
  | some x => cases x

theorem wrappedTest (h : Test c X f m) : Test c X f (wrap f m) := by
  obtain ⟨s,a,u,v⟩ := h
  classical
  let t := fun x => if x = f then fresh else more (s x)
  have first : t f = fresh := by simp [t]
  have e : sub t (wrap f m) = more (sub s m) := by
    unfold wrap more
    rw [subSub]
    unfold wrap
    rw [subSub]
    congr 1
    funext x
    by_cases j : x = f
    · subst x; rw [a]; simp [Put.set,unary,sub,up,first,fresh,ren]
    · rw [Put.set,if_neg j,sub]
      simp only [t,if_neg j]; rfl
  refine ⟨t,first,?_,?_⟩
  · rw [e]; exact moreLive u
  · rw [e]; exact (moreAns c _).trans v

theorem startAt (b : Shorten.Template) (f : A) (m : T A) :
    Reads (lam b) f (wrap f m) (put (lam b) f m) := by
  apply start
  intro x
  by_cases j : x = f
  · subst x
    rw [Put.set,if_pos rfl,Put.set,if_pos rfl]
    apply Reads.lam
    apply Reads.call
    rw [putVar _ (by simp)]
    have e : arg (var (none : Option A)) =
        (fun x => var (Option.map (Empty.elim : Empty → A) x)) := by
      funext y
      cases y with
      | none => rfl
      | some v => cases v
    rw [out,e,← BohmSeed.renAsSub]
    exact .refl
  · rw [Put.set,if_neg j,Put.set,if_neg j]
    exact .atom j

theorem descend {A : Type} {m n r : T A} {f : A} {i j : Shorten.Template} (bc : Back (lam i) X) (bd : Back (lam j) X)
    (cut : Split (lam i) (lam j) X)
    (a : Test (lam i) X f m) (b : Test (lam j) X f n)
    (e : ShowsRoot (lam i) f m) (t : ShowsRoot (lam j) f n)
    (l : Red (put (lam i) f m) r) (h : Red (put (lam j) f n) r) : False := by
  have lm := startAt i f m
  have rn := startAt j f n
  obtain ⟨_,u,w⟩ := lm.follow l
  obtain ⟨_,v,y⟩ := rn.follow h
  obtain ⟨_,a',g⟩ := present bc ((wrappedTest a).red u)
    (after (by obtain ⟨_,d⟩ := e; exact ⟨_,lm.red.trans d⟩) u)
  obtain ⟨_,b',k⟩ := present bd ((wrappedTest b).red v)
    (after (by obtain ⟨_,d⟩ := t; exact ⟨_,rn.red.trans d⟩) v)
  obtain ⟨D,z,P,Q,R,s,o,x1,x2,sz,f1,f2,rfl,rfl⟩ :=
    Sync.sync (meet w y (Nat.le_refl _)) a' b'
  have r1 := g.pre f1
  have r2 := k.pre f2
  obtain ⟨a1,a2,_,d1,d2,lt⟩ := cut r1.closed r2.closed x1 x2
  exact descend bc bd cut r1 r2 a1 a2 d1 d2
termination_by nodes r
decreasing_by exact Nat.lt_of_lt_of_le lt sz

theorem initial (c p : Body) : put c none p = closedIn (Ans c p) := by
  rw [put,closedIn,closedIn,Ans,renSub]
  congr 1
  funext x
  cases x with
  | none => rw [Put.set,if_pos rfl]; rfl
  | some u => cases u

theorem atRoot (h : Live p) (a : Beta (Ans c p) X) :
    Test c X none p := by
  refine ⟨var,rfl,?_,?_⟩
  · rwa [subId]
  · rwa [subId]

theorem hasRoot (h : Beta (Ans c p) X) (v : ∃ u, Red X (lam u)) : ShowsRoot c none p := by
  obtain ⟨_,d⟩ := v
  obtain ⟨_,l,r⟩ := churchRosser.mp (h.trans d.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  unfold ShowsRoot
  rw [initial]
  exact ⟨_,l.map (f := ren Empty.elim) (fun x => x.rename _)⟩

theorem separate {i j : Shorten.Template} (bc : Back (lam i) X) (bd : Back (lam j) X)
    (cut : Split (lam i) (lam j) X) (v : ∃ u, Red X (lam u))
    (l : Live p) (r : Live q) (a : Beta (Ans (lam i) p) X)
    (h : Beta (Ans (lam j) q) X) : False := by
  obtain ⟨z,s,t⟩ := churchRosser.mp (a.trans h.symm)
  apply descend bc bd cut (atRoot l a) (atRoot r h) (hasRoot a v) (hasRoot h v)
    (r := closedIn z)
  · rw [initial]
    exact s.map (fun x => x.rename _)
  · rw [initial]
    exact t.map (fun x => x.rename _)

end FrontierResearch.FixedTraces.Descent
