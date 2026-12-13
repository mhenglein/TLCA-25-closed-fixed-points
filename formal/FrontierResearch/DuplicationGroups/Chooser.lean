import FrontierResearch.DuplicationGroups.Across

/-! The enumeration has a larger range on arbitrary closed arguments
    than on its numbered entries. Curry's combinator forces the open
    call either to visit the index or to ignore it on every input. -/
namespace FrontierResearch.DuplicationGroups.Chooser
open T BohmView BohmSeed Bohm Choices
open FrontierResearch.Canonical (data outer)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {f : A} {m n : T A} {p q : T Bool} {W C : Closed}

def half (f : A) : T A := lam (var (some f) ·ₗ (var none ·ₗ var none))
def loop (f : A) := half f ·ₗ half f
def curry : Closed := lam (loop none)
def chain (f : A) : Nat → T A
  | 0 => loop f
  | i+1 => var f ·ₗ chain f i

theorem applied (f : A) : Beta (closedIn curry ·ₗ var f) (loop f) := Beta.root

theorem law : Fpc curry := by
  have d : Beta (call curry) (loop none) := .root
  exact d.trans (Beta.root.trans (.app .refl d.symm))

theorem rigid (f : A) : Rigid (half f) := Factor.normalRigid rfl

theorem step {i : Nat} (d : Par (chain f i) m) : ∃ j, m = chain f j := by
  induction i generalizing m with
  | zero =>
    cases d with
    | app a b => rw [rigid f a,rigid f b]; exact ⟨0,rfl⟩
    | root a b =>
      cases T.lam.inj (rigid f (.lam a))
      cases rigid f b
      exact ⟨1,rfl⟩
  | succ i ih =>
    cases d with
    | app a b =>
      cases a
      obtain ⟨k,rfl⟩ := ih b
      exact ⟨k+1,rfl⟩

theorem shape (r : Red (loop f) m) : ∃ j, m = chain f j := by
  have h : ∀ {x y : T A}, Red x y → ∀ i, x = chain f i → ∃ j, y = chain f j := by
    intro x y a
    induction a with
    | refl => exact fun i e => ⟨i,e⟩
    | step u _ ih =>
      rintro i rfl
      obtain ⟨j,e⟩ := step u
      exact ih j e
  exact h r 0 rfl

theorem chainApp (f : A) (j : Nat) : ∃ a b, chain f j = a ·ₗ b ∧ b ≠ var f := by
  cases j with
  | zero => exact ⟨_,_,rfl,by intro e; cases e⟩
  | succ j => exact ⟨_,_,rfl,by cases j <;> intro e <;> cases e⟩

theorem other (f : A) (i : Nat) : ¬ Red (Stages.Y ·ₗ var f) (chain f i) := by
  intro h
  have stop {s : T A} (a : WeakHead.Below (s ·ₗ var f) (chain f i)) : False := by
    obtain ⟨l,u,e,n⟩ := chainApp f i
    rw [e] at a
    cases a with | app _ w => exact n (Rigid.eq (rigidSpine f 0) w)
  rcases Shorten.expose (.left (.root (x := Stages.D))) h with a | h
  · exact stop a
  rcases Shorten.expose .root h with a | h
  · exact stop a
  change Red (var f ·ₗ (Stages.Y ·ₗ var f)) (chain f i) at h
  obtain ⟨_,p,w⟩ := WeakHead.factor h
  cases p with
  | step e => cases e with | left u => cases u
  | refl =>
    cases i with
    | zero => cases w with | app l _ => cases l
    | succ i =>
      cases w with | app _ r => exact other f i r
termination_by i

theorem distinct (f : A) : ¬ Beta (closedIn Stages.Y ·ₗ var f) (loop f) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨j,rfl⟩ := shape r
  exact other f j l

def Hits (C W : Closed) (p : T Bool) := ∃ t : Closed, Beta (sub (fill t C) p) W

theorem back (e : Beta p q) (h : Hits C W q) : Hits C W p := by
  obtain ⟨t,a⟩ := h
  exact ⟨_,(Context.applySub e _).trans a⟩

theorem hit (C W : Closed) (h : Head false p) : Hits C W p := by
  induction h generalizing W with
  | var => exact ⟨W,.refl⟩
  | app _ ih =>
    obtain ⟨t,b⟩ := ih (const W)
    exact ⟨t,(Beta.app b .refl).trans (constApply _ _)⟩

theorem wrap (d : Fixed C W) (h : Hits C W p) : Hits C W (var true ·ₗ p) := by
  obtain ⟨t,b⟩ := h
  exact ⟨t,(Beta.app .refl b).trans d⟩

/-- In the last case the hidden head is the right occurrence of z in
    z z. Apply the other half once to expose the hidden head. -/
theorem exposeHalf (d : Fixed C W) (l : Mask false p (half true))
    (r : Mask false q (half true)) : p = half true ∨ Hits C W (p ·ₗ q) := by
  cases l with
  | hide k => exact .inr (hit _ _ (.app k))
  | lam b =>
    have key {u : T (Option Bool)} (g : Head (some false) u) :
        Head false (sub (plug q) u) := g.subst _ rfl
    cases b with
    | hide k => exact .inr (back Beta.root (hit _ _ (key k)))
    | app a k =>
      cases a with
      | hide h => exact .inr (back Beta.root (hit _ _ (key (.app h))))
      | var =>
        have under {u : T (Option Bool)} (g : Head (some false) u) :=
          wrap d (hit C W (key g))
        cases k with
        | hide t => exact .inr (back Beta.root (under t))
        | app e v =>
          cases e with
          | hide t => exact .inr (back Beta.root (under (.app t)))
          | var =>
            cases v with
            | var => exact .inl rfl
            | hide t =>
              right
              apply back Beta.root
              apply wrap d
              change Hits C W (q ·ₗ sub (plug q) _)
              have force {s v : T Bool} (g : Head false v) (j : Mask false s (half true)) :
                  Hits C W (s ·ₗ v) := by
                cases j with
                | hide z => exact hit _ _ (.app z)
                | lam body =>
                  apply back Beta.root
                  have b : Mask false (sub (plug v) _) (var true ·ₗ (var false ·ₗ var false)) :=
                    body.subst (s := plug v) (t := plug (var false)) rfl
                      (by rintro (_|x); exact .hide g; exact .var)
                  generalize sub (plug v) _ = u at b ⊢
                  cases b with
                  | hide z => exact hit _ _ z
                  | app a k =>
                    cases a with
                    | hide z => exact hit _ _ (.app z)
                    | var =>
                      apply wrap d
                      cases k with
                      | hide z => exact hit _ _ z
                      | app u _ =>
                        cases u with
                        | hide z => exact hit _ _ (.app z)
                        | var => exact hit _ _ (.app .var)
              exact force (key t) r

theorem openChain (d : Fixed C W) (i : Nat) (h : Mask false p (chain true i)) :
    p = chain true i ∨ Hits C W p := by
  induction i generalizing p with
  | zero =>
    cases h with
    | hide k => exact .inr (hit _ _ k)
    | @app _ _ u v _ _ l r =>
      rcases exposeHalf d l r with rfl | g
      · rcases exposeHalf d r r with e | g
        · rw [e]; exact .inl rfl
        · exact .inr (back Beta.root (wrap d g))
      · exact .inr g
  | succ i ih =>
    cases h with
    | hide k => exact .inr (hit _ _ k)
    | app l r =>
      cases l with
      | hide k => exact .inr (hit _ _ (.app k))
      | var =>
        rcases ih r with rfl | g
        · exact .inl rfl
        · exact .inr (wrap d g)

theorem word (m : Choices.Menu) {Y : Closed} (d : Fpc Y) :
    ∃ t, Beta (m.pick ·ₗ t) Y := by
  obtain ⟨k,a⟩ := m.covers Y d
  exact ⟨_,a⟩

theorem reaches (m : Choices.Menu) (d : Fixed C W) :
    ∃ t, Beta (m.pick ·ₗ t ·ₗ C) W := by
  let u : T Bool := closedIn m.pick ·ₗ var false ·ₗ var true
  obtain ⟨t,h⟩ := word m law
  have a : Mask false u (closedIn m.pick ·ₗ closedIn t ·ₗ var true) :=
    .app (.app (Mask.id _ _) (.hide .var)) .var
  have e : Beta (closedIn m.pick ·ₗ closedIn t ·ₗ var true) (loop true) :=
    (Beta.app (Factor.weaken h Empty.elim) .refl).trans (applied _)
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨i,rfl⟩ := shape r
  obtain ⟨p,b,q⟩ := a.pullRed l
  rcases openChain d i q with rfl | k
  · obtain ⟨v,z⟩ := word m turing
    let s : Bool → T Bool := fill (closedIn v) (var true)
    have same (j) : sub s (chain true j) = chain true j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [chain,sub,ih]; rfl
    have g := Probes.subRed s b
    rw [same] at g
    simp only [u,sub,closedSub,s,fill] at g
    have j : Beta (chain true i) (loop true) := l.sound.symm.trans e
    exact (distinct true ((Beta.app (Factor.weaken z.symm Empty.elim) .refl).trans
      (g.sound.trans j))).elim
  · obtain ⟨v,p⟩ := back b.sound k
    simp only [u,sub,closedSub,closedSelf,fill] at p
    exact ⟨_,p⟩

/-- The argument of E may be any closed term. -/
theorem range (m : Choices.Menu) (d : Fixed (outer (data m)) W) :
    ∃ t, Beta ((data m).e ·ₗ t) W := by
  obtain ⟨t,e⟩ := reaches m d
  exact ⟨_,(FrontierResearch.Canonical.run m.pick m.step _ _ t).red.sound.trans e⟩

end FrontierResearch.DuplicationGroups.Chooser
