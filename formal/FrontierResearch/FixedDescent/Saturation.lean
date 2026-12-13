import FrontierResearch.FixedDescent.CanonicalSeeds

/-! The actual C022 function carries every canonical seed eventually in
    every fixed class, even though its canonical choices all coincide. -/
namespace FrontierResearch.FixedDescent.Saturation
open T Factor BohmSeed Bohm Recurrence Generator Stages
open Canonical (outer inner box data)
open CanonicalSeeds (e choice)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {X Y D : Closed} {i k : Nat} {c : Stages.Data}
variable {m : Choices.Menu}

/-- Renaming two free variables to one does not create a closed seed.
    Only variables in the range of g need unique preimages under f. -/
theorem reflectRen {a : T A} {b : T B} {f : A → C} {g : B → C}
    (r : B → A) (h : ∀ u v, f u = g v → u = r v) (d : ren f a = ren g b) :
    a = ren r b := by
  induction a generalizing B C with
  | var x =>
    cases b with
    | var y => exact congrArg var (h _ _ (T.var.inj d))
    | app | lam => contradiction
  | app _ _ ih jh =>
    cases b with
    | app l q =>
      obtain ⟨u,v⟩ := app.inj d
      rw [ren,ih r h u,jh r h v]
    | var | lam => contradiction
  | lam _ ih =>
    cases b with
    | lam b =>
      rw [ren]
      apply congrArg lam
      apply ih _ _ (lam.inj d)
      intro u v k
      cases u <;> cases v <;> first | rfl | contradiction | exact congrArg some (h _ _ (Option.some.inj k))
    | var | app => contradiction

theorem preserveLacks {a : T A} (h : Lacks e i a) (f : A → B) :
    Lacks e i (ren f a) := by
  induction a generalizing B with
  | var => trivial
  | lam _ ih => exact ih h _
  | app l r ih jh =>
    refine ⟨fun d => h.1 ?_,ih h.2.1 _,jh h.2.2 _⟩
    have p := reflectRen (a := app l r) (f := f) (Empty.elim : Empty → _)
      (fun _ x => nomatch x) (d.trans (seedRen e i (Empty.elim : Empty → B)).symm)
    rwa [seedRen] at p

theorem reflectLacks {a : T A} {f : A → B} (h : Lacks e i (ren f a)) :
    Lacks e i a := by
  induction a generalizing B with
  | var => trivial
  | lam _ ih => exact ih h
  | app l r ih jh =>
    refine ⟨fun d => h.1 ?_,ih h.2.1,jh h.2.2⟩
    change ren f (app l r) = _
    rw [d,seedRen]

def Retains (i : Nat) (X : Closed) := ∀ Y, Red X Y → ¬ Lacks e i Y

def InStage (c : Stages.Data) (i : Nat) (X : Closed) (Z : Body) :=
  ∀ {k M R}, M = X ∨ Payload.Has c X k R → Red (stage c k M R) Z → ¬ Lacks e i Z

def InTail (c : Stages.Data) (i : Nat) (X : Closed) (Z : Body) :=
  ∀ {k R}, Payload.Has c X k R → Red R Z → ¬ Lacks e i Z

/-- Follow just the selected payload. It may be listed. The induction
    decreases on the actual endpoint, including at the pending binder. -/
theorem retain (c : Stages.Data) (h : Retains i X) (Z : Body) :
    InStage c i X Z ∧ InTail c i X Z := by
  have ih : ∀ z, nodes z < nodes Z → InStage c i X z ∧ InTail c i X z := by
    intro z lt
    exact retain c h z
  constructor
  · intro k M R p r miss
    obtain ⟨_,_,v,t,b,rfl,l,u⟩ := stageCases r
    rcases Payload.onLeft b p with eq | q
    · subst X
      cases l with
      | @visible f n d =>
        exact h _ d (reflectLacks (f := some) miss.2.1.2.2.2.2)
      | @pending b d =>
        have lt : nodes (ren closeName b) < nodes (lam b ·ₗ t) := by
          rw [nodesRen,nodes,nodes]; omega
        exact (ih _ lt).1 (.inr .first) d (preserveLacks (a := b) miss.2.1 closeName)
    · exact (ih t (by rw [nodes]; omega)).2 q u miss.2.2
  · intro k R p r miss
    cases p with
    | first =>
      obtain ⟨v,t,rfl,l,_⟩ := nonempty r
      exact (ih v (by rw [nodes]; omega)).1 (.inl rfl) l miss.2.1
    | later u =>
      obtain ⟨v,t,rfl,_,d⟩ := nonempty r
      exact (ih t (by rw [nodes]; omega)).2 u d miss.2.2
termination_by nodes Z

/-- C022 has two different escape points. Hence identity varies on
    every depth. Every listed generator has the same output. -/
theorem front (m : Choices.Menu) (i : Nat) :
    ∃ D, Red (entry (data m) 0) D ∧ Retains i D := by
  have many : ¬ Unique (outer (data m)) := by
    rintro ⟨Z,_,u⟩
    have b := (u _ (Canonical.escapeFixed (data m) 0)).trans
      (u _ (Canonical.escapeFixed (data m) 1)).symm
    exact Nat.zero_ne_one (Canonical.distinct m _ _ b)
  have d := (identFixed _).trans (Canonical.same m (CanonicalSeeds.isFpc i))
  have need := CanonicalSeeds.required (FiniteIterates.identityVaries many) d
  apply Classical.byContradiction
  intro a
  apply need
  intro D r
  apply Classical.byContradiction
  intro h
  exact a ⟨D,r,fun W w t => h ⟨W,w,t⟩⟩

/-- A single complete block introduces entry zero. Advance that entry
    before invoking confluence with the arbitrary fixed representative. -/
theorem unavoidable (h : Fixed (outer (data m)) X) (i : Nat) :
    ¬ Avoids e i X := by
  let c := data m
  let r := item c 1 X ·ₗ gAt c 0
  obtain ⟨D,l,w⟩ := front m i
  have one : Red (inner c X) (lam (stage c 0 D r)) := by
    rw [inner,outBody]
    apply Red.lam
    apply (Links.advance c 0 X).trans
    exact .app (.app .refl (.app .refl (renameRed l some))) .refl
  have eq : Beta X (pack (lam (stage c 0 D r))) :=
    h.symm.trans ((Canonical.expose c X).par.sound.trans (packCongr one.sound))
  obtain ⟨Q,u,v⟩ := churchRosser.mp eq
  intro a
  obtain ⟨Z,t,miss⟩ := a Q u
  obtain ⟨B,b,rfl⟩ := packRed _ (v.trans t)
  obtain ⟨p,rfl,k⟩ := Shorten.binder b
  have y := reflectLacks (a := lam p) (f := some) miss.2.2
  exact (retain c w p).1 (.inl rfl) k y

/-- Every closed representative of every fixed class of the actual
    canonical-collapse example. No restriction to generated points. -/
theorem allFixed (h : Fixed (outer (data m)) X) :
    Universal X ∧ ¬ Recurrent X := by
  constructor
  · intro D
    apply Classical.byContradiction
    intro miss
    apply unavoidable h 0
    intro Z r
    exact ⟨Z,.refl,lacksFromMissing (CanonicalSeeds.fromSeed 0 D)
      (fun t => miss (generatesBack r t))⟩
  · intro a
    exact unavoidable h (nodes X) (recurrentAvoids _ a (Nat.le_refl _))

/-- All three properties hold for the same closed function. -/
theorem exampleExists :
    ∃ C Y : Closed, Choices.Fpc Y ∧
      (∀ Z, Choices.Fpc Z → Beta (Z ·ₗ C) (Y ·ₗ C)) ∧
      (∀ X, Fixed C X → Universal X ∧ ¬ Recurrent X ∧ ∀ i, ¬ Avoids e i X) ∧
      ∃ u : Nat → Closed, (∀ i, Fixed C (u i)) ∧
        (∀ i j, Beta (u i) (u j) → i = j) ∧
        ∀ i Z, Choices.Fpc Z → ¬ Beta (u i) (Z ·ₗ C) := by
  obtain ⟨m⟩ := Choices.enumerate
  refine ⟨outer (data m),Stages.Y,Choices.turing,?_,?_,Canonical.escape (data m),
    Canonical.escapeFixed _,Canonical.distinct m,fun i _ h => Canonical.outside m i h⟩
  · exact fun _ h => (Canonical.same m h).trans (Canonical.same m Choices.turing).symm
  · exact fun _ h => ⟨(allFixed h).1,(allFixed h).2,unavoidable h⟩

end FrontierResearch.FixedDescent.Saturation
