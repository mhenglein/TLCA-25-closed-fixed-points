import FrontierResearch.DuplicationGroups.Distinct

/-! Compare independently compiled programs, each observed at C022.
    A literal change remaining after the other one can be replayed
    starting at any representative of that single-change result. -/
namespace FrontierResearch.DuplicationGroups.Across
open T Factor BohmSeed Bohm Generator AllPoints FiniteIterates Stages
open FixedDescent.Bridge (Change unchanged noChangeNormal abstractSites replay)
open FixedDescent.Live (padded advance simple)
open FrontierResearch.Canonical (outer data)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {a b c : T A} {i j : Nat}
variable {F G P Q R S X Y M N Z : Closed}

theorem commute (ne : (seed (compile F) i : Closed) ≠ seed (compile G) j)
    (u : Change F i X a b) (v : Change G j Y a c) :
    ∃ d, Change G j Y b d ∧ Change F i X c d := by
  induction u with
  | @site A =>
    have same : c = seed (compile F) i := by
      generalize e : (seed (compile F) i : T A) = m at v
      cases v with
      | site =>
        have eq := congrArg (sub (fun _ => ident)) e
        rw [seedSub,seedSub] at eq
        exact (ne eq).elim
      | sym | abs => cases e
      | ap h k =>
        obtain ⟨rfl,rfl⟩ := app.inj e
        rw [←noChangeNormal (halfNormal _ _) h,←noChangeNormal (halfNormal _ _) k]
    cases same
    exact ⟨_,unchanged _ _ _ _,.site⟩
  | sym => cases v; exact ⟨_,.sym _,.sym _⟩
  | abs _ ih =>
    cases v with
    | abs w =>
      obtain ⟨_,l,r⟩ := ih w
      exact ⟨_,.abs l,.abs r⟩
  | ap h k ih jh =>
    cases v with
    | site =>
      cases noChangeNormal (halfNormal _ _) h
      cases noChangeNormal (halfNormal _ _) k
      exact ⟨_,.site,unchanged _ _ _ _⟩
    | ap p q =>
      obtain ⟨_,l,r⟩ := ih p
      obtain ⟨_,s,t⟩ := jh q
      exact ⟨_,.ap l s,.ap r t⟩

theorem changeFrom (d : Change (pad F U) i X M N) (e : Beta M Z) (x : Fixed F X)
    (u : Views.Agree (candidate F i) X) :
    ∃ V, Jump.Many (Exclusion.rule F X i u) Z V ∧ Beta V N := by
  obtain ⟨v,h,g⟩ := abstractSites d (f := Empty.elim) (x := true)
    (s := fill ident (candidate F i)) (t := fill ident X)
    (fun z => nomatch z) (fun z => nomatch z) (closedSelf _).symm (closedSelf _).symm
  obtain ⟨_,a,b⟩ := replay (F := pad F U) (j := i) (padFixed U x) (h.trans e)
  obtain ⟨_,k,w⟩ := b _ .refl
  obtain ⟨_,r⟩ := Exclusion.changed u k
  exact ⟨_,Jump.trans (Jump.beta _ a) (.step r .refl),w.trans g⟩

/-- Any coincidence of projections forces the same *literal* seed. -/
theorem token (m : Choices.Menu)
    (u : Transfer.Maps (outer (data m)) F (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (v : Transfer.Maps (outer (data m)) G (fun a => R ·ₗ a) (fun a => S ·ₗ a))
    (h : Beta (P ·ₗ candidate F i) (R ·ₗ candidate G j)) :
    Width.token F i = Width.token G j := by
  apply Classical.byContradiction
  intro ne
  have d := Escapes.fixed (data m) ident
  have c := (FrontierResearch.Canonical.leftChoice m 0).fixed
  have x := u.up _ d
  have y := v.up _ c
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨_,a,p⟩ := simple (advance (padded F P i) l) x
  obtain ⟨_,b,q⟩ := simple (advance (padded G R j) r) y
  obtain ⟨_,s,t⟩ := commute ne a b
  have w := Exclusion.observe v (fixedCandidate G j) y
  have z := Exclusion.observe u (fixedCandidate F i) x
  obtain ⟨_,f,g⟩ := changeFrom s (p.trans (u.left _ d)) y w
  obtain ⟨_,k,e⟩ := changeFrom t (q.trans (v.left _ c)) x z
  obtain ⟨_,a',b'⟩ := churchRosser.mp (g.trans e.symm)
  exact Bilateral.disjoint m (Distinct.triple w) (Distinct.triple z) ident
    ((Membership.lists _).first 0) (Jump.trans f (Jump.beta _ a')) (Jump.trans k (Jump.beta _ b'))

theorem readToken (h : Width.token F i = Width.token G j) :
    i = j ∧ (dataTerm (compile (pad F U)) : Closed) = dataTerm (compile (pad G U)) := by
  have a := (T.app.inj h).1
  simp only [half,layer,const,emit,ren,tagRen,T.lam.injEq,T.app.injEq,true_and,and_true] at a
  refine ⟨tagInj _ _ a.1,?_⟩
  have k := congrArg (sub (fun _ => ident)) a.2
  simpa only [dataTerm,ren,renFold,sub,up,subFold,Option.map] using k

theorem sameProgram (h : Width.token F i = Width.token G j) : Beta F G := by
  have d (X : Closed) : Beta (dataTerm (compile (pad X U)) ·ₗ J ·ₗ Factor.S ·ₗ K ·ₗ I) X :=
    (decode _).trans ((compileSound _).trans (constApply _ _))
  have k := d F
  rw [(readToken h).2] at k
  exact k.symm.trans (d G)

/-- The normal A043 image cannot project a padded point onto any direct
    padded point of C, even if the two use the very same index. -/
theorem missesDirect (m : Choices.Menu)
    (iso : Transfer.Maps (outer (data m)) G (fun a => P ·ₗ a) (fun a => Q ·ₗ a))
    (nf : normal G = true) (i j : Nat) :
    ¬ Beta (P ·ₗ candidate G i) (candidate (outer (data m)) j) := by
  intro e
  have h := token m iso (Membership.identity _) (e.trans (identFixed _).symm)
  exact Normal.bare (c := data m) nf (sameProgram h).symm

end FrontierResearch.DuplicationGroups.Across
