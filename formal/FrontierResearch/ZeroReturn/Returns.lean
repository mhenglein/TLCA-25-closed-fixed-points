import FrontierResearch.ZeroReturn.Probes

/-! Recover the full laws on arbitrary closed inputs by precomposition.
    It is enough that a finite list covers one direction of each test cycle. -/
namespace FrontierResearch.ZeroReturn.Returns
open T Factor Slots SwapLabels Projection _root_.FrontierResearch.ZeroReturn.Probes
open OpenLabels.Wait (Zero)
open Search (Avoid)
local infixl:70 " ·ₗ " => T.app
variable {n : Nat} {C x : Closed} {t : Trial} {l : List Trial}
variable {B : Closed → Prop}

def turn (t : Trial) : Trial := ⟨t.C,compose t.U L,compose t.V L⟩

theorem turnIff (t : Trial) (x : Closed) : Good (turn t) x ↔ Good t (L ·ₗ x) := by
  constructor
  · rintro ⟨a,b,p,q⟩
    exact ⟨a,b,(comp _ _ _).symm.trans p,(comp _ _ _).symm.trans q⟩
  · rintro ⟨a,b,p,q⟩
    exact ⟨a,b,(comp _ _ _).trans p,(comp _ _ _).trans q⟩

theorem allTurn (t : Trial) : AllSlots (turn t) ↔ AllSlots t :=
  ⟨fun h a b => change (swap _ _) ((turnIff _ _).mp (h b a)),
   fun h a b => (turnIff _ _).mpr (change (swap _ _).symm (h b a))⟩

def Pass (t : Trial) (x : Closed) := Good t (probe x) ∨ Good t (L ·ₗ probe x)

theorem failBoth (m : ¬ AllSlots t) : Avoid (Pass t) :=
  Search.weakenTest (Search.union (missTest m) (missTest (fun h => m ((allTurn t).mp h))))
    (fun _ p => p.imp_right (turnIff _ _).mpr)

/-- The extra predicate B may depend on the whole list. -/
theorem common (ad : Avoid B) (m : ∀ t ∈ l, ¬ AllSlots t) :
    ∃ x, OpenLabels.Wait.Zero x ∧ ¬ B x ∧ ∀ t ∈ l, ¬ Pass t x := by
  have a := Search.finite (ι := Trial) (Tst := Pass) l (fun t k => failBoth (m t k))
  obtain ⟨x,z,h⟩ := Search.zeroMiss (Search.union ad a)
  exact ⟨x,z,fun p => h (.inl p),fun t k p => h (.inr ⟨t,k,p⟩)⟩

def OnTests (l : List Trial) (B : Closed → Prop) :=
  ∀ x, OpenLabels.Wait.Zero x → ¬ B x → ∃ t ∈ l, Pass t x

theorem covering (ad : Avoid B) :
    OnTests l B ↔ ∃ t ∈ l, AllSlots t := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨x,z,p,q⟩ := common (l := l) ad (fun t k e => n ⟨t,k,e⟩)
    obtain ⟨t,k,e⟩ := h x z p
    exact q t k e
  · rintro ⟨t,k,e⟩ x _ _
    exact ⟨t,k,.inl (e _ _)⟩

def Already (l : List Trial) (x : Closed) := ∃ t ∈ l, Data t.C x

theorem exclude (r : ∀ t ∈ l, Realizes (n+1) t.C) : Avoid (Already l) :=
  Search.finite (ι := Trial) (Tst := fun t => Data t.C) l (fun t k => outside (r t k))

theorem eitherWay (r : ∀ t ∈ l, Realizes (n+1) t.C) :
    OnTests l (Already l) ↔ ∃ t ∈ l, AllSlots t :=
  covering (exclude r)

def pack (t : Trial) := assemble t.U t.V

theorem both (r : Realizes n t.C) (f : First t) (s : AllSlots t) (a b : Closed) :
    Beta (t.U ·ₗ out t.C a b) (label t.C a b) ∧
    Beta (t.V ·ₗ out t.C a b) (label t.C b a) := by
  obtain ⟨u,v,h,k⟩ := s (label t.C a b) (label t.C b a)
  exact ⟨f a b,k.trans (SwapLabels.reverse r (h.symm.trans (f a b)))⟩

theorem fixes (r : Realizes n t.C) (f : First t) (s : AllSlots t) (a b : Closed) :
    Beta (pack t ·ₗ out t.C a b) (out t.C a b) := by
  obtain ⟨p,q⟩ := both r f s a b
  exact (assembleApply _ _ _).trans (encCongr p q)

def pre (t : Trial) : Trial := ⟨t.C,compose t.U (pack t),compose t.V (pack t)⟩

/-- Both new maps are defined on the original X, including non-slot inputs. -/
theorem global (r : Realizes n t.C) (f : First t) (s : AllSlots t) :
    Laws t.C (pre t).U (pre t).V := by
  constructor
  · intro X
    have g : Good t (pack t ·ₗ X) := change (assembleApply _ _ _).symm (s _ _)
    obtain ⟨a,b,h,k⟩ := g
    exact ⟨a,b,(comp _ _ _).trans h,(comp _ _ _).trans k⟩
  · intro a b
    exact (comp _ _ _).trans ((Beta.app .refl (fixes r f s a b)).trans (f a b))

theorem existsIff (r : Realizes (n+1) C) :
    (∃ U V, Laws C U V) ↔
    ∃ U V, First ⟨C,U,V⟩ ∧ ∀ x, OpenLabels.Wait.Zero x → ¬ Data C x → Pass ⟨C,U,V⟩ x := by
  constructor
  · rintro ⟨U,V,h⟩
    exact ⟨U,V,h.2,fun _ _ _ => .inl (h.1 _)⟩
  · rintro ⟨U,V,f,h⟩
    let t : Trial := ⟨C,U,V⟩
    have k : OnTests [t] (Data C) := fun x z g => ⟨t,by simp,h x z g⟩
    obtain ⟨j,m,s⟩ := (covering (outside r)).mp k
    have e : j = t := List.mem_singleton.mp m
    subst j
    exact ⟨_,_,global (t := t) r f s⟩

theorem select (r : ∀ t ∈ l, Realizes (n+1) t.C) (f : ∀ t ∈ l, First t)
    (h : OnTests l (Already l)) :
    ∃ t ∈ l, Laws t.C (pre t).U (pre t).V ∧ Retracts t.C (pack (pre t)) ∧
      Exactly (Fixed (after (pack (pre t)))) (n+2) ∧
      ∀ x : Closed, Beta (after (pack (pre t)) ·ₗ (after (pack (pre t)) ·ₗ
        (after (pack (pre t)) ·ₗ x))) (after (pack (pre t)) ·ₗ x) := by
  obtain ⟨t,k,s⟩ := (eitherWay r).mp h
  have g := global (r t k) (f t k) s
  have u := sufficient (r t k) g
  exact ⟨t,k,g,u,unrestricted (r t k) u,cube u⟩

end FrontierResearch.ZeroReturn.Returns
