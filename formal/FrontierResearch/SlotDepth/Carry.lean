import FrontierResearch.FiniteSections.Tag

/-! Tracking one recursive seed along a slot conversion. Marks may
remain inside either field, with arbitrary generations and multiplicities. -/
namespace FrontierResearch.SlotDepth.Carry
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itSub)
variable {B : Type} {e : Program} {f : A → B} {g : Nat → B}
variable {m n a b : T A} {l : T B} {c : T Unit}

def Has (m : T A) := ∃ a b, Beta m (enc a b)

theorem Has.move (h : Has m) (v : Beta n m) : Has n := by
  obtain ⟨_,_,q⟩ := h
  exact ⟨_,_,v.trans q⟩

theorem Has.subst (h : Has m) (s : A → T B) : Has (sub s m) := by
  obtain ⟨_,_,q⟩ := h
  exact ⟨_,_,instantiate q s⟩

theorem Has.ready (h : Has m) : ∃ t, Red m t ∧ Ready t := by
  obtain ⟨_,_,v⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp v
  obtain ⟨_,_,_,_,s⟩ := (Shape.raw _ _).follow r
  obtain ⟨_,d,k⟩ := s.finish
  exact ⟨_,l.trans d,k⟩

theorem raw (h : Track e i f g (enc a b) l) : Ready l := by
  cases h with
  | ap u _ =>
    cases u with
    | ap v _ =>
      cases v with
      | ap p q =>
        rw [p.unchanged rfl,q.unchanged rfl]
        exact .raw _ _

theorem peel {u : T (Option B)}
    (h : Track e i (Option.map f) (some ∘ g) (ren some m) u) :
    ∃ v, u = ren some v ∧ Track e i f g m v := by
  let s := plug (I : T B)
  have p := h.contract (Track.plain (I : T A))
  rw [cancel] at p
  refine ⟨sub s u,?_,p⟩
  have v := OpenProbe.Cut.compare h var (fun j => ren some (s j)) (fun _ => rfl) (by
    rw [subRen,subRen]; rfl)
  rw [subId,← renSub] at v
  exact v

theorem carry (h : Track e i f g m l) (r : Ready m) : Ready l := by
  induction r generalizing B with
  | raw => exact raw h
  | layer _ ih =>
    cases h with
    | abs p =>
      cases p with
      | ap u v =>
        cases u
        obtain ⟨_,rfl,t⟩ := peel v
        exact .layer (ih t)

def AtPower (F : Closed) (c : T Unit) (k : Nat) :=
  Has (useAt c (it (closedIn F) k (var ())))

theorem cut (h : Has (useAt c (sol F i))) : ∃ k, AtPower F c (k+1) := by
  obtain ⟨_,p,r⟩ := h.ready
  have m : Track (compile F) i Empty.elim id (useAt c (sol F i))
      (useAt c (readSeed F i (var 0))) :=
    trackSub (fun _ => tracked _ _) _
  obtain ⟨_,d,k,q⟩ := m.red p
  have t := q _ (nestChain _ _ (openPack (var ())) (Nat.le_refl k))
  rw [FiniteSections.Tag.changed,readSeedSub,sub,Nat.sub_zero] at t
  have g := (FiniteSections.Tag.cong c (OpenProbe.Cut.power F i k (var ()))).symm.trans t
  exact ⟨k,Has.move (Ready.convert ((carry d r).subst _)) g⟩

theorem usePower (h : AtPower F c k) (z : T A) :
    Has (useAt c (it (closedIn F) k z)) := by
  have t := Has.subst h (fun _ => z)
  rw [FiniteSections.Tag.changed,itSub,closedSub,sub] at t
  exact t

theorem higher {n : Nat} (h : AtPower F c k) (d : k ≤ n) (z : T A) :
    Has (useAt c (it (closedIn F) n z)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [Nat.add_comm,splitIt]
  exact usePower h _

theorem atDeep (h : AtPower F c k) (d : deep F X) : Has (useAt c X) := by
  obtain ⟨t,e⟩ := d k
  have a := usePower h t
  rw [closedSelf] at a
  exact a.move (FiniteSections.Tag.cong c e.symm)

theorem criterion (F : Closed) (c : T Unit) :
    (∃ i, Has (useAt c (sol F i))) ↔ ∃ k, AtPower F c k := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,v⟩ := cut h
    exact ⟨_,v⟩
  rintro ⟨k,h⟩
  exact ⟨0,atDeep h (fun j => ⟨_,fixedIter (solFixed F 0) j⟩)⟩
end FrontierResearch.SlotDepth.Carry
