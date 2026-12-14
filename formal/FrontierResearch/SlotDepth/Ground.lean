import FrontierResearch.SlotDepth.Erase
import FrontierResearch.ClosedChoices.Orbit

/-! An observation with a common open prefix is a genuine slot
exactly when all its remaining fields admit closed representatives. -/
namespace FrontierResearch.SlotDepth.Ground
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame Erase
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Address (inertVar)
open ClosedChoices.Orbit (cancelArg)
variable {B : Type} {m p a b : T A} {r : T (Option A)} {s t : A → T B}

def Ground (m : T A) :=
  ∃ X Y : Closed, Beta m (enc (closedIn X) (closedIn Y))

theorem move (h : Ground m) (d : Beta p m) : Ground p := by
  obtain ⟨_,_,e⟩ := h
  exact ⟨_,_,d.trans e⟩

theorem closed {X : Closed} : Ground X ↔ Carry.Has X := by
  unfold Ground Carry.Has
  simp only [closedSelf]

theorem fields : Ground (enc a b) ↔ ClosedValue a ∧ ClosedValue b := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨p,q⟩ := Slots.recover h
    exact ⟨⟨_,p⟩,⟨_,q⟩⟩
  rintro ⟨⟨_,p⟩,⟨_,q⟩⟩
  exact ⟨_,_,encCongr p q⟩

theorem layer : Ground (add r) ↔ Ground r := by
  have e (x y : Closed) :
      Beta (enc (closedIn x : T A) (closedIn y)) (add (enc (closedIn y) (closedIn x))) := by
    have k := (Slots.unroll (closedIn x : T A) (closedIn y)).sound
    rw [Slots.wrap,renAsSub,encSub,closedSub,closedSub] at k
    exact k
  constructor
  · rintro ⟨x,y,h⟩
    have d := openBinder (h.trans (e x y))
    have t : Beta (var none ·ₗ r) (var none ·ₗ enc (closedIn y) (closedIn x)) :=
      (openBinder (Beta.refl (m := add r))).symm.trans d
    exact ⟨_,_,cancelArg (inertVar _) t⟩
  rintro ⟨x,y,h⟩
  exact ⟨y,x,(Beta.lam (.app .refl h)).trans (e y x).symm⟩

theorem change (d : Preserves X Y) (h : Change X Y s t) (r : Frame.Prefix m)
    (p : Ground (sub s m)) : Ground (sub t m) := by
  induction r generalizing B with
  | raw =>
    rw [encSub,fields] at p ⊢
    exact ⟨extend d h p.1,extend d h p.2⟩
  | layer _ ih =>
    exact layer.mpr (ih h.bind (layer.mp p))

theorem transfer (d : Preserves X Y) (h : Change X Y s t) (r : Reaches m)
    (p : Ground (sub s m)) : Ground (sub t m) := by
  obtain ⟨_,v,k⟩ := r
  exact move (change d h k (move p (subRed s v).sound.symm)) (subRed t v).sound

theorem fixed (d : Preserves X Y) (x : Fixed F X) (y : Fixed F Y)
    {c : T Unit} (a : Depth.At F c k) (z : Carry.Has (useAt c X)) :
    Carry.Has (useAt c Y) := by
  have f (t : Closed) (h : Fixed F t) :
      Beta (sub (fun _ => t) (useAt c (Injective.it (closedIn F) k (var ())))) (useAt c t) := by
    rw [FiniteSections.Tag.changed,Injective.itSub,closedSub,closedSelf,sub]
    exact FiniteSections.Tag.cong c (fixedIter h k)
  have m : Change X Y (fun _ : Unit => X) (fun _ => Y) :=
    fun _ => .inl ⟨(closedSelf _).symm,(closedSelf _).symm⟩
  exact closed.mp (move (transfer d m a (move (closed.mpr z) (f _ x))) (f _ y).symm)

end FrontierResearch.SlotDepth.Ground
