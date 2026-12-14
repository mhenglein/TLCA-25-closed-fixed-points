import FrontierResearch.FiniteSections.Guard

/-! Arbitrary names for individual occurrences refine the one free tag.
Inside a packet only the tag in the second copy affects the result. -/
namespace FrontierResearch.FiniteSections.Refine
open T Factor BohmSeed Bohm Tag Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open DuplicationGroups.Calls (reflectClosed)
variable {B D : Type} {a : T A} {b : T B} {z : A} {e : Program} {r : B → A}

theorem invApp {p q : T A} (h : ren r b = p ·ₗ q) :
    ∃ l t, b = l ·ₗ t ∧ ren r l = p ∧ ren r t = q := by
  cases b with
  | app _ _ => exact ⟨_,_,rfl,T.app.inj h⟩
  | _ => contradiction

theorem invLam {p : T (Option A)} (h : ren r b = lam p) :
    ∃ m, b = lam m ∧ ren (Option.map r) m = p := by
  cases b with
  | lam _ => exact ⟨_,rfl,T.lam.inj h⟩
  | _ => contradiction

theorem invVar (h : ren r b = var z) :
    ∃ i, b = var i ∧ r i = z := by
  cases b with
  | var _ => exact ⟨_,rfl,T.var.inj h⟩
  | _ => contradiction

theorem spread (e : Program) (z : A) :
    wing e (var z) = lam (lam (lam (var none ·ₗ (var (some (some none)) ·ₗ
      var (some (some none)) ·ₗ var (some (some (some z))) ·ₗ
      closedIn run ·ₗ closedIn (dataTerm e))))) := by
  simp only [wing,const,emit,ren,closedIn,dataTerm,renFold]
  rfl

theorem invWing (h : ren r b = wing e (var z)) :
    ∃ i, b = wing e (var i) ∧ r i = z := by
  rw [spread] at h
  obtain ⟨_,rfl,u⟩ := invLam h
  obtain ⟨_,rfl,w⟩ := invLam u
  obtain ⟨_,rfl,d⟩ := invLam w
  obtain ⟨_,_,rfl,p,g⟩ := invApp d
  obtain ⟨_,_,rfl,q,k⟩ := invApp g
  obtain ⟨_,_,rfl,s,l⟩ := invApp q
  obtain ⟨_,_,rfl,t,m⟩ := invApp s
  obtain ⟨_,_,rfl,v,y⟩ := invApp t
  obtain ⟨x,rfl,c⟩ := invVar p
  obtain ⟨i,rfl,j⟩ := invVar v
  obtain ⟨o,rfl,a⟩ := invVar y
  obtain ⟨f,rfl,b⟩ := invVar m
  cases x <;> first | contradiction | skip
  rcases i with _|(_|(_|i)) <;> simp at j
  rcases o with _|(_|(_|o)) <;> simp at a
  rcases f with _|(_|(_|f)) <;> simp at b
  refine ⟨f,?_,b⟩
  rw [spread,reflectClosed l,reflectClosed k]
theorem discard (e : Program) (a b c : T A) :
    Beta (wing e a ·ₗ wing e b ·ₗ c) (emit e (wing e b ·ₗ wing e b ·ₗ a)) :=
  (Beta.app (unfoldWing e a b) .refl).trans (constApply _ _)

theorem middle (F : Closed) (a b c : T A) :
    Beta (wing (compile F) a ·ₗ wing (compile F) b ·ₗ c) (Probes.openPack (call F b)) :=
  (discard _ a b c).trans
    (emitCongr _ ((discard _ b b a).trans (discard _ b b b).symm))

def Compatible (F : Closed) (a b : T A) :=
  ∃ u v : Closed, a = closedIn u ∧ b = closedIn v ∧ Beta (call F u) (call F v)

theorem openCall (t : Closed) (F : Closed) :
    call F (closedIn t : T A) = closedIn (call F t) := by
  rw [closedIn,renAsSub,← callSub,← renAsSub]; rfl

theorem merge {d b' : T A} (a c u v : T A) (h : Compatible F d b') :
    Beta (wing (compile F) a ·ₗ wing (compile F) d ·ₗ c)
      (wing (compile F) u ·ₗ wing (compile F) b' ·ₗ v) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  apply (middle F _ _ _).trans
  refine Beta.trans ?_ (middle F _ _ _).symm
  rw [openCall,openCall]
  exact .lam (.app .refl (weaken (weaken e Empty.elim) some))

theorem packetEq {s t : B → T D} (h : ren r b = packet (compile F) z)
    (o : ∀ j, r j = z → Compatible F (s j) (t j)) :
    Beta (sub s b) (sub t b) := by
  obtain ⟨_,_,rfl,p,_⟩ := invApp h
  obtain ⟨_,_,rfl,l,w⟩ := invApp p
  obtain ⟨_,rfl,_⟩ := invWing l
  obtain ⟨i,rfl,u⟩ := invWing w
  simp only [sub,wingSub]
  exact merge _ _ _ _ (o i u)

theorem higher {p q : T A} (h : Compatible F p q) :
    Compatible F (ren some p) (ren some q) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  have w (X : Closed) : ren some (closedIn X : T A) = closedIn X := by
    rw [closedIn,renRen,closedIn]; congr 1; funext i; cases i
  exact ⟨x,y,w _,w _,e⟩

theorem independent (g : Safe (compile F) z a) (h : ren r b = a) {s t : B → T D}
    (p : ∀ j, r j ≠ z → s j = t j) (o : ∀ j, r j = z → Compatible F (s j) (t j)) :
    Beta (sub s b) (sub t b) := by
  induction g generalizing B D with
  | raw w =>
    obtain ⟨j,rfl,d⟩ := invVar h
    rw [sub,sub,p j (fun k => w (d.symm.trans k))]
    exact .refl
  | sealedTag => exact packetEq h o
  | @dead _ _ m _ ih =>
    obtain ⟨_,n,rfl,l,_⟩ := invApp h
    obtain ⟨b,rfl,u⟩ := invLam l
    have v : ren r (sub (plug n) b) = m := by
      rw [contractRen,u,cancel]
    have a : Beta (lam b ·ₗ n) (sub (plug n) b) := .root
    exact (Slots.instantiate a s).trans ((ih v p o).trans (Slots.instantiate a t).symm)
  | ap _ _ l k =>
    obtain ⟨_,_,rfl,u,v⟩ := invApp h
    exact .app (l u p o) (k v p o)
  | bind _ ih =>
    obtain ⟨_,rfl,u⟩ := invLam h
    apply Beta.lam
    apply ih u
    · rintro (_|j) d
      · rfl
      rw [up,up,p j (fun a => d (congrArg some a))]
    rintro (_|j) d
    · contradiction
    exact higher (o j (Option.some.inj d))

def Independent (W : Closed) (m : T Unit) :=
  ∀ {B : Type} (b : T B), ren (fun _ => ()) b = m →
    ∀ s : B → Closed, Beta (sub s b) W

theorem allNames {m : T Unit} (a : ¬ Infinite F) (g : Safe (compile F) () m)
    (w : Beta (Live.useAt m X) W) : Independent W m := by
  intro B b h s
  have v : Beta (sub s b) (sub (fun _ => X) b) := by
    apply independent g h (fun _ n => (n rfl).elim)
    exact fun j _ => ⟨s j,X,(closedSelf _).symm,(closedSelf _).symm,Tag.same a _ _⟩
  rw [← h,Live.useAt,subRen] at w
  exact v.trans w

end FrontierResearch.FiniteSections.Refine
