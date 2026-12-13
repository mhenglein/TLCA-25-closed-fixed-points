import FrontierResearch.Factor
import FrontierResearch.Head

namespace FrontierResearch.DeedBox
open T Factor
local infixl:70 " •ₗ " => T.app
variable {A B : Type}

def freeze {A : Type} (d : A) : T A → T A
  | var x => var x
  | lam b => lam (freeze (some d) b)
  | app f a => var d •ₗ freeze d f •ₗ (var d •ₗ freeze d a)

def delay (h : Closed) : Closed := lam (freeze none (ren some h))

theorem thaw (m : T A) (d : A) (s : A → T B) (e : s d = I) :
    Beta (sub s (freeze d m)) (sub s m) := by
  induction m generalizing B with
  | var => exact .refl
  | lam b ih =>
    exact .lam (ih (some d) (up s) (by rw [up,e]; rfl))
  | app f a l r =>
    simp only [freeze, sub, e]
    exact .app (.trans .root (l d s e)) (.trans .root (r d s e))

theorem force (h : Closed) : Beta (delay h •ₗ ident) h := by
  apply Beta.trans Beta.root
  have t := thaw (ren some h) none (plug ident) rfl
  rwa [cancel] at t

def E : Closed := const ident
def body (h : Closed) : Head.Body :=
  var none •ₗ ren some E •ₗ ren some (delay h) •ₗ ren some ident •ₗ var none
def wrap (h : Closed) := lam (body h)
def H (f : Closed) : Closed :=
  lam (lam (var none •ₗ ren some (ren some f •ₗ (var none •ₗ I))))
def D (f : Closed) := wrap (H f)
def Reset (x : Closed) := Beta (x •ₗ E) ident
def unbox (x : Closed) := x •ₗ ident

theorem project (x z : Closed) : Beta (pack z •ₗ x) (x •ₗ z) := by
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact .refl

theorem reset (z : Closed) : Reset (pack z) :=
  (project E z).trans (constApply ident z)

theorem extract (z : Closed) : Beta (unbox (pack z)) z :=
  (project ident z).trans (identFixed z)

theorem runWrap (h x : Closed) (r : Reset x) : Beta (wrap h •ₗ x) (h •ₗ x) := by
  apply Beta.trans Beta.root
  simp only [body,sub,cancel]
  exact .app (.trans (.app (.trans (.app r .refl) (identFixed _)) .refl) (force h)) .refl

theorem runD (f x : Closed) (r : Reset x) :
    Beta (D f •ₗ x) (pack (f •ₗ unbox x)) := by
  apply Beta.trans (runWrap (H f) x r)
  apply Beta.trans Beta.root
  rw [sub,sub,Head.shift,sub,sub,cancel]
  exact .refl

theorem simulate (f z : Closed) : Beta (D f •ₗ pack z) (pack (f •ₗ z)) :=
  (runD f _ (reset z)).trans (packCongr (.app .refl (extract z)))

theorem image {f x : Closed} (hx : Fixed (D f) x) :
    Reset x ↔ ∃ z, Beta x (pack z) := by
  constructor
  · intro r
    exact ⟨_, hx.symm.trans (runD f x r)⟩
  · rintro ⟨z,h⟩
    exact (Beta.app h .refl).trans (reset z)

theorem inverse {f x : Closed} (hx : Fixed (D f) x) (r : Reset x) :
    Fixed f (unbox x) ∧ Beta (pack (unbox x)) x := by
  have a := (runD f x r).symm.trans hx
  have b := (extract _).symm.trans (Beta.app a (.refl (m := ident)))
  exact ⟨b,(packCongr b.symm).trans a⟩

def Slice (f : Closed) := Quotient (α := {x // Fixed (D f) x ∧ Reset x}) {
  r := fun x y => Beta x.val y.val
  iseqv := ⟨fun _ => .refl, fun h => h.symm, fun a b => a.trans b⟩ }

def iso (f : Closed) : Iso (Classes f) (Slice f) where
  toFun := Quotient.lift (fun x => Quotient.mk _ ⟨pack x.val,
    (simulate f _).trans (packCongr x.property), reset _⟩)
    (fun _ _ h => Quotient.sound (packCongr h))
  fromFun := Quotient.lift (fun x => cls f (unbox x.val)
    (inverse x.property.1 x.property.2).1)
    (fun _ _ h => Quotient.sound (Beta.app h .refl))
  left := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (extract z)
  right := by
    intro x
    obtain ⟨⟨z,h,r⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (inverse h r).2

open Head

theorem misses (h : Closed) (i : Nat) : ¬ Reset (tagged (body h) (witness i)) := by
  intro r
  obtain ⟨_,a,b⟩ := churchRosser.mp r
  have g : Guard (loop (body h)) := loopGuard (.app (.app (.app (.app .base))))
  have m := (Mark.app (Mark.seed g g)).reduct (.num i) a
  rw [Rigid.eq (normalRigid (m := ident) rfl) b] at m
  cases m with
  | lam k => cases k

def Clean {A : Type} : T A → Prop
  | var _ => True
  | app l r => Clean l ∧ Clean r
  | lam b => Clean b ∧ ∀ f, b ≠ app (ren some f) (var none)

theorem frozen (d : A) (m : T A) :
    normal (freeze d m) = true ∧ Clean (freeze d m) ∧
      ∀ f x, freeze d m ≠ app f (var x) := by
  induction m with
  | var => simp [freeze,normal,Clean]
  | app a b l r =>
    simp [freeze,normal,Clean,absHead,(l d).1,(r d).1,(l d).2.1,(r d).2.1]
  | lam b ih =>
    obtain ⟨n,c,k⟩ := ih (some d)
    exact ⟨n,⟨c,fun f => k _ _⟩,by intro f x e; cases e⟩

theorem move (m : T A) (d : A) (r : A → B) :
    ren r (freeze d m) = freeze (r d) (ren r m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l k => simp only [freeze,ren,l,k]
  | lam _ ih => exact congrArg lam (ih (some d) (Option.map r))

def uses {A : Type} (w : A → Nat) : T A → Nat
  | var a => w a
  | app l r => uses w l + uses w r
  | lam b => uses (fun x => x.elim 0 w) b

theorem renameUses (m : T A) (r : A → B) (w : B → Nat) (e : ∀ a, w (r a) = 0) :
    uses w (ren r m) = 0 := by
  induction m generalizing B with
  | var x => exact e x
  | app a b l k => simp only [ren,uses,l r w e,k r w e,Nat.add_zero]
  | lam b ih =>
    apply ih (Option.map r) (fun x => x.elim 0 w)
    rintro (_|a)
    · rfl
    · exact e a

theorem deed (h : Closed) :
    normal (wrap h) = true ∧ Clean (wrap h) ∧ lead (body h) = some none ∧
    uses (fun _ => 1) (body h) = 2 := by
  have safe : normal (ren some (delay h)) = true ∧ Clean (ren some (delay h)) := by
    rw [delay,ren,move]
    obtain ⟨n,c,k⟩ := frozen (none : Option (Option Empty)) (ren (Option.map some) (ren some h))
    exact ⟨n,c,fun f => k _ _⟩
  refine ⟨?_,⟨?_,?_⟩,rfl,?_⟩
  · simp [wrap,body,normal,absHead,safe.1]; exact ⟨rfl,rfl⟩
  · simp only [body,Clean]
    exact ⟨⟨⟨⟨trivial,by simp [E,const,ident,ren,Clean]⟩,safe.2⟩,
      by simp [ident,ren,Clean]⟩,trivial⟩
  · intro f e
    have q := congrArg lead (app.inj e).1
    rw [leadRen] at q
    cases u : lead f with
    | none => rw [u] at q; contradiction
    | some x => exact nomatch x
  · have z (m : Closed) : uses (fun _ => 1) (ren some m) = 0 :=
      renameUses m some _ (fun x => nomatch x)
    simp [body,uses,z]

end FrontierResearch.DeedBox
