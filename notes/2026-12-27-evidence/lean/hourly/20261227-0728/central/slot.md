# slot.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace Aperture
open FrontierResearch T
variable {A B : Type}

def free (p : A → Prop) : Option A → Prop
 | none => False
 | some a => p a

def Only {A : Type} (p : A → Prop) : T A → Prop
 | var x => p x
 | app f n => Only p f ∧ Only p n
 | lam m => Only (fun x => ∀ a, x = some a → p a) m

variable {p : A → Prop} {q : B → Prop} {m n o : T A}

theorem onlyRn (m : T A) (s : Only p m) (g : A → B) (w : ∀ a, p a → q (g a)) :
    Only q (ren g m) := by
  induction m generalizing B with
  | var i => exact w i s
  | app _ _ l r => exact ⟨l s.1 _ w,r s.2 _ w⟩
  | lam _ ih =>
    apply ih s
    intro x h b e
    cases x with
    | none => cases e
    | some a => cases e;exact w a (h a rfl)
theorem onlyPs (m : T A) (s : Only p m) (g : A → T B) (w : ∀ a, p a → Only q (g a)) :
    Only q (sub g m) := by
  induction m generalizing B with
  | var i => exact w i s
  | app _ _ l r => exact ⟨l s.1 _ w,r s.2 _ w⟩
  | lam _ ih =>
    apply ih s
    intro x h
    cases x with
    | none => intro a e;cases e
    | some i =>
      apply onlyRn _ (w i (h i rfl)) some
      intro i s b e;cases e;exact s

theorem onlyMove (s : Par m n) (w : Only p m) : Only p n := by
  induction s with
  | var => exact w
  | app _ _ l r => exact ⟨l w.1,r w.2⟩
  | lam _ ih => exact ih w
  | root _ _ l r =>
    apply onlyPs _ (l w.1) (plug _)
    intro x a
    cases x with
    | none => exact r w.2
    | some j => exact a j rfl

def Clear (p : A → Prop) : T A → Prop
 | var a => ¬ p a
 | _ => True

def Quiet {A : Type} (p : A → Prop) : T A → Prop
 | var _ => True
 | lam b => Quiet (free p) b
 | app f x => Clear p f ∧ Quiet p f ∧ Quiet p x

-- Each open variable can be replaced independently. Insertions cannot refer
-- to locally bound variables, even after a copy goes underneath a binder.
inductive Mesh : {A : Type} → (A → Prop) → T A → T A → Prop
 | kept {A : Type} {p : A → Prop} {i : A} : ¬ p i → Mesh p (var i) (var i)
 | hole {A : Type} {p : A → Prop} {i : A} {t : T A} : p i → Only p t → Mesh p (var i) t
 | pair {A : Type} {p : A → Prop} {f x f' x' : T A} :
    Mesh p f f' → Mesh p x x' → Mesh p (app f x) (app f' x')
 | under {A : Type} {p : A → Prop} {m n : T (Option A)} :
    Mesh (free p) m n → Mesh p (lam m) (lam n)

theorem Mesh.rn (s : Mesh p m n) (g : A → B) (w : ∀ a, p a ↔ q (g a)) :
    Mesh q (ren g m) (ren g n) := by
  induction s generalizing B with
  | kept a => exact .kept (fun z => a ((w _).mpr z))
  | hole a b => exact .hole ((w _).mp a) (onlyRn _ b g (fun i => (w i).mp))
  | pair _ _ l r => exact .pair (l _ w) (r _ w)
  | under _ ih =>
    refine .under (ih _ ?_)
    intro i;cases i with
    | none => rfl
    | some j => exact w j

theorem Mesh.ps (s : Mesh p m n) (f g : A → T B)
    (w : ∀ a, ¬p a → Mesh q (f a) (g a))
    (v : ∀ a, p a → (∃ i, f a = var i ∧ q i) ∧ Only q (g a)) :
    Mesh q (sub f m) (sub g n) := by
  induction s generalizing B with
  | kept a => exact w _ a
  | hole a b =>
    obtain ⟨i,e,h⟩ := (v _ a).1
    rw [sub,e]
    exact .hole h (onlyPs _ b _ (fun j u => (v j u).2))
  | pair _ _ l r => exact .pair (l _ _ w v) (r _ _ w v)
  | under _ ih =>
    refine .under (ih _ _ ?_ ?_)
    · intro i h;cases i with
      | none => exact .kept h
      | some a => exact (w a h).rn some (fun _ => Iff.rfl)
    · intro i h;cases i with
      | none => cases h
      | some a =>
        obtain ⟨⟨j,e,b⟩,s⟩ := v a h
        refine ⟨⟨some j,?_,b⟩,onlyRn _ s some (fun _ z => z)⟩
        rw [up,e];rfl

theorem Mesh.beta {u v : T (Option A)} (l : Mesh (free p) u v) (r : Mesh p m n) :
    Mesh p (sub (plug m) u) (sub (plug n) v) := by
  apply l.ps
  · intro i h;cases i with
    | none => exact r
    | some j => exact .kept h
  · intro i h;cases i with
    | none => cases h
    | some j => exact ⟨⟨j,rfl,h⟩,h⟩

theorem Mesh.left {v : T (Option A)} (s : Mesh p m (lam v)) (c : Clear p m) :
    ∃ b, m = lam b ∧ Mesh (free p) b v := by
  cases s with
  | hole h => exact (c h).elim
  | under a => exact ⟨_,rfl,a⟩

theorem Mesh.project (s : Mesh p m n) (w : Quiet p m) (k : Par n o) :
    ∃ z, Par m z ∧ Mesh p z o := by
  induction s with
  | kept h => cases k;exact ⟨_,.var _,.kept h⟩
  | hole h b => exact ⟨_,.var _,.hole h (onlyMove k b)⟩
  | under _ ih =>
    cases k with
    | lam a =>
      obtain ⟨_,e,g⟩ := ih w a
      exact ⟨_,.lam e,.under g⟩
  | pair f a l r =>
    cases k with
    | app k j =>
      obtain ⟨_,b,d⟩ := l w.2.1 k
      obtain ⟨_,e,g⟩ := r w.2.2 j
      exact ⟨_,.app b e,.pair d g⟩
    | root k j =>
      obtain ⟨_,e,g⟩ := r w.2.2 j
      obtain ⟨b,h,_⟩ := f.left w.1
      subst_vars
      obtain ⟨_,v,u⟩ := l w.2.1 (.lam k)
      cases v with
      | lam v =>
        cases u with
        | under a => exact ⟨_,.root v e,a.beta g⟩

theorem Mesh.follow (s : Mesh p m n) (w : ∀ z, Red m z → Quiet p z) (k : Red n o) :
    ∃ z, Red m z ∧ Mesh p z o := by
  induction k generalizing m with
  | refl => exact ⟨_,.refl,s⟩
  | step a _ ih =>
    obtain ⟨_,d,g⟩ := s.project (w _ .refl) a
    obtain ⟨_,h,b⟩ := ih g (fun z t => w z (.step d t))
    exact ⟨_,.step d h,b⟩

#print axioms Mesh.project
#print axioms Mesh.follow

-- A position in the open skeleton includes each hole's own root but
-- never a proper descendant in an independently supplied term.
def Site {A : Type} : T A → List Bool → Prop
 | _, [] => True
 | var _, _::_ => False
 | app f _, false::l => Site f l
 | app _ a, true::l => Site a l
 | lam b, false::l => Site b l
 | lam _, true::_ => False

-- No strict ancestor application along the specified path calls an
-- outside variable on an operand containing the specified position.
def Avoid {A : Type} (p : A → Prop) : T A → List Bool → Prop
 | _, [] => True
 | var _, _::_ => False
 | app f _, false::l => Avoid p f l
 | app f a, true::l => Clear p f ∧ Avoid p a l
 | lam b, false::l => Avoid (free p) b l
 | lam _, true::_ => False

theorem Mesh.clear (s : Mesh p m n) (w : Clear p m) : Clear p n := by
  cases s with
  | kept a => exact a
  | hole a => exact (w a).elim
  | pair | under => trivial

theorem Mesh.avoid (s : Mesh p m n) (w : Quiet p m) (l : List Bool) (z : Site m l) :
    Avoid p n l := by
  induction s generalizing l with
  | kept | hole => cases l with
    | nil => simp [Avoid]
    | cons => exact False.elim z
  | pair f a i j =>
    cases l with
    | nil => trivial
    | cons b l => cases b with
      | false => exact i w.2.1 l z
      | true => exact ⟨f.clear w.1,j w.2.2 l z⟩
  | under _ ih =>
    cases l with
    | nil => trivial
    | cons b l => cases b with
      | false => exact ih w l z
      | true => exact False.elim z

theorem Mesh.barrier (s : Mesh p m n) (w : ∀ z, Red m z → Quiet p z) (k : Red n o) :
    ∃ z, Red m z ∧ Mesh p z o ∧ ∀ l, Site z l → Avoid p o l := by
  obtain ⟨z,h,t⟩ := s.follow w k
  exact ⟨z,h,t,t.avoid (w z h)⟩

#print axioms Mesh.barrier
end Aperture

```
