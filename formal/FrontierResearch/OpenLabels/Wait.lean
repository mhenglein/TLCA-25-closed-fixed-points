import FrontierResearch.PairedReturn.Read

/-! A normal program tree and a normal counter leave just one redex.
    The hypothesis on the decoded program is forward reduction on each
    counter. No representation or recursion theorem is assumed as an axiom. -/
namespace FrontierResearch.OpenLabels.Wait
open T Factor BohmSeed Generator
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {X Y F z : Closed} {n : Nat → Closed} {i : Nat}

def body (d : T A) : T A := lam (lam
  (var (some none) ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ ren some (ren some d) ·ₗ
    var (some none) ·ₗ var none))

def driver : Closed :=
  lam (lam (var none ·ₗ body (var (some none))))

def code (F : Closed) : Closed := dataTerm (compile F)

def state (F z : Closed) : Closed := driver ·ₗ driver ·ₗ box (code F) z

def start (F z : Closed) : Closed :=
  lam (var none ·ₗ body (ren some driver)) ·ₗ box (code F) z

def Zero (x : Closed) := ∀ b, ¬ Red x (lam b)

theorem fresh (F z : Closed) (hn : normal z = true) : normal (box (code F) z) = true := by
  have q : normal (code F) = true := foldNormal _ _ _ _ _
  simp only [box,normal,absHead,normalRen,q,hn]
  rfl

theorem alternatives (hn : normal z = true) (h : Par (state F z) X) :
    X = state F z ∨ X = start F z := by
  have hd : normal driver = true := rfl
  cases h with
  | app u v =>
    rw [normalRigid (fresh _ _ hn) v]
    cases u with
    | app l r =>
      rw [normalRigid hd l,normalRigid hd r]
      exact Or.inl rfl
    | root l r =>
      rw [normalRigid hd r]
      cases T.lam.inj (normalRigid hd (.lam l))
      exact Or.inr rfl

theorem beginStep (F z : Closed) : Red (state F z) (start F z) :=
  Red.app fire .refl

theorem unpack (F z : Closed) :
    Red (start F z) (F ·ₗ driver ·ₗ code F ·ₗ z) := by
  unfold start
  apply Red.trans fire
  change Red (box (code F) z ·ₗ body driver) _
  apply Red.trans fire
  rw [sub,sub,cancel,cancel]
  unfold body
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  simp only [sub,up,plug,cancel]
  exact Red.app (Red.app (Red.app ((decodeRed _).trans (compileRed _)) .refl) .refl) .refl

structure Continues (F : Closed) (n : Nat → Closed) : Prop where
  normalStep : ∀ i, normal (n i) = true
  advance : ∀ i, Red (F ·ₗ driver ·ₗ code F ·ₗ n i) (state F (n (i+1)))

theorem nextState (c : Continues F n) (i : Nat) :
    Red (state F (n i)) (state F (n (i+1))) :=
  (beginStep _ _).trans ((unpack _ _).trans (c.advance i))

theorem cofinalFrom (c : Continues F n) (r : Red X Y) (s : Red X (state F (n i))) :
    ∃ j, Red Y (state F (n j)) := by
  induction r generalizing i with
  | refl => exact ⟨_,s⟩
  | step a _ ih =>
    obtain ⟨_,b,e⟩ := s.strip a
    rcases alternatives (c.normalStep _) b with rfl | rfl
    · exact ih e
    · exact ih (e.trans ((unpack _ _).trans (c.advance _)))

theorem cofinal (c : Continues F n) (r : Red (state F (n i)) X) :
    ∃ j, Red X (state F (n j)) :=
  cofinalFrom c r .refl

theorem zero (c : Continues F n) (i : Nat) : Zero (state F (n i)) := by
  intro b h
  obtain ⟨_,r⟩ := cofinal c h
  obtain ⟨_,eq,_⟩ := Shorten.binder r
  cases eq

theorem finalArg (h : Zero X) (r : Red (X ·ₗ z) Y) :
    ∃ u v, Y = u ·ₗ v ∧ Red X u ∧ Red z v := by
  generalize e : X ·ₗ z = t at r
  induction r generalizing X z with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | root => exact (h _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih (fun _ t => h _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem slotZero (h : Zero X) (z : Closed) : Zero (X ·ₗ z) := by
  intro b r
  obtain ⟨_,_,eq,_⟩ := finalArg h r
  cases eq

theorem distinguish {z' : Closed} (h : Zero X) (a : normal z = true)
    (b : normal z' = true) (eq : Beta (X ·ₗ z) (X ·ₗ z')) : z = z' := by
  obtain ⟨_,l,r⟩ := churchRosser.mp eq
  obtain ⟨_,_,rfl,_,u⟩ := finalArg h l
  obtain ⟨_,_,w,_,v⟩ := finalArg h r
  exact (Rigid.eq (normalRigid a) u).symm.trans ((app.inj w).2.trans (Rigid.eq (normalRigid b) v))

theorem slotCofinal (c : Continues F n) (a : normal z = true)
    (r : Red (state F (n i) ·ₗ z) X) :
    ∃ j, Red X (state F (n j) ·ₗ z) := by
  obtain ⟨_,_,rfl,h,k⟩ := finalArg (zero c i) r
  cases Rigid.eq (normalRigid a) k
  obtain ⟨j,t⟩ := cofinal c h
  exact ⟨j,t.app .refl⟩

/-- Positive control. Decode a program which repeats the same state. -/
def repeatState : Closed := lam (lam (lam
  (var (some (some none)) ·ₗ var (some (some none)) ·ₗ
    box (var (some none)) (var none))))

theorem repeats : Continues repeatState (fun _ => I) := by
  refine ⟨fun _ => rfl,fun _ => ?_⟩
  unfold repeatState
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  apply Red.trans (Red.app fire .refl)
  exact fire

/-- Negative control. A program can return I immediately. -/
def stop : Closed := lam (lam (lam I))

theorem stops (z : Closed) : Red (state stop z) I := by
  apply Red.trans (beginStep _ _)
  apply Red.trans (unpack _ _)
  unfold stop
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  apply Red.trans (Red.app fire .refl)
  exact fire

theorem stopFails (n : Nat → Closed) : ¬ Continues stop n :=
  fun h => zero h 0 _ (stops _)

end FrontierResearch.OpenLabels.Wait
