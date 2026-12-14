import FrontierResearch.RepresentedActions.Trial
import FrontierResearch.ZeroReturn.Sequence

/-! A single enumerable proper set covers the inputs sent into the
    data by any map fixing the data, even when the map depends on the input. -/
namespace FrontierResearch.RepresentedActions.Barrier
open T Histories DeedBox.Missed Trial TestPair
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open ZeroReturn.Probes (compose comp)
variable {S : Closed → Prop} {H R P Q X Y : Closed} {l : List Closed}
variable {u : Closed → Closed}

open Injective (box fst snd fstBox sndBox)
open ZeroReturn.Sequence (Universal)

def Small (S : Closed → Prop) := ∃ B, Search B ∧ ClosedUnder B ∧
  (∃ z, ¬ B z) ∧ ∀ X, Reach S X → B X

theorem shrink (s : ClosedUnder S) (v : Search S) (h : Sends S H l)
    (f : Fail S H l R u) (r : Fixes S R)
    (n : List Closed) (done : ∀ t ∈ l, t ∉ n → S (u t)) : Small S := by
  induction n generalizing R u with
  | nil => exact (f _ (success s h r (fun t i => done t i (by simp)))).elim
  | cons i n ih =>
    by_cases a : ∀ X, Reach S X → Good S H l R u i X
    · refine ⟨_,goodSearch s v _,goodClosed s _,⟨u i,?_⟩,a⟩
      rintro ⟨Q,b⟩
      apply f Q
      refine moves s .refl .refl ?_ b
      intro t
      by_cases d : t = i <;> simp only [swap,d,if_true,if_false] <;> exact .refl
    obtain ⟨X,m⟩ := Classical.not_forall.mp a
    have bad : ¬ Good S H l R u i X := fun p => m fun _ => p
    have g : Reach S X := Classical.byContradiction fun e => m fun k => (e k).elim
    obtain ⟨P,z,takes⟩ := g
    have w : Fail S H l R (swap u i X) := fun Q b => bad ⟨Q,b⟩
    apply ih (transfer s w P) (fixedComp z r)
    intro t j k
    by_cases d : t = i
    · simpa only [swap,if_pos d] using takes
    have b := done t j (by simp only [List.mem_cons,not_or]; exact ⟨d,k⟩)
    simp only [swap,if_neg d]
    exact s (z _ b).symm b

def Try (S : Closed → Prop) (H : Closed) (l : List Closed) (x y : Closed) :=
  Accept S H l ident (fun t => fst x ·ₗ t) (snd y) ∧
  ∀ t ∈ l, Beta (fst y ·ₗ t) (H ·ₗ t ·ₗ (snd y ·ₗ (fst x ·ₗ t)))

theorem diagonal (s : ClosedUnder S) (e : Beta X Y) (a : Try S H l X Y) :
    Selects S H l (fst X) := by
  intro t i
  obtain ⟨d,b⟩ := a.1 t i
  have j := (Beta.app (Beta.app e .refl) (Beta.refl (m := t))).trans (a.2 t i)
  have q := (Beta.app (Beta.refl (m := snd Y)) (j.trans (identFixed _).symm)).trans
    (b.trans j.symm)
  exact ⟨s q d,(Beta.app .refl q.symm).trans j.symm⟩

theorem change (s : ClosedUnder S) (x y z : Closed) (e : Beta y z)
    (a : Try S H l x y) : Try S H l x z := by
  refine ⟨moves s .refl (.app e .refl) (fun _ => .refl) a.1,?_⟩
  intro t i
  exact (Beta.app (Beta.app e.symm .refl) .refl).trans
    ((a.2 t i).trans (.app .refl (.app (.app e .refl) .refl)))

theorem find (v : Search S) (H : Closed) (l : List Closed) : Find (Try S H l) := by
  have x : Code fun x _ => fst x := TestPair.app TestPair.first (lit _)
  have y : Code fun _ y => fst y := TestPair.app second (lit _)
  have q : Code fun _ y => snd y := TestPair.app second (lit _)
  unfold Try Accept
  apply both
  · refine each l (C := fun t x y => S (snd y ·ₗ (fst x ·ₗ t)) ∧
      Beta (snd y ·ₗ (ident ·ₗ (H ·ₗ t ·ₗ (snd y ·ₗ (fst x ·ₗ t)))))
        (H ·ₗ t ·ₗ (snd y ·ₗ (fst x ·ₗ t)))) ?_
    intro t
    have d := TestPair.app q (TestPair.app x (lit t))
    have z := TestPair.app (lit (H ·ₗ t)) d
    exact both (run v d) (TestPair.eq (TestPair.app q (TestPair.app (lit _) z)) z)
  · refine each l (C := fun t x y =>
      Beta (fst y ·ₗ t) (H ·ₗ t ·ₗ (snd y ·ₗ (fst x ·ₗ t)))) ?_
    intro t
    exact TestPair.eq (TestPair.app y (lit _))
      (TestPair.app (lit _) (TestPair.app q (TestPair.app x (lit _))))

def response (H P Q : Closed) : Closed :=
  lam (ren some H ·ₗ var none ·ₗ (ren some Q ·ₗ (ren some P ·ₗ var none)))

theorem answer (H P Q t : Closed) :
    Beta (response H P Q ·ₗ t) (H ·ₗ t ·ₗ (Q ·ₗ (P ·ₗ t))) := by
  apply Beta.trans .root
  simp only [sub,plug,cancel]
  exact .refl

theorem start (s : ClosedUnder S) (v : Search S) (none : ∀ P, ¬ Selects S H l P) :
    ∃ P : Closed, Fail S H l ident (fun t => P ·ₗ t) := by
  obtain ⟨x,m⟩ := TestPair.avoid (find v H l) (fun _ _ e a => none _ (diagonal s e a))
    (change s)
  refine ⟨fst x,?_⟩
  intro Q g
  let y := box (response H (fst x) Q) Q
  apply m y
  have z : Beta (snd y) Q := sndBox _ _
  refine ⟨moves s .refl z.symm (fun _ => .refl) g,?_⟩
  intro t _
  exact (Beta.app (fstBox _ _) .refl).trans
    ((answer _ _ _ _).trans (.app .refl (.app z.symm .refl)))

theorem barrier (s : ClosedUnder S) (v : Search S) (h : Sends S H l)
    (none : ∀ P, ¬ Selects S H l P) : Small S := by
  obtain ⟨P,f⟩ := start s v none
  exact shrink s v h f (identity S) l (fun _ i j => (j i).elim)

theorem tail (m : Small S) {w : Nat → Closed} (k : Universal w) :
    ∃ N, ∀ i ≥ N, ¬Reach S (w i) := by
  obtain ⟨B,s,c,⟨z,a⟩,h⟩ := m
  obtain ⟨n,r⟩ := k.2.2 B ⟨s,z,fun _ e l => a (c e l)⟩
  exact ⟨n,fun i u t => r _ u (h _ t)⟩

end FrontierResearch.RepresentedActions.Barrier
