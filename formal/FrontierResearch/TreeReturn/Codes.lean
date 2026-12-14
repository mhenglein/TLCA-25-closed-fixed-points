import FrontierResearch.RawChange.Ground

/-! Three observations of a prescribed parent. Its two slots are fixed
by the requested children. A third observation is completely arbitrary.
The address is recoverable in beta even when this third value repeats. -/
namespace FrontierResearch.TreeReturn.Codes
open T Factor Slots Projection SwapLabels RawChange.Ground
open Injective (fst snd box fstBox sndBox)
local infixl:70 " ·ₗ " => T.app

def probe (x : Closed) := enc (fst x) (snd x)
def skip : Closed := const (const I)
def see (x : Closed) := fst (x ·ₗ skip)
def tag (x : Closed) := snd (x ·ₗ skip)

def pack (p q d : Closed) : Closed :=
  lam (var none ·ₗ ren some (const p) ·ₗ ren some (const q) ·ₗ ren some d)

def parent (C : Closed) (i : Nat) (t a b : Closed) :=
  pack (label C a b) (label C b a) (box t (enc (witness i) I))

variable {C M a b c d x y t u : Closed} {i j : Nat} {r : Rel}

theorem unpack (p q d s : Closed) :
    Beta (pack p q d ·ₗ s) (s ·ₗ const p ·ₗ const q ·ₗ d) := by
  apply Beta.trans Beta.root
  simp only [sub, cancel]
  exact .refl

theorem select (p q d : Closed) :
    Beta (fst (pack p q d)) p ∧ Beta (snd (pack p q d)) q := by
  constructor
  · apply (unpack _ _ _ _).trans
    apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
    exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  · apply (unpack _ _ _ _).trans
    apply Beta.trans (Beta.app (Beta.app (constApply _ _) .refl) .refl)
    exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem last (p q d : Closed) : Beta (pack p q d ·ₗ skip) d := by
  apply (unpack _ _ _ _).trans
  apply Beta.trans (Beta.app (Beta.app (constApply _ _) .refl) .refl)
  exact (Beta.app (constApply _ _) .refl).trans Beta.root

theorem data (C : Closed) (i : Nat) (t a b : Closed) :
    Beta (probe (parent C i t a b)) (out C a b) :=
  encCongr (select _ _ _).1 (select _ _ _).2

theorem value (C : Closed) (i : Nat) (t a b : Closed) :
    Beta (see (parent C i t a b)) t :=
  (Beta.app (last _ _ _) .refl).trans (fstBox _ _)

theorem hidden (C : Closed) (i : Nat) (t a b : Closed) :
    Beta (tag (parent C i t a b)) (enc (witness i) I) :=
  (Beta.app (last _ _ _) .refl).trans (sndBox _ _)

theorem address (h : Beta (parent C i t a b) (parent C j u c d)) : i = j :=
  witnessDistinct _ _ (recover ((hidden _ _ _ _ _).symm.trans
    ((Beta.app (Beta.app h .refl) .refl).trans (hidden _ _ _ _ _)))).1

theorem visible (k : Theory r) (e : r x y) : r (see x) (see y) :=
  k.apply (k.apply e (hold k _)) (hold k _)

def make : Closed := lam (lam (lam (lam (var none ·ₗ
    const (var (some (some (some none))) : T (Option (Option (Option (Option Empty))))) ·ₗ
    const (var (some (some none))) ·ₗ var (some none)))))

theorem makeEq (p q z : Closed) : Beta (make ·ₗ p ·ₗ q ·ₗ z) (pack p q z) := by
  apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
  simp only [sub, up]
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, up]
  apply Beta.trans Beta.root
  simp only [pack, const, sub, up, plug, cancel, ren, BohmSeed.shift]
  simp only [renRen]
  exact .refl

theorem arguments (k : Theory r) (h : r a b) (f : r c d) (g : r t u) :
    r (pack a c t) (pack b d u) :=
  along k (k.apply (k.apply (context k make h) f) g) (makeEq _ _ _) (makeEq _ _ _)

theorem same (first : ∀ a b, Beta (M ·ₗ out C a b) (label C a b))
    (h : Passive t u) : Passive (parent C i t a b) (parent C j u c d) :=
  arguments (generated _) (passiveLabels first _ _ _ _) (passiveLabels first _ _ _ _)
    (boxEq (generated _) h (allSlots _ _ _ _))

theorem notI (a b : Closed) : ¬ Beta (enc a b) I := by
  intro h
  have e (n : Nat) : Beta (enc (witness n) I) I :=
    exactWitness (Gen.chain (allSlots _ _ a b) (Gen.base h) :
      Passive (enc (witness n) I) (witness 0))
  exact witnessNe (by decide : 0 ≠ 1) (recover ((e 0).trans (e 1).symm)).1

theorem notTag (C : Closed) (i : Nat) (t a b : Closed) :
    ¬ Beta (tag (parent C i t a b) ·ₗ I) I := by
  intro e
  have p : Beta (enc (witness i) I ·ₗ I) (enc I (witness i)) :=
    (Beta.app (unroll _ _).sound .refl).trans (Beta.root.trans
       (by rw [sub,cancel]; exact Beta.root))
  exact notI _ _ (p.symm.trans ((Beta.app (hidden C i t a b).symm .refl).trans e))

theorem notWitness (C : Closed) (i : Nat) (t a b : Closed) (n : Nat) :
    ¬ Beta (parent C i t a b) (witness n) := by
  intro h
  have q : Beta (tag (witness n) ·ₗ I) I := by
    cases n with
    | zero =>
      exact (Beta.app (Beta.app Beta.root .refl) .refl).trans
        ((Beta.app (constApply _ _) .refl).trans (constApply _ _))
    | succ j =>
      apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
      rw [spine, sub]
      exact (Beta.app (Beta.app (constApply _ _) .refl) .refl).trans
        ((Beta.app (constApply _ _) .refl).trans Beta.root)
  exact notTag C i t a b ((Beta.app (Beta.app (Beta.app h .refl) .refl) .refl).trans q)

theorem unique (k : Realizes 1 C) (h : i ≠ j)
    (e : Beta (label C x y) (label C (parent C i t a b) (parent C j u c d))) :
    Beta x (parent C i t a b) ∧ Beta y (parent C j u c d) := by
  rcases (k _ _ _ _).mp e with p|p|⟨n,_,q⟩
  · exact p
  · exact (h (address p.2)).elim
  · rcases q with g|g
    · exact (notWitness _ _ _ _ _ 0 g.1).elim
    · exact (notWitness _ _ _ _ _ 0 g.2).elim

end FrontierResearch.TreeReturn.Codes
