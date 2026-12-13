import FrontierResearch.PairedReturn.Descent

/-! The obstruction needs membership at one off-image input
    and two tests on encodings of normal data. There is no kernel hypothesis. -/
namespace FrontierResearch.PairedReturn.Obstruction
open T Slots Marks Read Descent
open TwoClasses.Return TwoClasses.Range TwoClasses.Gate TwoClasses.Data
open Injective (box)
open Stages (classifier Listed)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {K M N R X u v : Closed} {i j n : Nat}

/-- On this list non-diagonal inputs need only be bounded pairs of
    witnesses. No requirement to hit all pairs, or to realize a kernel. -/
def Bounded (s : Stages.Data) (n : Nat) :=
  ∀ X, Listed s X → (∃ u, Beta X (box u u)) ∨
    ∃ i j, i ≤ n ∧ j ≤ n ∧ Beta X (box (witness i) (witness j))

theorem cleanOfBounded (b : Bounded s n) : Clean s := by
  intro X Y l h
  rcases b Y l with ⟨z,t⟩ | ⟨i,j,_,_,t⟩
  · obtain ⟨p,q⟩ := boxMeet (h.change .refl t)
    have a := witnessMeet (i := 2) q
    exact pairNotWitness _ _ _ (witnessMeet ((p.change .refl a).symm))
  · have p := (boxMeet (h.change .refl t)).1
    exact pairNotWitness _ _ i (witnessMeet p.symm)

theorem offOfClean (e : Clean s) : Off s := by
  intro X l
  exact e X l ⟨_,_,.refl,.refl,.refl _⟩

theorem offProbe (b : Bounded s n) (l : n < i) :
    Trace.Off s (box (witness 0) (witness i)) := by
  intro X g h
  rcases b X g with ⟨z,t⟩ | ⟨j,k,_,w,t⟩
  · obtain ⟨p,q⟩ := boxMeet (h.change .refl t)
    have d := witnessDistinct _ _ ((witnessMeet p).symm.trans (witnessMeet q))
    omega
  · have p := (boxMeet (h.change .refl t)).2
    have d := witnessDistinct _ _ (witnessMeet p)
    omega

def probe (s : Stages.Data) (K : Closed) (i : Nat) :=
  datum (classifier s) K (witness 0) (witness i)

theorem readProbe (b : Bounded s n) (l : n < i)
    (h : Meet (probe s K i) (datum (classifier s) K u v)) :
    Beta u (witness 0) ∧ Beta v (witness i) := by
  have r := dataMeet (cleanOfBounded b) h
  have t := (boxMeet (boxMeet r).1).1
  have p := boxMeet (Trace.recover (offProbe b l) t)
  exact ⟨witnessMeet p.1,witnessMeet p.2⟩

def test : Closed := enc ident ident

theorem atTest (b : Bounded s n) (l : n < i)
    (a : Beta (R ·ₗ test) (datum (classifier s) K u v))
    (f : Fixed R (probe s K i)) : Beta v (witness i) :=
  (readProbe b l ((inputs R _ _).change f a)).2

theorem noRetraction (b : Bounded s n) (R K : Closed)
    (a : ∃ u v, Beta (R ·ₗ test) (datum (classifier s) K u v))
    (f : Fixed R (probe s K (n+1))) (g : Fixed R (probe s K (n+2))) : False := by
  obtain ⟨_,_,t⟩ := a
  have d := witnessDistinct _ _ ((atTest b (by omega) t f).symm.trans (atTest b (by omega) t g))
  omega

def target (s : Stages.Data) (K u v : Closed) :=
  gate (classifier s) K ·ₗ datum (classifier s) K u v

def Hit (s : Stages.Data) (K M : Closed) (i : Nat) :=
  Beta (M ·ₗ probe s K i) (target s K (witness 0) (witness i))

theorem hitTest (b : Bounded s n) (l : n < i)
    (a : Beta (M ·ₗ test) (target s K u v)) (f : Hit s K M i) :
    Beta v (witness i) :=
  (readProbe b l (gateMeet (cleanOfBounded b) ((inputs M _ _).change f a))).2

/-- In the whole tail of unlisted probes at most one can succeed. -/
theorem atMostOne (b : Bounded s n)
    (a : ∃ u v, Beta (M ·ₗ test) (target s K u v))
    (l : n < i) (r : n < j) (f : Hit s K M i) (g : Hit s K M j) : i = j := by
  obtain ⟨_,_,t⟩ := a
  exact witnessDistinct _ _ ((hitTest b l t f).symm.trans (hitTest b r t g))

def First (s : Stages.Data) (K M : Closed) :=
  (∀ X, ∃ u v, Beta (M ·ₗ X) (target s K u v)) ∧
    ∀ u v, Beta (M ·ₗ datum (classifier s) K u v) (target s K u v)

def Paired (s : Stages.Data) (K M N : Closed) :=
  (∀ X, ∃ u v, Beta (M ·ₗ X) (target s K u v) ∧ Beta (N ·ₗ X) (target s K v u)) ∧
    ∀ u v, Beta (M ·ₗ datum (classifier s) K u v) (target s K u v)

theorem noFirst (b : Bounded s n) (K M : Closed) : ¬ First s K M := by
  rintro ⟨a,f⟩
  have d := atMostOne (i := n+1) (j := n+2) b (a test) (by omega) (by omega)
    (f _ _) (f _ _)
  omega

theorem noPaired (b : Bounded s n) (K M N : Closed) : ¬ Paired s K M N := by
  rintro ⟨a,f⟩
  refine noFirst b K M ⟨?_,f⟩
  intro X
  obtain ⟨u,v,e,_⟩ := a X
  exact ⟨u,v,e⟩

end FrontierResearch.PairedReturn.Obstruction
