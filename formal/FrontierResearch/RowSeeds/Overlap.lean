import FrontierResearch.RowSeeds.Trace

/-! If the two markings overlap, a changed parameter in the right
    half supplies a new call. A change in the left half selects its row. -/
namespace FrontierResearch.RowSeeds.Overlap
open T Factor BohmSeed Bohm Spectrum Forests Three Call Trace
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {X Y Z : Type} {A B Q U V W : Closed} {i j : Nat}
variable {m l r n p q : T X}

theorem wrapTriple (h : Triple A B m l r) :
    Triple A B (Call.shell m) (Call.shell l) (Call.shell r) :=
  Triple.bind ((Triple.bind ((same (var none)).ap (h.renamed some))).renamed some)

theorem closedTriple (h : Triple A B U V W) :
    Triple A B (closedIn U : T X) (closedIn V) (closedIn W) := h.renamed Empty.elim

/-- Before the edit the two independently reduced copies still specify A. -/
theorem before (f : Fixed (Q ·ₗ A) A) (b : Beta (pick (prog Q) i A) A)
    (u : Beta U A) (v : Beta V A) :
    Beta (both (prog Q) i (closedIn U : T X) (closedIn V)) (shell (closedIn A)) := by
  have w := (Beta.app (Beta.app (.refl (m := Q)) u) ((pickCongr (prog Q) i v).trans b)).trans f
  exact (mixedOpen Q U V i).trans (shellBeta (weaken w Empty.elim))

theorem editOne (f : Fixed (Q ·ₗ A) A) (b : Beta (pick (prog Q) i A) A)
    (h : Edit (prog Q) i A B m l) : Triple A B m m l := by
  induction h with
  | @mark D _ _ u v =>
    have g := (before (X := D) f b u v).symm
    exact (wrapTriple second).along g g .refl
  | sym => exact same _
  | ap _ _ ih jh => exact ih.ap jh
  | bind _ ih => exact ih.bind

theorem atParameter (f : Fixed (Q ·ₗ A) A) (b : Beta (pick (prog Q) i A) A)
    (u : Beta U A) (h : Edit (prog Q) i A B U V) : Triple A B A A V :=
  (editOne f b h).along u u .refl

/-- A tag meets the test if its selected output leaves room for the other edit. -/
def Safe (Q A B : Closed) (i : Nat) :=
  ∀ x, Reach A B x → Room A B (pick (prog Q) i x)

theorem overlap (r : Reverse Q A B) (g : ¬ AllCounts) (d : i ≠ j)
    (ok : Safe Q A B i) (u : Beta U A) (v : Beta V A)
    (k : Edit (prog Q) j A B (both (prog Q) i (closedIn U) (closedIn V)) m) :
    Triple A B (both (prog Q) i (closedIn U) (closedIn V)) (shell (closedIn B)) m := by
  obtain ⟨x,y,a,b,rfl⟩ := k.across d
  have fa := (r.1.2 A).mpr (.inl .refl)
  have fb := (r.1.2 B).mpr (.inr .refl)
  have h := (anchor r g j).1
  have px := atParameter fa h u a
  have py := atParameter fa h v b
  have right := room (ok y (reach py))
  have w := (((same Q).ap px).ap right).along fa fb .refl
  exact (wrapTriple (closedTriple w)).along (before fa (anchor r g i).1 u v).symm .refl
    (mixedOpen _ _ _ _).symm

theorem overlay (rev : Reverse Q A B) (g : ¬ AllCounts) (d : i ≠ j)
    (a : Safe Q A B i) (b : Safe Q A B j)
    (h : Edit (prog Q) i A B m l) (k : Edit (prog Q) j A B m r) : Triple A B m l r := by
  induction h with
  | mark u v => exact overlap rev g d a u v k
  | sym => cases k; exact same _
  | bind _ ih =>
    cases k with
    | bind v => exact (ih v).bind
  | ap h t ih jh =>
    cases k with
    | mark u v => exact (overlap rev g (Ne.symm d) b u v (.ap h t)).turn
    | ap x y => exact (ih x).ap (jh y)

/-- Two successful tags give all counts. Their safe outputs need not agree. -/
theorem twoTags (rev : Reverse Q A B) (d : i ≠ j)
    (a : Safe Q A B i) (b : Safe Q A B j) : AllCounts := by
  apply Classical.byContradiction
  intro g
  have fa := (anchor rev g i).1
  have fb := (anchor rev g j).1
  have fixed := (rev.1.2 B).mpr (.inr .refl)
  obtain ⟨_,u,v⟩ := churchRosser.mp (fa.trans fb.symm)
  obtain ⟨_,t,w⟩ := marked fixed u
  obtain ⟨_,q,z⟩ := marked fixed v
  exact g (count rev ((overlay rev g d a b t q).along (u.sound.symm.trans fa) w z))

end FrontierResearch.RowSeeds.Overlap
