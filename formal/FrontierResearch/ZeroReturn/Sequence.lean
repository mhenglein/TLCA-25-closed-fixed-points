import FrontierResearch.ZeroReturn.Returns

/-! A single sequence works for *every* trial. This existence proof uses
    classical choice. It makes no effectiveness assertion for the sequence. -/
namespace FrontierResearch.ZeroReturn.Sequence
open T Data D Histories Factor OpenLabels.Wait
open _root_.FrontierResearch.ZeroReturn.Probes
open Returns
local infixl:70 " ·ₗ " => T.app
variable {n i j : Nat} {x y a b : Closed} {P : Closed → Prop}

def Proper (P : Closed → Prop) :=
  Histories.Search P ∧ ∃ y, ∀ x, Beta x y → ¬ P x

theorem litZero {d : D} (e : Beta (lit d) (lit z)) : d = z := by
  cases d with
  | z => rfl
  | p a b =>
    let F := const (const (witness 1))
    have t := (onZ (witness 0) F).symm.trans ((Beta.app (Beta.app e.symm .refl) .refl).trans
      (onP a b _ _))
    exact (SwapLabels.witnessNe (i := 0) (j := 1) (by decide)
      (t.trans ((Beta.app (constApply _ _) .refl).trans (constApply _ _)))).elim

def prog (i : Nat) := Interpret.term (listing.decode (listing.word i))
def accepts (i : Nat) (x : Closed) :=
  ∃ s, Beta (prog i ·ₗ lit (p (syntaxOf x) s)) (lit z)

/-- Coverage in one direction suffices. The enumeration may also contain
    predicates for which no search proof is available. -/
theorem compiled (s : Histories.Search P) : ∃ i, P = accepts i := by
  obtain ⟨f,k,c⟩ := s
  obtain ⟨F,h⟩ := buildSound k
  obtain ⟨d,r⟩ := Interpret.covers F
  obtain ⟨i,b⟩ := listing.covers d
  have l : Beta (prog i) F := by unfold prog; rw [b]; exact r
  have t (x : Closed) (s : D) :
      Beta (prog i ·ₗ lit (p (syntaxOf x) s)) (lit (f (syntaxOf x) s)) :=
    (Beta.app l .refl).trans (h _)
  refine ⟨i,?_⟩
  funext x
  apply propext
  rw [c]
  constructor
  · rintro ⟨s,e⟩
    exact ⟨s,by rw [← e]; exact t _ _⟩
  · rintro ⟨s,e⟩
    exact ⟨s,litZero ((t _ _).symm.trans e)⟩

theorem appendTest (s : Histories.Search P) (y : Closed) :
    Histories.Search (fun g => P (g ·ₗ y)) := by
  obtain ⟨f,k,c⟩ := s
  exact ⟨fun x d => f (p x (syntaxOf y)) d,
    k.two (.pair (.left .input) (.fixed _)) (.right .input),fun g => c _⟩

def challenge (n i : Nat) (g : Closed) :=
  Proper (accepts i) ∧ accepts i (g ·ₗ witness n)

theorem avoid (n i : Nat) : Search.Avoid (challenge n i) := by
  by_cases ok : Proper (accepts i)
  · obtain ⟨s,y,e⟩ := ok
    apply Search.weakenTest (P := fun g => accepts i (g ·ₗ witness n))
    · exact Search.avoidable (appendTest s _) (const y) (fun _ k =>
        e _ ((Beta.app k .refl).trans (constApply _ _)))
    · exact fun _ h => h.2
  · exact Search.weakenTest (Search.avoidable emptySearch ident (fun _ _ => id))
      (fun _ h => ok h.1)

theorem stage (n : Nat) : ∃ g, OpenLabels.Wait.Zero g ∧
    ∀ i ≤ n, Proper (accepts i) → ¬ accepts i (g ·ₗ witness n) := by
  have s := Search.finite (Tst := challenge n) (List.range (n+1)) (fun i _ => avoid n i)
  obtain ⟨g,h,k⟩ := Search.zeroMiss s
  exact ⟨g,h,fun i t a b => k ⟨i,List.mem_range.mpr (by omega),a,b⟩⟩

theorem cancelBoth (s : OpenLabels.Wait.Zero x) (t : OpenLabels.Wait.Zero y)
    (e : Beta (x ·ₗ a) (y ·ₗ b)) : Beta x y ∧ Beta a b := by
  obtain ⟨_,u,v⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,l,m⟩ := finalArg s u
  obtain ⟨_,_,p,r,q⟩ := finalArg t v
  obtain ⟨rfl,rfl⟩ := app.inj p
  exact ⟨l.sound.trans r.sound.symm,m.sound.trans q.sound.symm⟩

def Separate (w : Nat → Closed) :=
  ∀ i j, (Beta (probe (w i)) (probe (w j)) ∨
    Beta (probe (w i)) (Slots.L ·ₗ probe (w j))) → i = j

def Universal (w : Nat → Closed) :=
  (∀ i, OpenLabels.Wait.Zero (w i)) ∧ Separate w ∧
    ∀ P, Proper P → ∃ N, ∀ i ≥ N, ¬ P (w i)

theorem sequence : ∃ w, Universal w := by
  let g := fun i => Classical.choose (stage i)
  have h (i : Nat) := Classical.choose_spec (stage i)
  let w := fun i => g i ·ₗ witness i
  have z (i : Nat) : OpenLabels.Wait.Zero (g i) := (h i).1
  have k (i : Nat) : OpenLabels.Wait.Zero (w i) := slotZero (z i) _
  refine ⟨w,k,?_,?_⟩
  · intro i j e
    have f : Beta (w i) (w j) := by
      rcases e with e | e
      · exact (cancelBoth (k i) (k j) (Slots.recover e).1).1
      · exact (cancelBoth (k i) (k j) (Slots.recover (e.trans (Slots.swap _ _))).1).1
    exact witnessDistinct _ _ (cancelBoth (z i) (z j) f).2
  · intro P p
    obtain ⟨i,rfl⟩ := compiled p.1
    exact ⟨i,fun j b => (h j).2 _ b p⟩

variable {w : Nat → Closed} {t : Trial} {l : List Trial}

/-- Failure to answer some slot forces the eventual loss of both
    orientations, even though the two tests can have different misses. -/
theorem eventual (k : Universal w) (m : ¬ AllSlots t) :
    ∃ N, ∀ i ≥ N, ¬ Pass t (w i) := by
  have g (u : Trial) (a : ¬ AllSlots u) : Proper (Hit u) := by
    unfold AllSlots at a
    obtain ⟨p,e⟩ := Classical.not_forall.mp a
    obtain ⟨q,f⟩ := Classical.not_forall.mp e
    exact ⟨hitTest u,Injective.box p q,fun _ b h => f (change ((cong b).trans (cover _ _)) h)⟩
  obtain ⟨j,a⟩ := k.2.2 _ (g t m)
  obtain ⟨h,b⟩ := k.2.2 _ (g (turn t) (fun e => m ((allTurn t).mp e)))
  exact ⟨max j h,fun i r p => p.elim (a i (by omega))
    (fun e => b i (by omega) ((turnIff _ _).mpr e))⟩

theorem offData (k : Universal w) {C : Closed} (r : SwapLabels.Realizes (n+1) C) :
    ∃ N, ∀ i ≥ N, ¬ _root_.FrontierResearch.ZeroReturn.Probes.Data C (w i) := by
  refine k.2.2 _ ⟨dataTest C,Injective.box (SwapLabels.rep C (0 : Fin (n+2)))
    (SwapLabels.rep C (1 : Fin (n+2))),?_⟩
  intro x e h
  exact mixed r (Projection.InRange.transport h ((cong e).trans (cover _ _)).symm)

def Often (w : Nat → Closed) (l : List Trial) :=
  ∀ N, ∃ i ≥ N, ∃ t ∈ l, Pass t (w i)

theorem oftenIff (k : Universal w) : Often w l ↔ ∃ t ∈ l, AllSlots t := by
  constructor
  · intro o
    apply Classical.byContradiction
    intro a
    have miss : ∀ t ∈ l, ¬ AllSlots t := fun t h b => a ⟨t,h,b⟩
    have e : ∃ N, ∀ i ≥ N, ∀ t ∈ l, ¬ Pass t (w i) := by
      clear a o
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons t l ih =>
        obtain ⟨j,f⟩ := eventual (t := t) k (miss _ (by simp))
        obtain ⟨h,g⟩ := ih (fun u b => miss u (by simp [b]))
        refine ⟨max j h,?_⟩
        intro i r u m
        rcases List.mem_cons.mp m with rfl | v
        · exact f i (by omega)
        · exact g i (by omega) u v
    obtain ⟨N,h⟩ := e
    obtain ⟨i,r,t,b,p⟩ := o N
    exact h i r t b p
  · rintro ⟨t,h,e⟩ N
    exact ⟨N,Nat.le_refl _,t,h,.inl (e _ _)⟩

theorem criterion (k : Universal w) (C : Closed) (r : SwapLabels.Realizes n C) :
    (∃ U V, Projection.Laws C U V) ↔
      ∃ U V, First ⟨C,U,V⟩ ∧ Often w [⟨C,U,V⟩] := by
  constructor
  · rintro ⟨U,V,f⟩
    exact ⟨U,V,f.2,fun N => ⟨N,Nat.le_refl _,_,List.mem_singleton_self _,.inl (f.1 _)⟩⟩
  · rintro ⟨U,V,f,h⟩
    obtain ⟨t,m,s⟩ := (oftenIff k).mp h
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,global (t := ⟨C,U,V⟩) r f s⟩

end FrontierResearch.ZeroReturn.Sequence
