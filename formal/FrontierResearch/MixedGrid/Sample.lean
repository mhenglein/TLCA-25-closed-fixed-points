import FrontierResearch.CycleInputs

/-! A single infinite family of pairs reflects every equality pattern of a finite list of binary observations. -/
namespace FrontierResearch.MixedGrid.Sample
open T
open Injective (box fst snd fstBox sndBox)
open Equations RawChange.Ground EquationStreams

abbrev Raw := Closed × Closed
abbrev Obs := Raw → Raw → Closed
def respects (f : Obs) := ∀ {r : Rel}, Theory r → ∀ {p q a b : Raw},
  r p.1 a.1 → r p.2 a.2 → r q.1 b.1 → r q.2 b.2 → r (f p q) (f a b)

def atIndex (z : Closed) (i : Nat) : Raw := (fst (coord i z),snd (coord i z))

def Reflects (p : Nat → Raw) (f g : Obs) := ∀ i j k l,
  Beta (f (p i) (p j)) (g (p k) (p l)) →
    ∀ w : Nat → Raw, Beta (f (w i) (w j)) (g (w k) (w l))

/-- Four indices need at most four independent inputs. -/
abbrev Pattern := Obs × Obs × Fin 4 × Fin 4 × Fin 4 × Fin 4

def witnessPair (s : Pattern) (u : Fin 4 → Raw) : Raw :=
  let (f,g,i,j,k,l) := s
  (f (u i) (u j),g (u k) (u l))

def Bad (s : Pattern) := ∃ u, ¬ Beta (witnessPair s u).1 (witnessPair s u).2

theorem protect (patterns : List Pattern) :
    ∃ z, ∀ s ∈ patterns, Bad s → ∃ u, Shields z (witnessPair s u).1 (witnessPair s u).2 := by
  classical
  let point (s : Pattern) := if b : Bad s then Classical.choose b else fun _ => (ident,ident)
  let endpoints := (patterns.filter (fun s => decide (Bad s))).map
    (fun s => witnessPair s (point s))
  have diff : ∀ e ∈ endpoints, ¬ Beta e.1 e.2 := by
    intro e m
    obtain ⟨s,g,rfl⟩ := List.mem_map.mp m
    have b : Bad s := of_decide_eq_true (List.mem_filter.mp g).2
    rw [show point s = Classical.choose b by simp [point,b]]
    exact Classical.choose_spec b
  obtain ⟨z,h⟩ := shield endpoints diff
  refine ⟨z,fun s e b => ⟨point s,h (witnessPair s (point s)) ?_⟩⟩
  exact List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨e,decide_eq_true b⟩,rfl⟩

def four := List.ofFn fun k : Fin 4 => k
def patterns (fs : List Obs) : List Pattern :=
  fs.flatMap fun f => fs.flatMap fun g =>
    four.flatMap fun i => four.flatMap fun j =>
      four.flatMap fun k => four.map fun l => (f,g,i,j,k,l)

theorem covers {fs : List Obs} {f g : Obs} (h : f ∈ fs) (j : g ∈ fs) (a b c d : Fin 4) :
    (f,g,a,b,c,d) ∈ patterns fs := by
  have t (i : Fin 4) : i ∈ four := List.mem_ofFn.mpr ⟨i,rfl⟩
  exact List.mem_flatMap.mpr ⟨f,h,List.mem_flatMap.mpr ⟨g,j,
    List.mem_flatMap.mpr ⟨a,t _,List.mem_flatMap.mpr ⟨b,t _,
    List.mem_flatMap.mpr ⟨c,t _,List.mem_map.mpr ⟨d,t _,rfl⟩⟩⟩⟩⟩⟩

def codeAt (i j k a : Nat) : Fin 4 := if a = i then 0 else if a = j then 1 else if a = k then 2 else 3

theorem encode (i j k l : Nat) (w : Nat → Raw) :
    ∃ u : Fin 4 → Raw, u (codeAt i j k i) = w i ∧ u (codeAt i j k j) = w j ∧
      u (codeAt i j k k) = w k ∧ u (codeAt i j k l) = w l := by
  let unpack (s : Fin 4) := if s = 0 then i else if s = 1 then j else if s = 2 then k else l
  have e (a : Nat) (h : a = i ∨ a = j ∨ a = k ∨ a = l) :
      w (unpack (codeAt i j k a)) = w a := by
    unfold codeAt
    split
    · subst a; rfl
    split
    · subst a; rfl
    split
    · subst a; rfl
    have d : a = l := by omega
    subst a; rfl
  exact ⟨fun s => w (unpack s),e _ (by simp),e _ (by simp),e _ (by simp),e _ (by simp)⟩

theorem specialize {f g : Obs} (hf : respects f) (hg : respects g) (z : Closed) (i j k l : Nat)
    (e : Beta (f (atIndex z i) (atIndex z j)) (g (atIndex z k) (atIndex z l)))
    (w : Nat → Raw) : ¬ Shields z (f (w i) (w j)) (g (w k) (w l)) := by
  let n := i+j+k+l+1
  let give : Nat → Closed := fun a => box (w a).1 (w a).2
  let r := Extend z (fill z n give)
  have t : Theory r := generated _
  have h (a : Nat) (lt : a < n) :
      r (atIndex z a).1 (w a).1 ∧ r (atIndex z a).2 (w a).2 := by
    have p := prefixEq z z give lt
    exact ⟨t.chain (t.apply p (hold t _)) (t.base (fstBox _ _)),
      t.chain (t.apply p (hold t _)) (t.base (sndBox _ _))⟩
  obtain ⟨p,q⟩ := h i (by unfold n; omega)
  obtain ⟨a,b⟩ := h j (by unfold n; omega)
  obtain ⟨c,d⟩ := h k (by unfold n; omega)
  obtain ⟨u,v⟩ := h l (by unfold n; omega)
  exact fun safe => safe _ (t.chain (t.flip (hf t p q a b)) (t.chain (t.base e) (hg t c d u v)))

theorem choose (fs : List Obs) (h : ∀ f ∈ fs, respects f) :
    ∃ z, ∀ f ∈ fs, ∀ g ∈ fs, Reflects (atIndex z) f g := by
  obtain ⟨z,s⟩ := protect (patterns fs)
  refine ⟨z,?_⟩
  intro f hf g hg i j k l e w
  let c := codeAt i j k
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,hi,hj,hk,hl⟩ := encode i j k l w
  have b : Bad (f,g,c i,c j,c k,c l) := by
    refine ⟨u,?_⟩
    change ¬ Beta (f (u (codeAt i j k i)) (u (codeAt i j k j)))
      (g (u (codeAt i j k k)) (u (codeAt i j k l)))
    rwa [hi,hj,hk,hl]
  obtain ⟨v,p⟩ := s _ (covers hf hg (c i) (c j) (c k) (c l)) b
  exact specialize (h f hf) (h g hg) z i j k l e (fun a => v (c a)) p

end FrontierResearch.MixedGrid.Sample
