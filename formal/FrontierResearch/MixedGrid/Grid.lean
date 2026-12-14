import FrontierResearch.MixedGrid.Support

/-! One family separates source orbits, excludes real data at every mixed input and distinguishes the two growth cases. -/
namespace FrontierResearch.MixedGrid.Grid
open T Slots Projection SwapLabels
open Injective (boxCongr)
open Sample Graph Cells Support RawChange.Ground
local infixl:70 " ·ₗ " => T.app

variable {C H : Closed} {p : Nat → Raw}

def original (C : Closed) : Obs := fun a _ => dataAt C a
def Free (C : Closed) (p : Nat → Raw) :=
  (∀ i j, Beta (dataAt C (p i)) (dataAt C (p j)) → i = j) ∧
  (∀ i j, ¬ Beta (dataAt C (p i)) (L ·ₗ dataAt C (p j)))

def Outside (C : Closed) (p : Nat → Raw) :=
  ∀ i j, ¬ InRange C (enc (name C (p i)) (name C (p j)))

theorem originalTransport (C : Closed) : respects (original C) :=
  fun {_} t {_ _ _ _} e f _ _ => slots t (labels t e f) (labels t f e)

theorem free (r : Realizes 1 C)
    (u : Reflects p (original C) (original C))
    (v : Reflects p (original C) (invert (original C))) : Free C p := by
  obtain ⟨x,y,d⟩ := proper r
  let a : Raw := (x,y)
  constructor
  · intro i j e
    apply Classical.byContradiction
    intro ne
    have k := u i i j j e (fun n => if i = n then a else a.swap)
    simp only [if_true,eq_self,if_neg ne] at k
    exact d (recover k).1
  · intro i j e
    have k := v i i j j e (fun _ => a)
    exact d (recover (k.trans (swap _ _))).1

theorem outside (r : Realizes 1 C) (t : Free C p) : Outside C p := by
  intro i j e
  obtain ⟨a,b,u⟩ := rangeIff.mp e
  obtain ⟨x,y⟩ := recover u
  apply t.2 i j
  have step : Beta (dataAt C (p j)) (out C b a) := encCongr y (SwapLabels.reverse r y)
  exact (encCongr x (SwapLabels.reverse r x)).trans (exchange step).symm

def Separated (C H : Closed) (p : Nat → Raw) :=
  ∀ i j k, ¬ Beta (Grid C H p i j) (dataAt C (p k)) ∧
    ¬ Beta (Grid C H p i j) (L ·ₗ dataAt C (p k))

def Repeats (C H : Closed) :=
  (∀ x, Beta (result C H x x) (dataAt C x)) ∨
  (∀ x, Beta (result C H x x) (L ·ₗ dataAt C x))

theorem separated (a : ¬ Repeats C H)
    (u : Reflects p (result C H) (original C))
    (v : Reflects p (result C H) (invert (original C))) : Separated C H p := by
  intro i j k
  exact ⟨fun e => a (.inl (fun x => u i j k k e (fun _ => x))),
    fun e => a (.inr (fun x => v i j k k e (fun _ => x)))⟩

theorem achieves (h : Corrects C H) (e : Repeats C H) : ∃ J, Single C J := by
  have good (x : Closed) := (h.1 _ _).transport (unaryApply H ident x)
  have hit (x : Raw) : Beta (unary H ident ·ₗ name C x) (result C H x x) :=
    (unaryApply _ _ _).trans (Beta.app .refl (boxCongr .refl (identFixed _)))
  rcases e with e | e
  · exact ⟨_,good,fun a b => (hit (a,b)).trans (e (a,b))⟩
  · refine ⟨after (unary H ident),fun x => (involution (good x)).1.transport (afterApply _ _),?_⟩
    intro a b
    exact (afterApply _ _).trans ((Beta.app .refl ((hit (a,b)).trans (e (a,b)))).trans
      (involution (onRange C a b)).2)

def Cases (C H : Closed) (p : Nat → Raw) :=
  LeftOnly C H ∨ RightOnly C H ∨ Square C H p

structure Certificate (C H : Closed) (p : Nat → Raw) : Prop where
  base : Free C p
  off : Outside C p
  independent : Oriented C H p
  count : Cases C H p
  space : ¬ Repeats C H → Separated C H p

def probes (C H : Closed) := [result C H,invert (result C H),original C,invert (original C)]

theorem probesOk (C H : Closed) : ∀ b ∈ probes C H, respects b := by
  intro b m
  simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact transport _ _
  · exact mirror (transport _ _)
  · exact originalTransport _
  · exact mirror (originalTransport _)

theorem readback (r : Realizes 1 C) (h : Corrects C H)
    (t : ∀ f ∈ probes C H, ∀ g ∈ probes C H, Reflects p f g) : Certificate C H p := by
  let f := result C H
  let g := original C
  have b := free r (t g (by simp [probes,g]) g (by simp [probes,g]))
    (t g (by simp [probes,g]) (invert g) (by simp [probes,g]))
  have d := t f (by simp [probes,f]) f (by simp [probes,f])
  refine ⟨b,outside r b,oriented r h (t f (by simp [probes,f]) (invert f) (by simp [probes,f])),?_,
    fun a => separated a (t f (by simp [probes,f]) g (by simp [probes,g]))
      (t f (by simp [probes,f]) (invert g) (by simp [probes,g]))⟩
  by_cases a : LeftOnly C H
  · exact .inl a
  by_cases v : RightOnly C H
  · exact .inr (.inl v)
  exact .inr (.inr (square r (onPairs h) a v d))

theorem grid (r : Realizes 1 C) (h : Corrects C H) : ∃ z, Certificate C H (atIndex z) := by
  obtain ⟨z,t⟩ := Sample.choose _ (probesOk C H)
  exact ⟨z,readback r h t⟩

theorem noSingle (r : Realizes 1 C) (h : Corrects C H) (s : ¬ ∃ S, Partner C S) :
    ∃ p, Free C p ∧ Outside C p ∧ Oriented C H p ∧ Square C H p ∧ Separated C H p := by
  obtain ⟨z,k⟩ := grid r h
  have a : ¬ Repeats C H := fun e => by
    obtain ⟨_,u⟩ := achieves h e
    exact s (getPartner u)
  refine ⟨_,k.base,k.off,k.independent,?_,k.space a⟩
  rcases k.count with b | b | b
  · exact (s (getPartner (scalarLeft h b))).elim
  · exact (s (getPartner (scalarRight h b))).elim
  · exact b

end FrontierResearch.MixedGrid.Grid
