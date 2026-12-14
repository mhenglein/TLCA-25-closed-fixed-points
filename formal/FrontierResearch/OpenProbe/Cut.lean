import FrontierResearch.OpenProbe.Cancel
import FrontierResearch.DuplicationGroups.Context
import FrontierResearch.Tail

/-! Compare two values of a free variable at one ending term.
    The marked recursive calls in that term need not disappear. -/
namespace FrontierResearch.OpenProbe.Cut
open T Factor BohmSeed Bohm Recurrence Probes Tail
open Injective (it)
open DuplicationGroups.Context (readPackOpen)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B D : Type} {e : Program} {i : Nat} {f : A → B} {g : Nat → B}
variable {m : T A} {l : T B} {F X : Closed}

/-- If two assignments agree on the marked calls, equality of the
    unmarked substitutions suffices. No absence test on subterms. -/
theorem compare (h : Track e i f g m l) (s t : B → T D)
    (a : ∀ n, s (g n) = t (g n))
    (b : sub (s ∘ f) m = sub (t ∘ f) m) : sub s l = sub t l := by
  induction h generalizing D with
  | token n => exact a n
  | sym => exact b
  | ap _ _ u v =>
    rw [sub,sub] at b
    rw [sub,sub,u s t a (app.inj b).1,v s t a (app.inj b).2]
  | abs _ ih =>
    rw [sub,sub] at b
    rw [sub,sub]
    apply congrArg lam
    apply ih
    · intro n
      simp only [up,Function.comp_apply,a]
    · have w {L R : Type} (f : L → R) (p : R → T D) : (up p ∘ Option.map f) = up (p ∘ f) := by
        funext x
        cases x <;> rfl
      rw [w,w]
      exact lam.inj b

theorem power (F : Closed) (i n : Nat) (u : T A) :
    Beta (trunc F i n u) (it (closedIn F) (n+1) u) := by
  induction n with
  | zero =>
    unfold trunc readSeed
    exact (Beta.app (.app (constApply (openPack u) _) .refl) .refl).trans
      (readPackOpen F u)
  | succ n ih =>
    have p (m : T A) : layer (compile F) i m = const (openPack (readSeed F i m)) := by
      simp only [layer,emit,openPack,readSeed,closedIn,dataTerm,ren,renFold,tagRen]
      rfl
    unfold trunc
    rw [nest,p]
    exact (Beta.app (.app (constApply _ _) .refl) .refl).trans
      ((readPackOpen F _).trans (.app .refl ih))

def labels (F : Closed) (i n : Nat) (u v : T A) : Option Nat → T A
  | none => v
  | some d => nest (compile F) i (openPack u) (n-d)

theorem chain (F : Closed) (i n : Nat) (u v : T A) :
    Chain (compile F) i some (labels F i n u v) n :=
  nestChain _ _ _ (Nat.le_refl n)

theorem start (F : Closed) (i : Nat) (s : T Unit) :
    Track (compile F) i (fun _ => none) some (closedIn (sol F i) ·ₗ s)
      (readSeed F i (var (some 0)) ·ₗ ren (fun _ => none) s) := by
  have d := (tracked F i).rename (u := (Empty.elim : Empty → Unit)) (v := some)
    (f' := fun _ => none) (g' := some) (fun x => nomatch x) (fun _ => rfl)
  rw [renAsSub some,readSeedSub] at d
  exact .ap d (Track.plain s)

theorem input (F : Closed) (i n : Nat) (s : T Unit) (u v : T A) :
    Beta (sub (labels F i n u v) (readSeed F i (var (some 0)) ·ₗ ren (fun _ => none) s))
      (it (closedIn F) (n+1) u ·ₗ sub (fun _ => v) s) := by
  rw [sub,readSeedSub,sub,subRen]
  exact .app (power F i n u) .refl

/-- Keep a closed observer around the whole comparison. The final expression
    may still contain marks of arbitrary depths. -/
theorem observed {s : T Unit} {i : Nat} {H : Closed}
    (h : Beta (closedIn H ·ₗ (closedIn (sol F i) ·ₗ s)) (closedIn X)) :
    ∃ n : Nat, ∀ {D : Type} (u v w : T D),
      Beta (closedIn H ·ₗ (it (closedIn F) (n+1) u ·ₗ sub (fun _ => v) s))
        (closedIn H ·ₗ (it (closedIn F) (n+1) u ·ₗ sub (fun _ => w) s)) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨Y,_,rfl⟩ := unrename X q
  have o : Track (compile F) i (fun (_ : Unit) => none) some (closedIn H) (closedIn H) := by
    have a : Track (compile F) i (fun (_ : Unit) => none) some (closedIn H)
        (ren (fun _ => none) (closedIn H)) := Track.plain _
    rw [renAsSub (fun _ => none),closedSub] at a
    exact a
  obtain ⟨_,r,n,k⟩ := (o.ap (start F i s)).red p
  refine ⟨n,?_⟩
  intro D u v w
  have replay (x : T D) := k _ (chain F i n u x)
  simp only [sub,closedSub] at replay
  have a := (Beta.app .refl (input F i n s u v).symm).trans (replay v)
  have b := (Beta.app .refl (input F i n s u w).symm).trans (replay w)
  have c := compare r (labels F i n u v) (labels F i n u w) (fun _ => rfl) (by
    change sub _ (closedIn Y) = sub _ (closedIn Y)
    rw [closedSub,closedSub])
  rw [c] at a
  exact a.trans b.symm

theorem identityStep (x : T A) : Beta (closedIn ident ·ₗ x) x := Beta.root

/-- If the result of applying the chosen fixed point to s(z) loses z,
    one finite power already forgets z at every replacement u. -/
theorem transfer {s : T Unit} {i : Nat}
    (h : Beta (closedIn (sol F i) ·ₗ s) (closedIn X)) :
    ∃ n : Nat, ∀ {D : Type} (u v w : T D),
      Beta (it (closedIn F) (n+1) u ·ₗ sub (fun _ => v) s)
        (it (closedIn F) (n+1) u ·ₗ sub (fun _ => w) s) := by
  obtain ⟨n,a⟩ := observed (H := ident) ((identityStep _).trans h)
  exact ⟨n,fun u v w => (identityStep _).symm.trans ((a u v w).trans (identityStep _))⟩

end FrontierResearch.OpenProbe.Cut
