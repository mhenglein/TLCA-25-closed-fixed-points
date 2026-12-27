# Sound.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace DirectMeaning
open FrontierResearch
variable {A B : Type}

def push (env : Nat → T A) : Nat → T (Option A)
 | 0 => T.var none
 | i+1 => ren some (env i)

def read {A : Type} (env : Nat → T A) : Reset.Tree → T A
 | .v _ i => env i
 | .lam _ t => T.lam (read (push env) t)
 | .app _ f x => T.app (read env f) (read env x)

theorem readRen (env : Nat → T A) (f : A → B) (t : Reset.Tree) :
    ren f (read env t) = read (fun i => ren f (env i)) t := by
  induction t generalizing A B with
  | v => rfl
  | app _ _ _ l r => simp only [read,ren,l,r]
  | lam _ _ ih =>
    rw [read,ren,ih,read]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [push,renRen];rfl

theorem readMap (env : Nat → T A) (f : A → T B) (t : Reset.Tree) :
    sub f (read env t) = read (fun i => sub f (env i)) t := by
  induction t generalizing A B with
  | v => rfl
  | app _ _ _ l r => simp only [read,sub,l,r]
  | lam _ _ ih =>
    rw [read,sub,ih,read]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [push,subRen,renSub];rfl

def skip (env : Nat → T A) (n d i : Nat) := env (if i < d then i else i+n)

theorem readLift (env : Nat → T A) (n d : Nat) (t : Reset.Tree) :
    read env (Reset.lift n d t) = read (skip env n d) t := by
  induction t generalizing A d with
  | v => rfl
  | app _ _ _ l r => simp only [Reset.lift,read,l,r]
  | lam _ _ ih =>
    rw [Reset.lift,read,ih,read]
    congr 2
    funext i
    cases i with
    | zero => simp [skip,push]
    | succ i =>
      simp only [skip,Nat.succ_lt_succ_iff,push]
      by_cases c : i < d
      · simp only [c,if_true]
      · simp only [c,if_false]
        rw [Nat.succ_add]

theorem readPut (env : Nat → T A) (w : Reset.Word) (t : Reset.Tree) :
    read env (Reset.put w t) = read env t := by cases t <;> rfl

def splice (env : Nat → T A) (d : Nat) (x : Reset.Tree) (i : Nat) : T A :=
  if i=d then read (skip env d 0) x else env (if i<d then i else i-1)

theorem readSub (env : Nat → T A) (x : Reset.Tree) (b : Reset.Word) (d : Nat)
    (t : Reset.Tree) : read env (Reset.sub x b d t) = read (splice env d x) t := by
  induction t generalizing A d with
  | v w i =>
    simp only [Reset.sub,read,splice]; split
    · rw [readPut,readLift]
    · rfl
  | app _ _ _ l r => simp only [Reset.sub,read,l,r]
  | lam _ _ ih =>
    rw [Reset.sub,read,ih,read]
    congr 2
    funext i
    cases i with
    | zero => simp [splice,push]
    | succ i =>
      simp only [splice,Nat.succ.injEq,Nat.succ_lt_succ_iff,push]
      split
      · rw [readRen]
        congr 1
      · rename_i h
        by_cases c : i < d
        · simp only [c,if_true]
        · obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
          simp only [c, if_false, Nat.add_sub_cancel]

theorem interpret (env : Nat → T A) {x y : Reset.Tree}
    (r : Reset.Red (fun _ => True) x y) : Par (read env x) (read env y) := by
  induction r generalizing A with
  | beta a b f x _ =>
    rw [Reset.fire,readPut,readSub,read,read]
    have eq : sub (plug (read env x)) (read (push env) f) = read (splice env 0 x) f := by
      rw [readMap]
      congr 1
      funext i
      cases i with
      | zero =>
        have es : skip env 0 0 = env := by funext j; simp [skip]
        simp [splice,es,push,sub,plug]
      | succ i => simp [splice,push,cancel]
    rw [← eq]
    exact .root (.refl _) (.refl _)
  | under _ _ ih => exact .lam (ih _)
  | left _ _ _ ih => exact .app (ih env) (.refl _)
  | right _ _ _ ih => exact .app (.refl _) (ih env)

theorem realize {x y : Reset.Tree} (h : Reset.Trace x y) (env : Nat → T A) :
    ∃ src : Nat → T A, Red (read src x) (read env y) := by
  induction h generalizing env with
  | refl => exact ⟨env,.refl⟩
  | rename n d _ ih => rw [readLift];exact ih _
  | supply a w d _ ih => rw [readSub];exact ih _
  | prefixWord w _ ih => rw [readPut];exact ih _
  | inside _ r ih =>
    obtain ⟨src,old⟩ := ih env
    exact ⟨src,old.trans (.step (interpret env r) .refl)⟩

theorem directInstance {x y : Reset.Tree} {tag : Nat}
    (mark : Reset.AtRoot tag x y) (live : Reset.Via (Reset.root y) [] tag)
    (env : Nat → Closed) :
    ∃ src : Nat → Closed, Red (read src x) (read env y) :=
  realize (mark live) env
#print axioms interpret
#print axioms directInstance
end DirectMeaning

```
