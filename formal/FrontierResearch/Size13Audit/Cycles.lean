import FrontierResearch.FastestPoint.Development
import FrontierResearch.FiniteSections.Tag
import FrontierResearch.Guard
open FrontierResearch T Factor BohmSeed Bohm Probes Generator Relevant
open Recurrence Directed.Budget FastestPoint.Development
open Injective (it)
/- The three specific size-13 cases of issue 162, from the complete Lean
   block in reviews/unreadable-cycles.md at d98f78bd208e63eb2c237f001de4500ba6be394b.
   This proves infinitude for those inputs. The general spectrum and the
   exhaustiveness of the census remain outside this check. -/
namespace FrontierResearch.Size13Audit.Cycles
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n : T A} {s : A → T B} {e : Program} {i j : Nat}
abbrev Body := T (Option Empty)
def Flat (s : A → T B) : Prop := ∀ x, absHead (s x) = false

theorem flatUp (f : Flat s) : Flat (up s) := by
  rintro (_ | y)
  · rfl
  · have w := f y
    simp only [up]
    cases h : s y <;> rw [h] at w <;> exact w

theorem devFill (m : T A) (f : Flat s) :
    dev (sub s m) = sub (fun a => dev (s a)) (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam m ih =>
    have g : (fun a => dev (up s a)) = up (fun a => dev (s a)) := by
      funext a
      cases a with
      | none => rfl
      | some a => exact devRen (s a) some
    rw [sub,dev,dev,sub,ih (flatUp f),g]
  | app l r a b =>
    have k := a f
    cases l with
    | var x =>
      change dev (s x ⋅ₗ sub s r) = dev (s x) ⋅ₗ _
      rw [← b f]
      have h := f x
      cases e : s x <;> rw [e] at h <;> first | rfl | cases h
    | app p q =>
      simp only [dev,sub] at k ⊢
      rw [k,b f]
    | lam d =>
      rw [sub,sub,dev,dev,contractSub]
      have l := T.lam.inj k
      rw [b f,l]

theorem cofinal (u : Nat → T A) (a : ∀ i, Red (dev (u i)) (u (i+1)))
    {t : T A} (d : Red (u 0) t) : ∃ n, Red t (u n) := by
  obtain ⟨n,r⟩ := count d
  suffices ∀ k j, Compare k (u j) t → Red t (u (j+k)) from
    ⟨_,this n 0 ⟨t,r,.refl⟩⟩
  intro k
  induction k with
  | zero =>
    rintro j ⟨_,b,c⟩
    cases b
    exact c
  | succ k ih =>
    rintro j ⟨w,b,c⟩
    cases b with
    | more l p =>
      rw [show j+(k+1)=j+1+k by omega]
      exact ih _ ((Compare.left (show Compare k _ t from ⟨w,p,c⟩))
        ((Red.step (finish l) .refl).trans (a j)))

theorem redSub {s t : A → T B} (m : T A) (e : ∀ x, Red (s x) (t x)) :
    Red (sub s m) (sub t m) := by
  induction m generalizing B with
  | var x => exact e x
  | app _ _ l r => exact .app (l e) (r e)
  | lam _ ih =>
    apply Red.lam
    apply ih
    rintro (_ | y)
    · exact .refl
    · exact renameRed (e y) some

def nestB (b : Body) (x : T A) : Nat → T A
  | 0 => x
  | n+1 => sub (fun _ => nestB b x n) b

structure Returns (b : Body) : Prop where
  flat : absHead b = false
  live : Uses none b
  reset : Red (dev b) b

variable {b : Body} {x y : T A}

theorem flatNest (h : Returns b) (q : absHead x = false) (n : Nat) :
    absHead (nestB b x n) = false := by
  induction n with
  | zero => exact q
  | succ n ih =>
    rw [nestB]
    have l := h.flat
    generalize nestB b x n = t at ih ⊢
    cases v : b <;> rw [v] at l <;> first | rfl | exact ih | cases l

theorem nextNest (h : Returns b) (q : absHead x = false)
    (a : Red (dev x) y) (n : Nat) :
    Red (dev (nestB b x n)) (nestB b y n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [nestB,nestB,devFill b (fun _ => flatNest h q n)]
    exact (subRed _ h.reset).trans (redSub b (fun _ => ih))

theorem repeatNest (b : Body) (x : T A) (n : Nat) :
    nestB b (nestB b x 1) n = nestB b x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nestB,ih]; rfl

theorem recurrent (h : Returns b) (x : A) (n : Nat) :
    Recurrent (nestB b (var x) n) := by
  intro z d
  have l := nextNest (x := var x) (y := var x) h rfl .refl n
  exact (cofinal (fun _ => nestB b (var x) n) (fun _ => l) d).choose_spec

theorem occ (h : Returns b) (x : A) (n : Nat) :
    Uses x (nestB b (var x) n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact h.live.subst (s := fun _ => nestB b (var x) n) ih

theorem fresh {f : A → B} {z : B} (k : ∀ x, f x ≠ z) (m : T A) :
    ¬ Uses z (ren f m) := by
  induction m generalizing B with
  | var x => exact fun e => k _ (Eq.symm e)
  | app _ _ l r => exact fun e => Or.elim e (l k) (r k)
  | lam _ ih =>
    apply ih (f := Option.map f) (z := some z)
    rintro (_ | x)
    · intro h; cases h
    · exact fun e => k x (Option.some.inj e)

theorem eval (b : Body) (x : T A) :
    Red (closedIn (lam b) ⋅ₗ x) (sub (fun _ => x) b) := by
  apply Red.trans fire
  rw [subRen]
  have a : (fun i : Option Empty => plug x (Option.map Empty.elim i)) = fun _ => x := by
    funext i; cases i with
    | none => rfl
    | some x => nomatch x
  rw [a]
  exact .refl

theorem iter (b : Body) (x : T A) (n : Nat) :
    Red (it (closedIn (lam b)) n x) (nestB b x n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Red.app .refl ih).trans (eval _ _)

theorem varies (h : Returns b) (x : A) (k : Nat) (Y : Closed) :
    ¬ Beta (it (closedIn (lam b)) k (var x)) (closedIn Y) := by
  intro u
  obtain ⟨p,r,v⟩ := churchRosser.mp (u.symm.trans (iter b (var x) k).sound)
  have l := r.trans (recurrent h x k _ v)
  obtain ⟨w,_,e⟩ := unrename Y l
  have z := occ h x k
  rw [e] at z
  exact fresh (fun i => nomatch i) w z

theorem sized (m : T A) (f : ∀ x, normal (s x) = true → nodes (s x) = 1)
    (h : normal (sub s m) = true) : nodes (sub s m) = nodes m := by
  induction m generalizing B with
  | var x => exact f _ h
  | lam _ ih =>
    rw [sub,nodes,nodes,ih _ h]
    rintro (_ | y)
    · exact fun _ => rfl
    · simp only [up,nodesRen,normalRen]; exact f y
  | app l r a b =>
    rw [sub,normal,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [sub,nodes,nodes,a f h.1.2,b f h.2]

theorem noSeed (m : T A) (b : nodes m ≤ i)
    (f : ∀ x, normal (s x) = true → nodes (s x) = 1)
    (a : ∀ x, Lacks e i (s x)) : Lacks e i (sub s m) := by
  induction m generalizing B with
  | var x => exact a x
  | lam _ ih =>
    rw [nodes] at b
    apply ih (s := up s) (by omega)
    · rintro (_ | y)
      · exact fun _ => rfl
      · simp only [up,nodesRen,normalRen]; exact f y
    · rintro (_ | y)
      · trivial
      · exact lacksRen (a y) some (fun _ _ h => Option.some.inj h)
  | app l r p q =>
    rw [nodes] at b
    refine ⟨fun eq => ?_,p (by omega) f a,q (by omega) f a⟩
    have lu := (T.app.inj eq).1
    have ru := (T.app.inj eq).2
    have l1 := sized l f (by rw [lu]; exact halfNormal _ _)
    have r1 := sized r f (by rw [ru]; exact halfNormal _ _)
    have k := seedLarge (A := B) e i
    rw [← eq,nodes,l1,r1] at k
    omega

theorem needsSub (m : T A) (x : A) (u : Uses x m)
    (p : normal (sub s m) = true) : normal (s x) = true := by
  induction m generalizing B with
  | var y => cases show x = y from u; exact p
  | lam _ ih =>
    have h := ih (some x) u (s := up s) p
    simpa only [up,normalRen] using h
  | app l r a b =>
    rw [sub,normal,Bool.and_eq_true,Bool.and_eq_true] at p
    exact Or.elim u (fun d => a x d p.1.2) (fun d => b x d p.2)

theorem cleanNest (h : Returns b) (k : nodes b ≤ i) (l : Lacks e i x)
    (d : normal x = false) (n : Nat) :
    Lacks e i (nestB b x n) ∧ normal (nestB b x n) = false := by
  induction n with
  | zero => exact ⟨l,d⟩
  | succ n ih =>
    rw [nestB]
    refine ⟨noSeed b k (fun _ z => ?_) (fun _ => ih.1),?_⟩
    · rw [ih.2] at z; cases z
    · apply Bool.eq_false_iff.mpr
      intro z
      have w := needsSub b _ h.live z
      rw [ih.2] at w; cases w

theorem still (h : normal m = true) : dev m = m :=
  normalRigid h (all m)

theorem pushSeed (F : Closed) (i : Nat) :
    dev (seed (compile F) i : Closed) = const (pack (sol F i)) := by
  have h := still (halfNormal (A := Empty) (compile F) i)
  have b := T.lam.inj h
  change dev (layer _ _ _) = _ at b
  change sub (plug (dev (half (compile F) i))) (dev (layer (compile F) i _)) = _
  rw [h,b,layerSub]
  rfl

theorem push (F : Closed) (i : Nat) :
    Red (dev (sol F i)) (F ⋅ₗ sol F i) := by
  have c : normal (dataTerm (compile F) : Closed) = true := foldNormal _ _ _ _ _
  change Red (dev (seed (compile F) i) ⋅ₗ dev (tag i) ⋅ₗ dev run ⋅ₗ
    dev (dataTerm (compile F))) _
  rw [pushSeed,still (tagNormal _),still (m := run) rfl,still c]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  rw [cancel]
  exact readPackRed _ _

theorem normalClean (e : Program) (i : Nat) (a : normal m = true) : Lacks e i m := by
  induction m with
  | var => trivial
  | lam _ ih => exact ih a
  | app _ _ l r =>
    refine ⟨fun y => ?_,?_⟩
    · rw [y] at a
      change false = true at a
      cases a
    · rw [normal,Bool.and_eq_true,Bool.and_eq_true] at a
      exact ⟨l a.1.2,r a.2⟩

theorem clean (F : Closed) (ne : i ≠ j) : Lacks (compile F) i (sol F j) := by
  have c : normal (dataTerm (compile F) : Closed) = true := foldNormal _ _ _ _ _
  have p := normalClean (compile F) i (halfNormal (A := Empty) (compile F) j)
  exact ⟨nofun,⟨nofun,⟨nofun,⟨fun z => ne (seedInj z.symm),p,p⟩,
    normalClean _ _ (tagNormal _)⟩,normalClean _ _ (m := run) rfl⟩,normalClean _ _ c⟩

theorem avoids (h : Returns b) (k : nodes b ≤ i) (ne : i ≠ j) :
    Avoids (compile (lam b)) i (sol (lam b) j) := by
  let z := sol (lam b) j
  have step : Red (dev z) (nestB b z 1) := by
    apply (push (lam b) j).trans
    have e := eval b z
    rw [closedSelf] at e
    exact e
  have a (n : Nat) : Red (dev (nestB b z n)) (nestB b z (n+1)) := by
    have d := nextNest h (x := z) rfl step n
    rw [repeatNest] at d
    exact d
  intro Y d
  obtain ⟨n,r⟩ := cofinal _ a d
  exact ⟨_,r,(cleanNest h k (clean _ ne) rfl n).1⟩

theorem separate (h : Returns b) (k : nodes b ≤ i)
    (eq : Beta (sol (lam b) i) (sol (lam b) j)) : i = j := by
  by_cases same : i = j
  · exact same
  obtain ⟨n,u⟩ := exactTransfer (Tail.tracked _ _) eq (avoids h k same)
  have t := u _ (nestChain _ _ (openPack (var ())) (Nat.le_refl n))
  rw [Tail.readSeedSub,sub,Nat.sub_zero] at t
  exact (varies h () (n+1) _ ((OpenProbe.Cut.power _ i n (var ())).symm.trans t)).elim

theorem infinite (h : Returns b) : Infinite (lam b) := by
  refine ⟨fun n => sol (lam b) (nodes b+n),fun n => solFixed _ _,?_⟩
  intro m n l
  exact Nat.add_left_cancel (separate h (Nat.le_add_right ..) l)

def put (b : Body) (x : T A) := sub (fun _ => x) b

def comp (b c : Body) := lam (put b c)

theorem act (b c : Body) (x : Closed) :
    Beta (comp b c ⋅ₗ x) (put b (put c x)) := by
  apply Beta.trans Beta.root
  rw [put,subSub]
  have e : plug x = fun _ : Option Empty => x := by
    funext i; cases i with
    | none => rfl
    | some a => nomatch a
  rw [e]
  exact .refl

theorem liftInf (b c : Body) (h : Infinite (comp c b)) : Infinite (comp b c) := by
  obtain ⟨w,g,p⟩ := h
  have a (j : Nat) : Beta (put c (put b (w j))) (w j) :=
    (act c b _).symm.trans (g j)
  refine ⟨fun i => put b (w i),fun i => (act b c _).trans (betaSub (fun _ => a i) b),?_⟩
  intro i j k
  exact p i j ((a i).symm.trans ((betaSub (fun _ => k) c).trans (a j)))

def x0 : Body := var none
def cK := x0 ⋅ₗ const x0
def cI := x0 ⋅ₗ x0
def b1 : Body := lam (var none ⋅ₗ (var (some none) ⋅ₗ const (var none)) ⋅ₗ var none)
def b2 : Body := lam (var none ⋅ₗ var (some none) ⋅ₗ const (var none ⋅ₗ var none))
def b3 : Body := lam (var none ⋅ₗ (var none ⋅ₗ const (const (var none)) ⋅ₗ var (some none)))
def t1 := put cK b1
def t2 := put cK b2
def t3 := put cI b3

theorem three :
    Infinite (comp b1 cK) ∧ Infinite (comp b2 cK) ∧ Infinite (comp b3 cI) := by
  refine ⟨liftInf _ _ (infinite ?_),liftInf _ _ (infinite ?_),liftInf _ _ (infinite ?_)⟩
  · exact ⟨rfl,.inl (.inl (.inr (.inl rfl))),
      .step (all (dev t1)) .refl⟩
  · exact ⟨rfl,.inl (.inl (.inr rfl)),.step (all (dev t2)) .refl⟩
  · refine ⟨rfl,.inl (.inr (.inr rfl)),?_⟩
    change Red (b3 ⋅ₗ _) t3
    apply Red.app .refl
    apply Red.trans (Red.app fire .refl)
    apply Red.trans (Red.app fire .refl)
    exact fire

def original1 : Closed := lam (lam
  (var none ⋅ₗ
    (var (some none) ⋅ₗ lam (var (some (some none))) ⋅ₗ lam (var (some none))) ⋅ₗ var none))
def original2 : Closed := lam (lam
  (var none ⋅ₗ (var (some none) ⋅ₗ lam (var (some (some none)))) ⋅ₗ
    lam (var (some none) ⋅ₗ var (some none))))
def original3 : Closed := lam (lam
  (var none ⋅ₗ (var none ⋅ₗ lam (lam (var (some (some none)))) ⋅ₗ
    (var (some none) ⋅ₗ var (some none)))))

theorem answer : Infinite original1 ∧ Infinite original2 ∧ Infinite original3 := three

end FrontierResearch.Size13Audit.Cycles
