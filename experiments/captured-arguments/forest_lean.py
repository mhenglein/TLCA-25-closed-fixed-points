"""Towers in live slots and in tests on one closed program. Emit Lean on stdin."""
print(r"""import FrontierResearch.JoinCost.Expose
open FrontierResearch FrontierResearch.T FrontierResearch.Factor FrontierResearch.Bohm
open FrontierResearch.Directed.Budget FrontierResearch.FastestPoint.Development
set_option autoImplicit false
namespace Growth
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x y : T A} {n : Nat}

-- An open unary template and its capture-avoiding compositions.
def put (c : T Unit) (t : T A) := sub (fun _ => t) c

def iterate (c : T Unit) : Nat → T A → T A
  | 0, t => t
  | k+1, t => put c (iterate c k t)

def fn (c : T Unit) : T A := lam (put c (var none))

def double (f : T A) := lam (ren some f ·ₗ (ren some f ·ₗ var none))

def repeatD : Nat → T A → T A
  | 0, t => t
  | k+1, t => double (repeatD k t)

theorem putSub (c : T Unit) (t : T A) (s : A → T B) :
    sub s (put c t) = put c (sub s t) := by rw [put,subSub]; rfl

theorem iterSub (c : T Unit) (j : Nat) (t : T A) (s : A → T B) :
    sub s (iterate c j t) = iterate c j (sub s t) := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [iterate,putSub,ih]; rfl

theorem iterAdd (c : T Unit) (n k : Nat) (t : T A) :
    iterate c (n+k) t = iterate c k (iterate c n t) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ,iterate,ih]; rfl

theorem renDouble (f : T A) (r : A → B) :
    ren r (double f) = double (ren r f) := by
  simp only [double,ren,renRen]; rfl

theorem renRep (j : Nat) (c : T Unit) (r : A → B) :
    ren r (repeatD j (fn c)) = repeatD j (fn c) := by
  induction j with
  | zero => simp only [repeatD,fn,put,ren,renSub]; rfl
  | succ _ ih => rw [repeatD,renDouble,ih]; rfl

theorem lift (p : Par x y) (c : T Unit) (j : Nat) :
    Par (repeatD j (fn c) ·ₗ x) (iterate c (2^j) y) := by
  induction j generalizing A with
  | zero =>
    have e := Par.root (Par.refl (put c (var none : T (Option A)))) p
    rw [putSub] at e
    exact e
  | succ j ih =>
    have a := ih (ih (Par.var (none : Option A)))
    rw [← iterAdd,← Nat.mul_two,← Nat.pow_succ] at a
    have d := Par.root a p
    rw [iterSub] at d
    rw [repeatD,double,renRep]
    exact d

def U : T Unit := double (var ())
def d : T A := fn U
def t (j : Nat) : T A := repeatD j d

theorem Ueq (x : T A) : put U x = double x := rfl

theorem special (j : Nat) (x : T A) :
    iterate U j x = repeatD j x := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [iterate,Ueq,ih]; rfl

theorem speed (j : Nat) : Par ((t j : T A) ·ₗ d) (t (2^j)) := by
  have h := lift (Par.refl (d : T A)) U j
  rw [special] at h
  exact h

theorem codePar (j : Nat) (p : Par x y) :
    Par (t j ·ₗ x) (repeatD (2^j) y) := by
  have h := lift p U j
  rw [special] at h
  exact h

-- This is the actual two-argument stack, including the next two copies
-- supplied by the body of the recursive generator.
def stack (j : Nat) : Closed := t j ·ₗ d ·ₗ d
def read (c : T Unit) (leaf g : Closed) := g ·ₗ fn c ·ₗ leaf ·ₗ I
def fork (a b : T A) := closedIn omegaTerm ·ₗ a ·ₗ b

def half (c : T Unit) (leaf : Closed) : Closed :=
  lam (lam (fork (var none ·ₗ fn c ·ₗ closedIn leaf ·ₗ I)
     (var (some none) ·ₗ var (some none) ·ₗ (var none ·ₗ d ·ₗ d))))

def loop (c : T Unit) (leaf : Closed) (j : Nat) :=
  half c leaf ·ₗ half c leaf ·ₗ stack j

theorem fnSub (c : T Unit) (s : A → T B) : sub s (fn c) = fn c := by
  rw [fn,sub,putSub]; rfl

theorem forkSub (u v : T A) (s : A → T B) :
    sub s (fork u v) = fork (sub s u) (sub s v) := rfl

theorem twoTicks (c : T Unit) (leaf : Closed) (j : Nat) :
    Rounds 2 (loop c leaf j)
      (fork (read c leaf (t (2^(2^j)))) (loop c leaf (2^(2^j)))) := by
  have p : Par (stack j) (t (2^j) ·ₗ d) := .app (speed _) (.refl _)
  unfold loop half
  apply Steps.more (.app (.root (.refl _) (.refl _)) p)
  apply Steps.more (.root (.refl _) (speed _))
  simp only [forkSub,sub,plug,up,fnSub,d,closedSub,closedSelf,cancel]
  exact .done

theorem finishRead (c : T Unit) (leaf : Closed) (j : Nat) :
    Rounds 2 (read c leaf (t j)) (iterate c (2^(2^j)) leaf ·ₗ I) :=
  .more (.app (.app (codePar _ (.refl _)) (.refl _)) (.refl _))
    (.more (.app (lift (.refl _) c _) (.refl _)) .done)

-- An arbitrary open leaf expression can use the accumulated word.
def cons (b : Bool) (z : T A) : T A :=
  lam (var none ·ₗ (if b then K else I) ·ₗ ren some z)
def layer (h : T A) :=
  lam (fork (ren some h ·ₗ cons false (var none)) (ren some h ·ₗ cons true (var none)))
def branch := layer (var ())

def tree (leaf : T Unit) : Nat → T A → T A
  | 0, z => put leaf z
  | i+1, z => fork (tree leaf i (cons false z)) (tree leaf i (cons true z))

theorem consSub (b : Bool) (z : T A) (s : A → T B) :
    sub s (cons b z) = cons b (sub s z) := by
  cases b <;> simp only [cons,sub,BohmSeed.shift] <;> rfl

theorem treeSub (leaf : T Unit) (i : Nat) (x : T A) (s : A → T B) :
    sub s (tree leaf i x) = tree leaf i (sub s x) := by
  induction i generalizing x with
  | zero => exact putSub _ _ _
  | succ i ih => rw [tree,forkSub,ih,ih,consSub,consSub]; rfl

theorem renIter (c a : T Unit) (i : Nat) (s : A → B) :
    ren s (iterate c i (fn a)) = iterate c i (fn a) := by
  induction i with
  | zero => exact renRep 0 a _
  | succ i ih => simp only [iterate,put,renSub,ih]

theorem forkPar {u v : T A} (p : Par x y) (q : Par u v) : Par (fork x u) (fork y v) :=
  .app (.app (.refl _) p) q

theorem leaves (leaf : T Unit) (i : Nat) (p : Par x y) :
    Par (iterate branch i (fn leaf) ·ₗ x) (tree leaf i y) := by
  induction i generalizing A with
  | zero =>
    have h := Par.root (Par.refl (put leaf (var none : T (Option A)))) p
    rw [putSub] at h
    exact h
  | succ i ih =>
    have h := Par.root (forkPar (ih (Par.refl (cons false (var (none : Option A)))))
      (ih (Par.refl (cons true (var (none : Option A)))))) p
    rw [forkSub,treeSub,treeSub,consSub,consSub] at h
    rw [iterate,show ∀ t : T A, put branch t = layer t from fun _ => rfl,layer,renIter]
    exact h

def height : Nat → Nat
  | 0 => 1
  | i+1 => 2^(height i)

def shell (p : T Unit) (j : Nat) :=
  read branch (fn p) (t (2^(2^j)))

def grow (leaf : T Unit) := loop branch (fn leaf) 1


theorem output (p : T Unit) (j : Nat) :
    Rounds 3 (shell p j) (tree p (2^(2^(2^(2^j)))) I) :=
  append (finishRead branch (fn p) _) (.more (leaves p _ (.refl _)) .done)

inductive Below (goal : Closed) : Closed → Prop where
  | same : Below goal goal
  | left {x y : Closed} : Below goal x → Below goal (fork x y)
  | right {x y : Closed} : Below goal y → Below goal (fork x y)

theorem roundLeft {x y : Closed} (w : Rounds n x y) (z : Closed) :
    Rounds n (fork x z) (fork y z) :=
  Directed.Budget.map (fun u => fork u z) (fun a => forkPar a (.refl _)) w

theorem roundRight {x y : Closed} (w : Rounds n x y) (z : Closed) :
    Rounds n (fork z x) (fork z y) :=
  Directed.Budget.map (fork z) (fun a => forkPar (.refl _) a) w

-- k pairs of ticks, then two ticks to read the selected branch and
-- three rounds to materialize the whole word tree on that branch.
theorem advance (p : T Unit) (k offset : Nat) :
    ∃ u, Rounds (2*k+5) (loop branch (fn p) (height offset)) u ∧
         Below (tree p (height (offset+2*k+4)) I) u := by
  induction k generalizing offset with
  | zero =>
    exact ⟨_,append (i:=2) (j:=3) (twoTicks branch (fn p) (height offset))
      (roundLeft (output p (height offset)) _),.left .same⟩
  | succ k ih =>
    obtain ⟨u,v,h⟩ := ih (offset+2)
    rw [show 2*(k+1)+5 = 2+(2*k+5) by omega,
        show offset+2*(k+1)+4 = offset+2+2*k+4 by omega]
    exact ⟨_,append (twoTicks branch (fn p) _) (roundRight v _),.right h⟩

theorem consume (p : T Unit) (n : Nat) :
    ∃ j u, n ≤ j ∧ Rounds (n+5) (grow p) u ∧ Below (tree p (height j) I) u := by
  obtain ⟨u,v,h⟩ := advance p (n/2) 0
  exact ⟨_,u,by omega,pad v (by omega),h⟩

theorem heightMono {a b : Nat} (p : a ≤ b) : height a ≤ height b := by
  induction p with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rw [height]
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_two_pow_self))

theorem countLeaves (j n : Nat) (p : n ≤ j) : height (n+1) ≤ 2^height j := by
  change height (n+1) ≤ height (j+1)
  exact heightMono (by omega)

variable {a b w v : Closed}

theorem forkStep (h : Par (fork a b) v) :
    ∃ x y, v = fork x y ∧ Par a x ∧ Par b y := by
  cases h with
  | app l r =>
    cases l with
    | app h p =>
      have u := omegaControl.2.1 _ (.step h .refl)
      exact ⟨_,_,by rw [u]; rfl,p,r⟩

theorem forkRed (h : Red (fork a b) v) :
    ∃ x y, v = fork x y ∧ Red a x ∧ Red b y := by
  generalize e : fork a b = u at h
  induction h generalizing a b with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step p _ ih =>
    rw [←e] at p
    obtain ⟨_,_,d,g,k⟩ := forkStep p
    obtain ⟨_,_,z,h,j⟩ := ih d.symm
    exact ⟨_,_,z,.step g h,.step k j⟩

theorem preserve (h : Below a b) (d : Red b v) :
    ∃ x, Red a x ∧ Below x v := by
  induction h generalizing v with
  | same => exact ⟨_,d,.same⟩
  | left _ ih =>
    obtain ⟨_,_,rfl,u,_⟩ := forkRed d
    obtain ⟨_,p,q⟩ := ih u
    exact ⟨_,p,.left q⟩
  | right _ ih =>
    obtain ⟨_,_,rfl,_,u⟩ := forkRed d
    obtain ⟨_,p,q⟩ := ih u
    exact ⟨_,p,.right q⟩

def keeps (p : T Unit) : Nat → Closed → Closed → Prop
  | 0, z, y => Red (put p z) y
  | i+1, z, y => ∃ a b, y = fork a b ∧
      keeps p i (cons false z) a ∧ keeps p i (cons true z) b

theorem allWords (p : T Unit) (j : Nat) (h : Red (tree p j w) v) :
    keeps p j w v := by
  induction j generalizing v w with
  | zero => exact h
  | succ i ih =>
    obtain ⟨_,_,rfl,b,c⟩ := forkRed h
    exact ⟨_,_,rfl,ih b,ih c⟩

theorem sustained (p : T Unit) (n : Nat) :
    ∃ j u, n ≤ j ∧ Rounds (n+5) (grow p) u ∧
      ∀ v, Red u v → ∃ y, Below y v ∧ keeps p (height j) I y := by
  obtain ⟨j,u,e,r,h⟩ := consume p n
  refine ⟨j,u,e,r,?_⟩
  intro v d
  obtain ⟨y,k,b⟩ := preserve h d
  exact ⟨_,b,allWords p _ k⟩

theorem normalCons (b : Bool) (z : Closed) (e : normal z = true) :
    normal (cons b z) = true := by
  cases b <;> simp only [cons,normal,BohmSeed.normalRen,e] <;> rfl

theorem split {j k : Bool} (h : cons j a = cons k b) : j = k ∧ a = b := by
  have e := T.app.inj (T.lam.inj h)
  have f := congrArg (sub (plug I)) e.2
  rw [cancel,cancel] at f
  refine ⟨?_,f⟩
  cases j <;> cases k <;> first | rfl | cases e.1

def word : List Bool → Closed
  | [] => I
  | j :: xs => cons j (word xs)

theorem canonical (v : List Bool) : normal (word v) = true := by
  induction v with
  | nil => rfl
  | cons _ _ h => exact normalCons _ _ h

theorem letters {u v : List Bool} (e : Beta (word u) (word v)) : u = v := by
  have w := rigidBeta (normalRigid (canonical u)) (normalRigid (canonical v)) e
  clear e
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => cases w
  | cons _ _ ih =>
    cases v with
    | nil => cases w
    | cons =>
      obtain ⟨rfl,h⟩ := split w
      rw [ih h]
end Growth

#print axioms Growth.lift
#print axioms Growth.speed
#print axioms Growth.twoTicks
#print axioms Growth.finishRead
#print axioms Growth.leaves
#print axioms Growth.output
#print axioms Growth.advance
#print axioms Growth.consume
#print axioms Growth.countLeaves
#print axioms Growth.allWords
#print axioms Growth.sustained
#print axioms Growth.letters
namespace Active
open Growth
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {x y : T A}
theorem _root_.FrontierResearch.Par.trans_eq {z : T A} (h : Par x y) (p : y = z) :
    Par x z := p ▸ h

def pair (w z : T A) := lam (var none ·ₗ ren some w ·ₗ ren some z)
def base (e : T A) : T A :=
  lam (lam (ren some (ren some e) ·ₗ pair (var (some none)) (var none)))
def more (h : T A) : T A :=
  lam (lam ((ren some (ren some h) ·ₗ cons false (var (some none))) ·ₗ
    (ren some (ren some h) ·ₗ cons true (var (some none)) ·ₗ var none)))
def step := more (var ())
def part : {α : Type} → Nat → T α → T α → T α
  | _, 0, e, w => lam (ren some e ·ₗ pair (ren some w) (var none))
  | _, i+1, e, w =>
    lam (part i (ren some e) (cons false (ren some w)) ·ₗ
        (part i (ren some e) (cons true (ren some w)) ·ₗ var none))
def chain : Nat → T A → T A → T A → T A
  | 0, e, w, z => e ·ₗ pair w z
  | i+1, e, w, z => chain i e (cons false w) (chain i e (cons true w) z)

theorem pairSub (x y : T A) (s : A → T B) :
    sub s (pair x y) = pair (sub s x) (sub s y) := by
  simp only [pair,sub,up,BohmSeed.shift]

theorem partSub (i : Nat) (e w : T A) (s : A → T B) :
    sub s (part i e w) = part i (sub s e) (sub s w) := by
  induction i generalizing A B with
  | zero => simp only [part,sub,pairSub,up,BohmSeed.shift]
  | succ i ih => simp only [part,sub,ih,consSub,up,BohmSeed.shift]

theorem chainSub (i : Nat) (e w z : T A) (s : A → T B) :
    sub s (chain i e w z) = chain i (sub s e) (sub s w) (sub s z) := by
  induction i generalizing w z with
  | zero => simp only [chain,sub,pairSub]
  | succ i ih => simp only [chain,ih,consSub]

theorem renBase (e : T A) (r : A → B) : ren r (base e) = base (ren r e) := by
  simp only [base,ren,renRen]; rfl
theorem renX (i : Nat) (e : T A) (r : A → B) :
    ren r (iterate step i (base e)) = iterate step i (base (ren r e)) := by
  induction i with
  | zero => exact renBase e r
  | succ _ ih => simp only [iterate,put,renSub,ih]

theorem first (e : T A) (j : Nat) (w : T A) :
    Par (iterate step j (base e) ·ₗ w) (part j e w) := by
  induction j generalizing A with
  | zero =>
    rw [iterate,base]
    refine (Par.root (.refl _) (.refl _)).trans_eq ?_
    simp only [sub,part,pairSub,up,plug,BohmSeed.shift,cancel]
  | succ i ih =>
    rw [iterate,show ∀ t : T A, put step t = more t from fun _ => rfl,more,renX,renX]
    refine (Par.root (.lam (.app (ih _ _) (.app (ih _ _) (.refl _)))) (.refl _)).trans_eq ?_
    simp only [sub,part,partSub,consSub,up,plug,BohmSeed.shift,cancel]

theorem second (e : T A) (j : Nat) (w : T A) (h : Par x y) :
    Par (part j e w ·ₗ x) (chain j e w y) := by
  induction j generalizing A with
  | zero =>
    rw [part]
    refine (Par.root (.refl _) h).trans_eq ?_
    simp only [sub,pairSub,chain,plug,cancel]
  | succ i ih =>
    rw [part]
    refine (Par.root (ih _ _ (ih _ _ (.refl _))) h).trans_eq ?_
    simp only [chain,sub,chainSub,consSub,plug,cancel]

theorem readout (e : T A) (j : Nat) :
    Rounds 4 (t j ·ₗ fn step ·ₗ base e ·ₗ I ·ₗ I)
      (chain (2^(2^j)) e I I) := by
  exact .more (.app (.app (.app (codePar _ (.refl _)) (.refl _)) (.refl _)) (.refl _))
    (.more (.app (.app (lift (.refl _) step _) (.refl _)) (.refl _))
    (.more (.app (first _ _ _) (.refl _)) (.more (second _ _ _ (.refl _)) .done)))

-- Index the exact sequence produced by the scan, including its order.
def entries : Nat → List Bool → List (List Bool)
  | 0, v => [v]
  | j+1, v => entries j (false::v) ++ entries j (true::v)

theorem suffix {j : Nat} {v w : List Bool} (m : w ∈ entries j v) :
    ∃ u, u.length = j ∧ w = u ++ v := by
  induction j generalizing v with
  | zero =>
    simp only [entries,List.mem_singleton] at m
    exact ⟨[],rfl,m⟩
  | succ i ih =>
    rw [entries,List.mem_append] at m
    rcases m with h | h
    · obtain ⟨u,k,rfl⟩ := ih h
      exact ⟨u ++ [false],by simp [k],by simp⟩
    · obtain ⟨u,k,rfl⟩ := ih h
      exact ⟨u ++ [true],by simp [k],by simp⟩

theorem allDifferent (j : Nat) (v : List Bool) :
    (entries j v).length = 2^j ∧ (entries j v).Nodup := by
  induction j generalizing v with
  | zero => simp [entries]
  | succ i ih =>
    rw [entries,List.length_append,List.nodup_append,(ih _).1,(ih _).1,
        Nat.pow_succ,Nat.mul_two]
    refine ⟨rfl,(ih _).2,(ih _).2,?_⟩
    intro u x t y h
    obtain ⟨p,k,rfl⟩ := suffix x
    obtain ⟨q,l,rfl⟩ := suffix y
    cases List.append_inj_right h (k.trans l.symm)

def calls (e : Closed) : List (List Bool) → Closed → Closed
  | [], z => z
  | v :: vs, z => e ·ₗ pair (word v) (calls e vs z)

theorem callsApp (e : Closed) (us vs : List (List Bool)) (z : Closed) :
    calls e (us ++ vs) z = calls e us (calls e vs z) := by
  induction us with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,calls,ih]

theorem chainCalls (i : Nat) (e : Closed) (v : List Bool) (z : Closed) :
    chain i e (word v) z = calls e (entries i v) z := by
  induction i generalizing z v with
  | zero => rfl
  | succ i ih =>
    rw [chain,entries,callsApp,←ih,←ih]
    rfl

def signal : Closed := lam (var none ·ₗ lam (lam
   (lam (var (some none)) ·ₗ (closedIn omegaTerm ·ₗ var (some none)))))

theorem consumeCall (w z : Closed) : Red (signal ·ₗ pair w z) z := by
  unfold signal pair
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,up,plug,closedSub]
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,plug,cancel]
  refine .step (.app (.root (.refl _) (.refl _)) (.refl _)) ?_
  simp only [sub,closedSub]
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,closedSub]
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [BohmSeed.shift,sub,up,plug,cancel]
  exact .refl

theorem runCalls (vs : List (List Bool)) (z : Closed) :
    Red (calls signal vs z) z := by
  induction vs with
  | nil => exact .refl
  | cons _ _ ih => exact (consumeCall _ _).trans ih

-- A separate fixed closed input, with no choice of initial term at time k.
def wrap (h : T (Option Empty)) (z : Closed) : Closed :=
  lam (h ·ₗ closedIn z) ·ₗ signal

def test (j : Nat) : T (Option Empty) :=
  t j ·ₗ fn step ·ₗ base (var none) ·ₗ I ·ₗ I

def start : Closed := lam (lam (lam
  ((var (some none) ·ₗ fn step ·ₗ base (var none) ·ₗ I ·ₗ I) ·ₗ
   (var (some (some none)) ·ₗ var (some (some none)) ·ₗ
     (var (some none) ·ₗ d ·ₗ d))) ·ₗ closedIn signal))

def go (j : Nat) := start ·ₗ start ·ₗ stack j

theorem rn (j : Nat) (r : A → B) : ren r (t j) = t j := renRep _ _ _

theorem work (j : Nat) :
    Rounds 2 (go j) (wrap (test (2^(2^j))) (go (2^(2^j)))) := by
  have p : Par (stack j) (t (2^j) ·ₗ d) := .app (speed _) (.refl _)
  unfold go
  apply Steps.more (.app (.root (.refl _) (.refl _)) p)
  apply Steps.more (.root (.refl _) (speed _))
  simp only [wrap,test,start,base,stack,sub,plug,up,fnSub,closedSub,closedSelf,
    BohmSeed.shift,cancel,pairSub,rn,I,d]
  have h : (some : Empty → Option Empty) = Empty.elim := by
    funext u; cases u
  simp only [closedIn,ren,rn,h]
  exact .done

def printed (i : Nat) : T (Option Empty) := chain i (var none) I I

theorem printedRun (i : Nat) (z : Closed) :
    Red (wrap (printed i) z) (I ·ₗ z) := by
  unfold wrap printed
  refine .step (.root (.refl _) (.refl _)) ?_
  simp only [sub,chainSub,closedSub,closedSelf,plug]
  have h := chainCalls i signal [] I
  rw [word] at h
  change Red (chain i signal I I ·ₗ z) (I ·ₗ z)
  rw [h]
  exact Red.app (runCalls _ _) .refl

theorem wrapLeft {n : Nat} {x y : T (Option Empty)}
    (h : Rounds n x y) (z : Closed) : Rounds n (wrap x z) (wrap y z) :=
  Directed.Budget.map (fun u => wrap u z)
    (fun q => .app (.lam (.app q (.refl _))) (.refl _)) h

theorem wrapRight {n : Nat} {x y : Closed}
    (e : T (Option Empty)) (h : Rounds n x y) : Rounds n (wrap e x) (wrap e y) :=
  Directed.Budget.map (wrap e)
    (fun q => .app (.lam (.app (.refl _) (q.rename _))) (.refl _)) h

theorem continued (j : Nat) (z : Closed) : Red (wrap (test j) z) z :=
  (erase (wrapLeft (readout (var none) j) z)).trans
    ((printedRun _ _).trans (.step (.root (.refl _) (.refl _)) .refl))

-- One selectable test, possibly inside previous uncontracted wrappers.
inductive TestAt (i : Nat) : Closed → Prop where
  | here (z : Closed) : TestAt i (wrap (printed i) z)
  | later {u : Closed} (j : Nat) : TestAt i u → TestAt i (wrap (test j) u)

theorem select (k offset : Nat) :
    ∃ u, Rounds (2*k+6) (go (height offset)) u ∧
         TestAt (height (offset+2*k+4)) u := by
  induction k generalizing offset with
  | zero =>
    exact ⟨_,append (i:=2) (j:=4) (work (height offset))
      (wrapLeft (readout _ _) _),.here _⟩
  | succ k ih =>
    obtain ⟨u,r,s⟩ := ih (offset+2)
    rw [show 2*(k+1)+6 = 2+(2*k+6) by omega,
        show offset+2*(k+1)+4 = offset+2+2*k+4 by omega]
    exact ⟨_,append (work (height offset)) (wrapRight _ r),.later _ s⟩

theorem singleProgram (k : Nat) :
    ∃ u, Rounds (2*k+6) (go 1) u ∧ TestAt (height (2*k+4)) u ∧
       (entries (height (2*k+4)) []).length = height (2*k+5) ∧
       (entries (height (2*k+4)) []).Nodup := by
  obtain ⟨u,r,h⟩ := select k 0
  rw [Nat.zero_add] at h
  exact ⟨u,r,h,allDifferent _ _⟩
end Active

#print axioms Active.first
#print axioms Active.second
#print axioms Active.readout
#print axioms Active.allDifferent
#print axioms Active.chainCalls
#print axioms Active.runCalls
#print axioms Active.work
#print axioms Active.printedRun
#print axioms Active.continued
#print axioms Active.singleProgram""")
