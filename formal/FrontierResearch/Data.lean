import FrontierResearch.Factor

/-! Finite binary data. A Build derivation is a small program.
    For structural recursion the current input is p tree parameter.
    Each child receives its own computed parameter. -/
namespace FrontierResearch.Data
open T
inductive D where
  | z
  | p (a b : D)
  deriving Repr, DecidableEq
open D

def l : D → D | z => z | p a _ => a
def r : D → D | z => z | p _ b => b
def pick : D → D → D → D | z, a, _ => a | p _ _, _, b => b
def pack2 (f : D → D → D) (d : D) := f (l d) (r d)

inductive Build : (D → D) → Prop where
  | input : Build (fun x => x)
  | fixed (a : D) : Build (fun _ => a)
  | pair {f g} : Build f → Build g → Build (fun x => p (f x) (g x))
  | left {f} : Build f → Build (fun x => l (f x))
  | right {f} : Build f → Build (fun x => r (f x))
  | casesD {f g h} : Build f → Build g → Build h →
      Build (fun x => pick (f x) (g x) (h x))
  | after {f g} : Build f → Build g → Build (fun x => f (g x))
  | tree (f : D → D → D) (u v g : D → D) :
      Build (f z) → Build u → Build v → Build g →
      (∀ a b e, let s := p (p a b) e
        f (p a b) e = g (p s (p (f a (u s)) (f b (v s))))) →
      Build (pack2 f)

theorem Build.two {f : D → D → D} {a b} (h : Build (pack2 f)) (x : Build a)
    (y : Build b) : Build (fun d => f (a d) (b d)) :=
  h.after (x.pair y)

def ns (d : D) := p z d
def unary : Nat → D | 0 => z | n+1 => ns (unary n)
def liftD {A : Type} (e : A → D) : Option A → D
  | none => z
  | some x => ns (e x)

def enc {A : Type} (e : A → D) : T A → D
  | var x => p (e x) z
  | lam m => p z (enc (liftD e) m)
  | app m n => p (enc e m) (enc e n)

def syntaxOf (m : Closed) := enc Empty.elim m

theorem encNe {A : Type} (e : A → D) (m : T A) : enc e m ≠ z := by
  cases m <;> simp [enc]

theorem pickEnc {A : Type} (e : A → D) (m : T A) (a b : D) :
    pick (enc e m) a b = b := by cases m <;> rfl

/-- The encoding keeps the entire syntax, not just its β-class. -/
theorem encInj {A : Type} (e : A → D) (h : ∀ x y, e x = e y → x = y)
    (m n : T A) (a : enc e m = enc e n) : m = n := by
  induction m with
  | var x =>
    cases n with
    | var y => exact congrArg var (h _ _ (D.p.inj a).1)
    | lam b => exact (encNe _ _ (D.p.inj a).2.symm).elim
    | app b c => exact (encNe _ _ (D.p.inj a).2.symm).elim
  | lam b ih =>
    cases n with
    | var x => exact (encNe _ _ (D.p.inj a).2).elim
    | lam c =>
      refine congrArg lam (ih (liftD e) ?_ c (D.p.inj a).2)
      intro i j v
      cases i <;> cases j <;> simp only [liftD,ns,D.p.injEq, true_and] at v
      · rfl
      · cases v
      · cases v
      · exact congrArg some (h _ _ v)
    | app c d => exact (encNe _ _ (D.p.inj a).1.symm).elim
  | app b c u v =>
    cases n with
    | var x => exact (encNe _ _ (D.p.inj a).2).elim
    | lam q => exact (encNe _ _ (D.p.inj a).1).elim
    | app q t => rw [u e h q (D.p.inj a).1, v e h t (D.p.inj a).2]

theorem syntaxInj {x y : Closed} (a : syntaxOf x = syntaxOf y) : x = y :=
  encInj _ (fun t => nomatch t) _ _ a

/-! A two-argument notation for assembling programs.
    The most recent argument has index zero. -/
local infixl:70 " ·ₗ " => T.app

inductive E where
  | c (a : Closed)
  | v (n : Nat)
  | ap (f x : E)
open E
local infixl:70 " ⬝ " => E.ap

def value (w : Nat → Closed) : E → Closed
  | c a => a
  | v n => w n
  | ap f x => value w f ·ₗ value w x

def bindE : E → E
  | c a => c (const a)
  | v 0 => c ident
  | v (n+1) => c Factor.K ⬝ v n
  | ap f x => c Factor.S ⬝ bindE f ⬝ bindE x

def consEnv (a : Closed) (w : Nat → Closed) : Nat → Closed
  | 0 => a
  | n+1 => w n

theorem bindApply (w : Nat → Closed) (e : E) (a : Closed) :
    Beta (value w (bindE e) ·ₗ a) (value (consEnv a w) e) := by
  induction e with
  | c t => exact constApply t a
  | v n =>
    cases n with
    | zero => exact .root
    | succ n => exact (Beta.app Beta.root .refl).trans (constApply (w n) a)
  | ap f x u v =>
    apply Beta.trans (Beta.app (Factor.applyS _ _) .refl)
    apply Beta.trans Beta.root
    simp only [sub,plug,cancel,value]
    exact .app u v

def base (_ : Nat) : Closed := ident
def fn (e : E) := value base (bindE e)
def fn2 (e : E) := fn (bindE e)
theorem use1 (e : E) (a : Closed) :
    Beta (fn e ·ₗ a) (value (consEnv a base) e) := bindApply _ _ _
theorem use2 (e : E) (a b : Closed) :
    Beta (fn2 e ·ₗ a ·ₗ b) (value (consEnv b (consEnv a base)) e) :=
  (Beta.app (use1 _ _) .refl).trans (bindApply _ _ _)

def mk : Closed := fn2 (bindE (bindE (v 0 ⬝ v 3 ⬝ v 2)))

def lit : D → Closed
  | z => Factor.K
  | p a b => mk ·ₗ lit a ·ₗ lit b

theorem onZ (a b : Closed) : Beta (lit z ·ₗ a ·ₗ b) a :=
  (Beta.app Beta.root .refl).trans (constApply _ _)

theorem onP (a b : D) (t u : Closed) : Beta (lit (p a b) ·ₗ t ·ₗ u) (u ·ₗ lit a ·ₗ lit b) := by
  change Beta (mk ·ₗ lit a ·ₗ lit b ·ₗ t ·ₗ u) _
  unfold mk
  apply Beta.trans (Beta.app (Beta.app (use2 _ _ _) .refl) .refl)
  apply Beta.trans (Beta.app (bindApply _ _ _) .refl)
  exact bindApply (consEnv t (consEnv (lit b) (consEnv (lit a) base))) (v 0 ⬝ v 3 ⬝ v 2) u

def yes : Closed := lit z
def no : Closed := const ident
def test (t : E) : E := t ⬝ c yes ⬝ c (const (const no))
def first (t : E) : E := t ⬝ c (lit z) ⬝ c yes
def second (t : E) : E := t ⬝ c (lit z) ⬝ c no
def mkE (t u : E) := c mk ⬝ t ⬝ u

variable {w : Nat → Closed} {q o : E} {d a b : D}

theorem mkValue (h : Beta (value w q) (lit a)) (j : Beta (value w o) (lit b)) :
    Beta (value w (mkE q o)) (lit (p a b)) :=
  .app (.app .refl h) j

theorem useNo (x y : Closed) : Beta (no ·ₗ x ·ₗ y) y :=
  (Beta.app (constApply _ _) .refl).trans .root

theorem firstValue (h : Beta (value w q) (lit d)) :
    Beta (value w (first q)) (lit (l d)) := by
  apply Beta.trans (Beta.app (Beta.app h .refl) .refl)
  cases d with
  | z => exact onZ _ _
  | p a b => exact (onP ..).trans (onZ _ _)

theorem secondValue (h : Beta (value w q) (lit d)) :
    Beta (value w (second q)) (lit (r d)) := by
  apply Beta.trans (Beta.app (Beta.app h .refl) .refl)
  cases d with
  | z => exact onZ _ _
  | p a b => exact (onP ..).trans (useNo _ _)

theorem chooseZ (h : Beta (value w q) (lit z)) (s t : E) :
    Beta (value w (test q ⬝ s ⬝ t)) (value w s) := by
  have b : Beta (value w (test q)) yes :=
    (Beta.app (Beta.app h .refl) .refl).trans (onZ _ _)
  exact (Beta.app (Beta.app b .refl) .refl).trans (onZ _ _)

theorem chooseP (h : Beta (value w q) (lit (p a b))) (s t : E) :
    Beta (value w (test q ⬝ s ⬝ t)) (value w t) := by
  have u : Beta (value w (test q)) no :=
    (Beta.app (Beta.app h .refl) .refl).trans ((onP ..).trans
      ((Beta.app (constApply _ _) .refl).trans (constApply _ _)))
  exact (Beta.app (Beta.app u .refl) .refl).trans (useNo _ _)

def Realizes (C : Closed) (f : D → D) : Prop :=
  ∀ x, Beta (C ·ₗ lit x) (lit (f x))

theorem compute {C : Closed} {f : D → D} (u : Realizes C f)
    (h : Beta (value w q) (lit d)) : Beta (value w (c C ⬝ q)) (lit (f d)) :=
  (Beta.app .refl h).trans (u d)

/-- The fixed point supplies recursion. Correctness uses structural induction
    on the data, so both calls decrease regardless of the new parameters. -/
def recBody (Z U V G : Closed) : E :=
  let s := E.v 0
  let a := first s
  let leftArg := mkE (first a) (c U ⬝ s)
  let rightArg := mkE (second a) (c V ⬝ s)
  test a ⬝ (c Z ⬝ second s) ⬝
    (c G ⬝ mkE s (mkE (E.v 1 ⬝ leftArg) (E.v 1 ⬝ rightArg)))

theorem openRec (e : E) (x : Closed) :
    let P := point (fn2 e)
    Beta (P ·ₗ x) (value (consEnv x (consEnv P base)) e) :=
  (Beta.app (pointFixed _).symm .refl).trans (use2 _ _ _)

theorem recursion (f : D → D → D) (u v g : D → D) {Z U V G : Closed}
    (hz : Realizes Z (f z)) (hu : Realizes U u) (hv : Realizes V v) (hg : Realizes G g)
    (h : ∀ a b e, let s := p (p a b) e
      f (p a b) e = g (p s (p (f a (u s)) (f b (v s))))) :
    Realizes (point (fn2 (recBody Z U V G))) (pack2 f) := by
  let P := point (fn2 (recBody Z U V G))
  have ind (t : D) : ∀ s : D, l s = t → Beta (P ·ₗ lit s) (lit (f t (r s))) := by
    induction t with
    | z =>
      intro s e
      apply Beta.trans (openRec _ _)
      let w := consEnv (lit s) (consEnv P base)
      have i : Beta (value w (E.v 0)) (lit s) := .refl
      have m := firstValue i
      rw [e] at m
      apply Beta.trans (chooseZ m _ _)
      exact compute hz (secondValue i)
    | p a b ih jh =>
      intro s e
      cases s with
      | z => cases e
      | p t d =>
        change t = p a b at e
        subst t
        let s := p (p a b) d
        let w := consEnv (lit s) (consEnv P base)
        have i : Beta (value w (E.v 0)) (lit s) := .refl
        have m := firstValue i
        have x := mkValue (firstValue m) (compute hu i)
        have y := mkValue (secondValue m) (compute hv i)
        have a1 := (Beta.app (Beta.refl (m := P)) x).trans (ih _ rfl)
        have b1 := (Beta.app (Beta.refl (m := P)) y).trans (jh _ rfl)
        apply Beta.trans (openRec _ _)
        apply Beta.trans (chooseP m _ _)
        rw [h]
        apply compute hg
        apply mkValue i
        exact mkValue (q := E.v 1 ⬝ _) (o := E.v 1 ⬝ _) (w := w) a1 b1
  exact fun s => ind _ s rfl

theorem buildSound {f : D → D} (b : Build f) : ∃ P, Realizes P f := by
  induction b with
  | input => exact ⟨ident,fun _ => .root⟩
  | fixed a => exact ⟨const (lit a),fun _ => constApply _ _⟩
  | @pair f g _ _ a b =>
    obtain ⟨P,u⟩ := a
    obtain ⟨Q,t⟩ := b
    refine ⟨fn (mkE (c P ⬝ v 0) (c Q ⬝ v 0)),fun d => (use1 _ _).trans ?_⟩
    apply mkValue
    · exact u d
    · exact t d
  | left _ a =>
    obtain ⟨P,u⟩ := a
    refine ⟨fn (first (c P ⬝ v 0)),fun d => (use1 _ _).trans ?_⟩
    apply firstValue
    exact u d
  | right _ a =>
    obtain ⟨P,u⟩ := a
    refine ⟨fn (second (c P ⬝ v 0)),fun d => (use1 _ _).trans ?_⟩
    apply secondValue
    exact u d
  | @casesD f g h _ _ _ a b s =>
    obtain ⟨P,u⟩ := a
    obtain ⟨Q,t⟩ := b
    obtain ⟨R,o⟩ := s
    refine ⟨fn (test (c P ⬝ v 0) ⬝ (c Q ⬝ v 0) ⬝ (c R ⬝ v 0)),
      fun d => (use1 _ _).trans ?_⟩
    have x : Beta (value (consEnv (lit d) base) (c P ⬝ v 0)) (lit (f d)) := u d
    change Beta _ (lit (pick (f d) (g d) (h d)))
    cases hd : f d with
    | z => rw [hd] at x; exact (chooseZ x _ _).trans (t d)
    | p a b => rw [hd] at x; exact (chooseP x _ _).trans (o d)
  | after _ _ a b =>
    obtain ⟨P,u⟩ := a
    obtain ⟨Q,t⟩ := b
    exact ⟨fn (c P ⬝ (c Q ⬝ v 0)),fun d =>
      (use1 _ _).trans ((Beta.app .refl (t d)).trans (u _))⟩
  | tree f u v g _ _ _ _ h a b t w =>
    obtain ⟨Z,az⟩ := a
    obtain ⟨U,bu⟩ := b
    obtain ⟨V,tv⟩ := t
    obtain ⟨G,wg⟩ := w
    exact ⟨_,recursion f u v g az bu tv wg h⟩

/-- Compile the code of a literal without executing any input program. -/
theorem quoteBuild : Build (fun d => syntaxOf (lit d)) := by
  let op := fun t => p (p (syntaxOf mk) (l (r t))) (r (r t))
  have h : Build (pack2 (fun d _ => syntaxOf (lit d))) := by
    apply Build.tree _ (fun _ => z) (fun _ => z) op
    · exact .fixed _
    · exact .fixed _
    · exact .fixed _
    · exact .pair (.pair (.fixed _) (.left (.right .input))) (.right (.right .input))
    · intro _ _ _
      rfl
  exact h.two .input (.fixed z)

/-! Two decidable tests share the code of the initial application.
    Zero reports a hit. Only a double miss needs the next state. -/
def action (F A B Y : Closed) : D → D → Closed
  | z, _ => A
  | p _ _, z => B
  | p _ _, p _ _ => F ·ₗ Y

def initial (d : D) := p d (syntaxOf (lit (p d z)))

theorem initialBuild : Build initial :=
  .pair .input (quoteBuild.after (.pair .input (.fixed z)))

def body (F A B U V N : Closed) : E :=
  let x := v 0
  test (c U ⬝ x) ⬝ c A ⬝
    (test (c V ⬝ x) ⬝ c B ⬝ (c F ⬝ (v 1 ⬝ (c N ⬝ x))))

theorem act (F A B U V N P : Closed) (x u v y : D)
    (hu : Beta (U ·ₗ lit x) (lit u)) (hv : Beta (V ·ₗ lit x) (lit v))
    (hn : Beta (N ·ₗ lit x) (lit y)) :
    Beta (value (consEnv (lit x) (consEnv P base)) (body F A B U V N))
      (action F A B (P ·ₗ lit y) u v) := by
  let w := consEnv (lit x) (consEnv P base)
  have a : Beta (value w (c U ⬝ E.v 0)) (lit u) := hu
  have b : Beta (value w (c V ⬝ E.v 0)) (lit v) := hv
  cases u with
  | z => exact chooseZ a _ _
  | p _ _ =>
    apply Beta.trans (chooseP a _ _)
    cases v with
    | z => exact chooseZ b _ _
    | p _ _ => exact (chooseP b _ _).trans (.app .refl (.app .refl hn))

/-- Quoting the closed program suffices. There is no quotation operator
    on arbitrary inputs and no test for β-equivalence. -/
theorem diagonal (F A B : Closed) {u v : D → D → D} {advance : D → D}
    (hu : Build (pack2 u)) (hv : Build (pack2 v)) (h : Build advance)
    (word : Nat → D) (start : word 0 = z) (step : ∀ i, word (i+1) = advance (word i)) :
    ∃ X : Nat → Closed, ∀ i,
      Beta (X i) (action F A B (X (i+1))
        (u (syntaxOf (X 0)) (word i)) (v (syntaxOf (X 0)) (word i))) := by
  have bs : Build (fun d => initial (l d)) := initialBuild.after (.left .input)
  obtain ⟨U,a⟩ := buildSound (hu.two bs (.right .input))
  obtain ⟨V,b⟩ := buildSound (hv.two bs (.right .input))
  obtain ⟨N,n⟩ := buildSound (Build.pair (.left .input) (h.after (.right .input)))
  let P := point (fn2 (body F A B U V N))
  let d := syntaxOf P
  refine ⟨fun i => P ·ₗ lit (p d (word i)),?_⟩
  intro i
  dsimp only
  rw [start,step]
  let x := p d (word i)
  exact (openRec _ _).trans (act _ _ _ _ _ _ P x _ _ _ (a x) (b x) (n x))

end FrontierResearch.Data
