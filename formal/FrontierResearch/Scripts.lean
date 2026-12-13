import FrontierResearch.Data

/-! A parallel instruction records the choice at an application and
    instructions for the two children. Invalid root requests are ignored.
    Each finite script therefore always produces a reduct. -/
namespace FrontierResearch.Scripts
open T Data D
variable {A : Type}

/-- A numerical environment is sufficient, even without injectivity. -/
def Numeric (e : A → D) := ∀ x, ∃ k, e x = unary k

theorem liftNumeric {e : A → D} (h : Numeric e) : Numeric (liftD e) := by
  intro x
  cases x with
  | none => exact ⟨0,rfl⟩
  | some x =>
    obtain ⟨k,a⟩ := h x
    exact ⟨k+1,congrArg ns a⟩

/-- Specification of the capture-avoiding operation for one contraction. -/
structure Plugger where
  apply : D → D → D
  build : Build (pack2 apply)
  ok : ∀ {A : Type} (e : A → D), Numeric e → ∀ (m : T (Option A)) (n : T A),
    apply (enc (liftD e) m) (enc e n) = enc e (sub (plug n) m)

variable (S : Plugger)

/-- With a nonempty flag, contract exactly if the original operator a
    encoded an abstraction. The already reduced children are x and y. -/
def finish (flag a x y : D) : D :=
  pick flag (p x y) (pick (r a) (p x y)
    (pick (l a) (S.apply (r x) y) (p x y)))

def one : D → D → D
  | z, _ => z
  | p a b, s =>
    let x := one a (l (r s))
    let y := one b (r (r s))
    pick b (p a z) (pick a (p z y) (finish S (l s) a x y))

theorem oneBuild : Build (pack2 (one S)) := by
  let a := fun t => l (l (l t))
  let b := fun t => r (l (l t))
  let x := fun t => l (r t)
  let y := fun t => r (r t)
  let flag := fun t => l (r (l t))
  have ha : Build a := .left (.left (.left .input))
  have hb : Build b := .right (.left (.left .input))
  have hx : Build x := .left (.right .input)
  have hy : Build y := .right (.right .input)
  have hf : Build flag := .left (.right (.left .input))
  have xy := hx.pair hy
  have h : Build (fun t => finish S (flag t) (a t) (x t) (y t)) :=
    .casesD hf xy (.casesD ha.right xy
      (.casesD ha.left (S.build.two hx.right hy) xy))
  apply Build.tree _ (fun t => l (r (r t))) (fun t => r (r (r t)))
    (fun t => pick (b t) (p (a t) z)
      (pick (a t) (p z (y t)) (finish S (flag t) (a t) (x t) (y t))))
  · exact .fixed _
  · exact .left (.right (.right .input))
  · exact .right (.right (.right .input))
  · exact .casesD hb (.pair ha (.fixed _)) (.casesD ha (.pair (.fixed _) hy) h)
  · intro _ _ _
    rfl

theorem oneVar (e : A → D) (i : A) (s : D) :
    one S (enc e (var i)) s = enc e (var i) := by rw [enc, one]; rfl

theorem oneLam (e : A → D) (m : T (Option A)) (s : D) :
    one S (enc e (lam m)) s = p z (one S (enc (liftD e) m) (r (r s))) := by
  rw [enc,one,pickEnc]; rfl

theorem oneApp (e : A → D) (m n : T A) (s : D) :
    one S (enc e (app m n)) s = finish S (l s) (enc e m)
      (one S (enc e m) (l (r s))) (one S (enc e n) (r (r s))) := by
  rw [enc,one,pickEnc,pickEnc]

theorem finishSound (e : A → D) (h : Numeric e) (d : D)
    {m n x y : T A} (u : Par m x) (v : Par n y) :
    ∃ t, Par (app m n) t ∧ finish S d (enc e m) (enc e x) (enc e y) = enc e t := by
  cases d with
  | z => exact ⟨_,.app u v,rfl⟩
  | p f g =>
    cases m with
    | var i => exact ⟨_,.app u v,rfl⟩
    | app a b =>
      refine ⟨_,.app u v,?_⟩
      simp only [finish,enc,l,r,pickEnc]
      rfl
    | lam a =>
      cases u with
      | lam w =>
        refine ⟨_,.root w v,?_⟩
        simp only [finish,enc,l,r,pickEnc]
        exact S.ok e h _ _

theorem oneSound (e : A → D) (h : Numeric e) (m : T A) (s : D) :
    ∃ n, Par m n ∧ one S (enc e m) s = enc e n := by
  induction m generalizing s with
  | var i => exact ⟨_,.var i,oneVar S e i s⟩
  | lam m ih =>
    obtain ⟨n,b,u⟩ := ih _ (liftNumeric h) (r (r s))
    refine ⟨_,.lam b,?_⟩
    rw [oneLam,u]; rfl
  | app m n ih jh =>
    obtain ⟨x,b,u⟩ := ih e h (l (r s))
    obtain ⟨y,c,v⟩ := jh e h (r (r s))
    rw [oneApp,u,v]
    exact finishSound S e h _ b c

theorem oneComplete (e : A → D) (h : Numeric e) {m n : T A} (b : Par m n) :
    ∃ s, one S (enc e m) s = enc e n := by
  induction b with
  | var i => exact ⟨z,oneVar S _ _ _⟩
  | lam _ ih =>
    obtain ⟨s,a⟩ := ih _ (liftNumeric h)
    exact ⟨p z (p z s),by rw [oneLam]; simp only [r,a]; rfl⟩
  | app _ _ ih jh =>
    obtain ⟨s,a⟩ := ih _ h
    obtain ⟨t,b⟩ := jh _ h
    refine ⟨p z (p s t),?_⟩
    rw [oneApp]
    simp only [l,r,a,b,finish,pick]
    rfl
  | root _ _ ih jh =>
    obtain ⟨s,a⟩ := ih _ (liftNumeric h)
    obtain ⟨t,b⟩ := jh _ h
    refine ⟨p (p z z) (p (p z (p z s)) t),?_⟩
    rw [oneApp,oneLam]
    simp only [l,r,a,b]
    simp only [finish,enc,l,r,pickEnc]
    exact S.ok e h _ _

/-- A list of parallel instructions, with z standing for the empty list. -/
def run : D → D → D
  | z, x => x
  | p s t, x => run t (one S x s)

theorem runBuild : Build (pack2 (run S)) := by
  apply Build.tree _ (fun _ => z) (fun t => one S (r t) (l (l t))) (fun t => r (r t))
  · exact .input
  · exact .fixed _
  · exact (oneBuild S).two (.right .input) (.left (.left .input))
  · exact .right (.right .input)
  · intro _ _ _
    rfl

theorem runSound (s : D) (X : Closed) :
    ∃ Y, Red X Y ∧ run S s (syntaxOf X) = syntaxOf Y := by
  induction s generalizing X with
  | z => exact ⟨X,.refl,rfl⟩
  | p a b _ ih =>
    obtain ⟨Y,h,g⟩ := oneSound S Empty.elim (fun t => nomatch t) X a
    obtain ⟨Z,r,e⟩ := ih Y
    exact ⟨Z,.step h r,by rw [run,syntaxOf,g]; exact e⟩

theorem runComplete {X Y : Closed} (h : Red X Y) :
    ∃ s, run S s (syntaxOf X) = syntaxOf Y := by
  induction h with
  | refl => exact ⟨z,rfl⟩
  | step b _ ih =>
    obtain ⟨s,e⟩ := oneComplete S Empty.elim (fun t => nomatch t) b
    obtain ⟨t,g⟩ := ih
    exact ⟨p s t,by rw [run,syntaxOf,e]; exact g⟩

end FrontierResearch.Scripts
