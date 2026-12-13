import FrontierResearch.Moves

/-! A parallel instruction records the choice at an application and
    instructions for the two children. Invalid root requests are ignored.
    Each finite script therefore always produces a reduct. -/
namespace FrontierResearch.Scripts
open T Data D
variable {A : Type}

/-- With a nonempty flag, contract exactly if the original operator a
    encoded an abstraction. The already reduced children are x and y. -/
def finish (flag a x y : D) : D :=
  pick flag (p x y) (pick (r a) (p x y)
    (pick (l a) (Moves.subst0 (r x) y) (p x y)))

def one : D → D → D
  | z, _ => z
  | p a b, s =>
    let x := one a (l (r s))
    let y := one b (r (r s))
    pick b (p a z) (pick a (p z y) (finish (l s) a x y))

theorem oneBuild : Build (pack2 one) := by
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
  have h : Build (fun t => finish (flag t) (a t) (x t) (y t)) :=
    .casesD hf xy (.casesD ha.right xy
      (.casesD ha.left (Moves.substBuild.two hx.right hy) xy))
  apply Build.tree _ (fun t => l (r (r t))) (fun t => r (r (r t)))
    (fun t => pick (b t) (p (a t) z)
      (pick (a t) (p z (y t)) (finish (flag t) (a t) (x t) (y t))))
  · exact .fixed _
  · exact .left (.right (.right .input))
  · exact .right (.right (.right .input))
  · exact .casesD hb (.pair ha (.fixed _)) (.casesD ha (.pair (.fixed _) hy) h)
  · intro _ _ _
    rfl

theorem oneVar (e : A → D) (i : A) (s : D) :
    one (enc e (var i)) s = enc e (var i) := by rw [enc, one]; rfl

theorem oneLam (e : A → D) (m : T (Option A)) (s : D) :
    one (enc e (lam m)) s = p z (one (enc (liftD e) m) (r (r s))) := by
  rw [enc,one,pickEnc]; rfl

theorem oneApp (e : A → D) (m n : T A) (s : D) :
    one (enc e (app m n)) s = finish (l s) (enc e m)
      (one (enc e m) (l (r s))) (one (enc e n) (r (r s))) := by
  rw [enc,one,pickEnc,pickEnc]

theorem finishSound (e : A → D) (d : D)
    {m n x y : T A} (u : Par m x) (v : Par n y) :
    ∃ t, Par (app m n) t ∧ finish d (enc e m) (enc e x) (enc e y) = enc e t := by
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
        exact Moves.substOk e _ _

theorem oneSound (e : A → D) (m : T A) (s : D) :
    ∃ n, Par m n ∧ one (enc e m) s = enc e n := by
  induction m generalizing s with
  | var i => exact ⟨_,.var i,oneVar e i s⟩
  | lam m ih =>
    obtain ⟨n,b,u⟩ := ih (liftD e) (r (r s))
    refine ⟨_,.lam b,?_⟩
    rw [oneLam,u]; rfl
  | app m n ih jh =>
    obtain ⟨x,b,u⟩ := ih e (l (r s))
    obtain ⟨y,c,v⟩ := jh e (r (r s))
    rw [oneApp,u,v]
    exact finishSound e _ b c

theorem oneComplete (e : A → D) {m n : T A} (b : Par m n) :
    ∃ s, one (enc e m) s = enc e n := by
  induction b with
  | var i => exact ⟨z,oneVar _ _ _⟩
  | lam _ ih =>
    obtain ⟨s,a⟩ := ih (liftD e)
    exact ⟨p z (p z s),by rw [oneLam]; simp only [r,a]; rfl⟩
  | app _ _ ih jh =>
    obtain ⟨s,a⟩ := ih e
    obtain ⟨t,b⟩ := jh e
    refine ⟨p z (p s t),?_⟩
    rw [oneApp]
    simp only [l,r,a,b,finish,pick]
    rfl
  | root _ _ ih jh =>
    obtain ⟨s,a⟩ := ih (liftD e)
    obtain ⟨t,b⟩ := jh e
    refine ⟨p (p z z) (p (p z (p z s)) t),?_⟩
    rw [oneApp,oneLam]
    simp only [l,r,a,b]
    simp only [finish,enc,l,r,pickEnc]
    exact Moves.substOk e _ _

/-- A list of parallel instructions, with z standing for the empty list. -/
def run : D → D → D
  | z, x => x
  | p s t, x => run t (one x s)

theorem runBuild : Build (pack2 run) := by
  apply Build.tree _ (fun _ => z) (fun t => one (r t) (l (l t))) (fun t => r (r t))
  · exact .input
  · exact .fixed _
  · exact oneBuild.two (.right .input) (.left (.left .input))
  · exact .right (.right .input)
  · intro _ _ _
    rfl

theorem runSound (s : D) (X : Closed) :
    ∃ Y, Red X Y ∧ run s (syntaxOf X) = syntaxOf Y := by
  induction s generalizing X with
  | z => exact ⟨X,.refl,rfl⟩
  | p a b _ ih =>
    obtain ⟨Y,h,g⟩ := oneSound Empty.elim X a
    obtain ⟨Z,r,e⟩ := ih Y
    exact ⟨Z,.step h r,by rw [run,syntaxOf,g]; exact e⟩

theorem runComplete {X Y : Closed} (h : Red X Y) :
    ∃ s, run s (syntaxOf X) = syntaxOf Y := by
  induction h with
  | refl => exact ⟨z,rfl⟩
  | step b _ ih =>
    obtain ⟨s,e⟩ := oneComplete Empty.elim b
    obtain ⟨t,g⟩ := ih
    exact ⟨p s t,by rw [run,syntaxOf,e]; exact g⟩

end FrontierResearch.Scripts
