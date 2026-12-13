import FrontierResearch.DuplicationGroups.Chooser

/-! A substitution for a could erase the payload. Recover the recursive
    operator, then check its action on arbitrary arguments of E. -/
namespace FrontierResearch.DuplicationGroups.Reader
open T WeakHead Stages Recurrence
open FrontierResearch.Canonical (through data)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {u v t s p q r d z : Body} {i : Nat}

def leftF (c : Stages.Data) (u : Body) := auxA u (w c.e) (w c.s)
def rightG (c : Stages.Data) (u : Body) :=
  fixG (leftF c u) (auxB u (w c.e) (w c.s) (w c.d))
def recF (c : Stages.Data) (u : Body) := fixF (leftF c u) (rightG c u)
def arg (c : Stages.Data) (u t : Body) := u ·ₗ (w c.e ·ₗ t)
def tail (c : Stages.Data) (u t p : Body) :=
  recF c u ·ₗ (w c.s ·ₗ t) ·ₗ p ·ₗ (rightG c u ·ₗ (w c.s ·ₗ t))
def wait (c : Stages.Data) (u t p : Body) :=
  w (recF c u ·ₗ t ·ₗ arg c u t) ·ₗ (w (tail c u t p) ·ₗ var none)

theorem six (c : Stages.Data) (u t : Body) :
    Path (recF c u ·ₗ t) (a3 u (w c.e) (w c.s) (recF c u) (rightG c u) t) :=
  (left (pathF (leftF c u) (rightG c u)) t).trans
    (pathA u (w c.e) (w c.s) (recF c u) (rightG c u) t)

theorem seven (c : Stages.Data) (u t p : Body) :
    Path (recF c u ·ₗ t ·ₗ p) (lam (wait c u t p)) := by
  refine (left (six c u t) p).trans (.step (fire ?_) .refl)
  simp only [wait,tail,arg,w,sub,BohmSeed.shift,plug,up,cancel,ren]

theorem eight (c : Stages.Data) (u t p q : Body) :
    Head (lam (wait c u t p) ·ₗ q)
      (recF c u ·ₗ t ·ₗ arg c u t ·ₗ (tail c u t p ·ₗ q)) := by
  apply fire
  simp only [wait,w,sub,plug,cancel]

theorem block (c : Stages.Data) (u t p q : Body) :
    Red (recF c u ·ₗ t ·ₗ p ·ₗ q)
      (recF c u ·ₗ t ·ₗ arg c u t ·ₗ (tail c u t p ·ₗ q)) :=
  ((left (seven c u t p) q).trans (.step (eight c u t p q) .refl)).red

inductive Front (c : Stages.Data) (u t p : Body) : Body → Prop where
  | early {m : Body} : Path (recF c u ·ₗ t) m → Front c u t p (m ·ₗ p)
  | late : Front c u t p (lam (wait c u t p))

theorem asPath {a b : Body} (r : Trace i a b) : Path a b := by
  induction r with
  | refl => exact .refl
  | step a _ ih => exact .step a ih

theorem stopAt {i : Nat} {p q : Body} (h : Trace i (recF c u ·ₗ t ·ₗ p ·ₗ q) z) :
    ∃ m n b, (b = p ∨ b = arg c u t) ∧ z = m ·ₗ n ∧ Front c u t b m := by
  rcases cut (seven c u t p) h with ⟨m,rfl,g,l⟩ | ⟨j,k,e⟩
  · rcases cut (six c u t) g with ⟨y,rfl,d,_⟩ | ⟨_,_,d⟩
    · exact ⟨_,_,_,.inl rfl,rfl,.early (asPath d)⟩
    · have eq := stop d
      rw [eq] at l
      exact ⟨_,_,_,.inl rfl,congrArg (fun y => y ·ₗ q) (eq.trans (already l)),.late⟩
  · have w := (Head.root (x := q)).det (eight c u t p q)
    rw [w] at e
    obtain ⟨m,n,b,d,rfl,l⟩ := stopAt e
    exact ⟨_,_,_,.inr (d.elim id id),rfl,l⟩
termination_by i

/-- At a complete stage stop the operator can still reach a lambda.
    This prevents the whole atom from covering a nonempty stack. -/
theorem operator (h : Red (recF c u ·ₗ t ·ₗ p ·ₗ q) z) :
    ∃ l y b, z = l ·ₗ y ∧ Red l (lam b) := by
  obtain ⟨_,h,d⟩ := factor h
  obtain ⟨_,k⟩ := count h
  obtain ⟨_,_,_,_,rfl,s⟩ := stopAt k
  cases d with
  | app l _ =>
    cases s with
    | late =>
      cases l
      exact ⟨_,_,_,rfl,.refl⟩
    | early v =>
      obtain ⟨_,a,b⟩ := ((left v _).red.trans l.red).confluent (seven _ _ _ _).red
      obtain ⟨_,rfl,_⟩ := Shorten.binder b
      exact ⟨_,_,_,rfl,a⟩

/-- Pending binders may repeat. Follow their new current arguments
    until two visible operators and two visible operands coincide. -/
theorem seeAt {z p q r d : Body} (l : Red (recF c u ·ₗ t ·ₗ p ·ₗ q) z)
    (h : Red (recF c v ·ₗ s ·ₗ r ·ₗ d) z) :
    ∃ m, nodes m < nodes z ∧ Red (recF c u ·ₗ t) m ∧ Red (recF c v ·ₗ s) m ∧
      (p = arg c u t → r = arg c v s → Beta p r) := by
  obtain ⟨_,x,y⟩ := factor l
  obtain ⟨_,k⟩ := count x
  obtain ⟨_,_,_,w,rfl,a⟩ := stopAt k
  obtain ⟨_,x',y'⟩ := factor h
  obtain ⟨_,k'⟩ := count x'
  obtain ⟨_,_,_,w',e,b⟩ := stopAt k'
  cases e
  cases y with
  | app i _ =>
    cases y' with
    | app j _ =>
      cases a with
      | early g =>
        cases b with
        | late => cases i; cases j
        | early f =>
          cases i with
          | app m n =>
            cases j with
            | app o u =>
              refine ⟨_,by rw [nodes,nodes]; omega,g.red.trans m.red,f.red.trans o.red,?_⟩
              intro l k
              have e := n.sound.trans u.sound.symm
              rwa [w.elim id (fun z => z.trans l.symm),w'.elim id (fun z => z.trans k.symm)] at e
      | late =>
        cases b with
        | early _ => cases i; cases j
        | late =>
          cases i with
          | lam m =>
            cases j with
            | lam n =>
              have aa := Generator.renameRed m closeName
              have bb := Generator.renameRed n closeName
              simp only [wait,ren,closeW] at aa bb
              obtain ⟨x,lt,ad,bd,matchArgs⟩ := seeAt aa bb
              rw [nodesRen] at lt
              refine ⟨_,by rw [nodes,nodes]; omega,ad,bd,?_⟩
              intro ep er
              rw [ep,er]
              exact matchArgs rfl rfl
termination_by nodes z
decreasing_by subst_vars; simp only [nodes,nodesRen]; omega

def ready (c : Stages.Data) (u : Body) :=
  lam (a3 (w u) (w (w c.e)) (w (w c.s)) (w (recF c u)) (w (rightG c u)) (var none))

theorem five (c : Stages.Data) (u : Body) : Path (recF c u) (ready c u) := by
  apply (pathF (leftF c u) (rightG c u)).trans
  unfold leftF auxA
  apply Path.step (.left .root)
  simp only [sub,a3Sub,w,BohmSeed.shift,up,plug,cancel]
  apply Path.step (fire ?_) .refl
  simp only [sub,a3Sub,w,BohmSeed.shift,up,plug,cancel,ready,ren]
  rfl

def flatten : Option (Option (Option Empty)) → Option Empty := fun _ => none

theorem close2 (m : Body) : ren flatten (w (w m)) = m := by
  have e : flatten = fun x => closeName (Option.map closeName x) := rfl
  rw [e,←renRen,←show w (ren closeName (w m)) = ren (Option.map closeName) (w (w m)) from by
    simp only [w,renRen]; rfl,closeW,closeW]

theorem splitAt (h : Red (recF c u ·ₗ t) z) :
    (∃ m n, z = m ·ₗ n ∧ Red (recF c u) m) ∨
    (∃ b r, z = lam (lam b) ∧
      Red (recF c u ·ₗ t ·ₗ arg c u t ·ₗ r) (ren flatten b)) := by
  obtain ⟨_,a,d⟩ := factor h
  obtain ⟨_,k⟩ := count a
  rcases cut (five c u) k with ⟨m,rfl,p,_⟩ | ⟨_,_,p⟩
  · cases d with
    | app l _ =>
      exact .inl ⟨_,_,rfl,(asPath p).red.trans l.red⟩
  · have e := stop p
    subst_vars
    cases d with
    | lam =>
      have f := through (six c u t) h
      obtain ⟨_,g,l⟩ := Shorten.binder f
      cases T.lam.inj g
      obtain ⟨_,rfl,k⟩ := Shorten.binder l
      have w := Generator.renameRed k flatten
      simp only [ren,close2] at w
      exact .inr ⟨_,_,rfl,w⟩

theorem recover {z : Body} (l : Red (recF c u ·ₗ t) z) (r : Red (recF c v ·ₗ s) z) :
    Beta (recF c u) (recF c v) := by
  rcases splitAt l with ⟨_,_,rfl,x⟩ | ⟨_,_,rfl,x⟩ <;>
    rcases splitAt r with ⟨_,_,e,y⟩ | ⟨_,_,e,y⟩ <;> cases e
  · exact x.sound.trans y.sound.symm
  · obtain ⟨a,lt,b,d,_⟩ := seeAt x y
    exact recover b d
termination_by nodes z
decreasing_by subst_vars; rw [nodesRen] at lt; rw [nodes,nodes]; omega

/-- Reapply the recovered recursive operator to a fresh index.
    One complete block puts the required argument in the current slot. -/
theorem read (e : Beta (recF c u) (recF c v)) (t : Body) :
    Beta (arg c u t) (arg c v t) := by
  have g := (block c u t a a).sound.symm.trans
    ((Beta.app (.app (.app e .refl) .refl) .refl).trans (block c v t a a).sound)
  obtain ⟨_,l,h⟩ := churchRosser.mp g
  obtain ⟨_,_,_,_,b⟩ := seeAt l h
  exact b rfl rfl

variable {A B : Type} {X M : Closed} {m : T A} {k : Nat}

/-- Any reduct of the input's hidden body with an arbitrary replacement
    for its single free name. The parameter may depend on other inputs. -/
def Atom (c : Stages.Data) (X : Closed) (m : T A) :=
  ∃ f : Option Empty → T A, Red (sub f (item c 0 X)) m

theorem dark (h : Atom c X m) : Views.Dark m := by
  obtain ⟨f,r⟩ := h
  exact Views.darker (Views.darkSub (Exclusion.hidden _ _ _ _) f) r

theorem applyAtom (h : Atom c X m) (s : A → T B) : Atom c X (sub s m) := by
  obtain ⟨f,r⟩ := h
  have v := Probes.subRed s r
  rw [subSub] at v
  exact ⟨_,v⟩

theorem shape (h : Atom c X z) :
    ∃ b e, Red (recF c b ·ₗ w (Stages.index c 0) ·ₗ (b ·ₗ w X) ·ₗ e) z := by
  obtain ⟨f,r⟩ := h
  have h (x : Closed) : sub f (w x) = w x := by
    rw [w,subRen,BohmSeed.renAsSub]
    have d : (fun x : Empty => f (some x)) = (fun x => var (some x)) := by
      funext x; cases x
    rw [d]
  have aux (v e s : Body) : sub f (auxA v e s) = auxA (sub f v) (sub f e) (sub f s) := by
    simp only [auxA,sub,a3Sub,w,BohmSeed.shift,up,ren]
  have aux' (v e s d : Body) : sub f (auxB v e s d) = auxB (sub f v) (sub f e) (sub f s) (sub f d) := by
    simp only [auxB,sub,b2Sub,w,BohmSeed.shift,up,ren]
  simp only [item,stage,op,fAt,F,G,fstAux,sndAux,sub,FrontierResearch.Canonical.subF,
    FrontierResearch.Canonical.subG,aux,aux',h] at r
  exact ⟨sub f a,_,r⟩

theorem noStack (h : Atom c X z) (d : Red (item c (k+1) M ·ₗ q) z) : False := by
  obtain ⟨_,_,p⟩ := shape h
  obtain ⟨_,_,_,rfl,t⟩ := operator p
  obtain ⟨_,_,e,w,_⟩ := nonempty d
  cases e
  exact noLam (w.trans t)

/-- Change only the operator and the current slot back to their usual
    forms. The left tail is deliberately left arbitrary. -/
theorem ordinary (m : Choices.Menu) (x : Fixed (FrontierResearch.Canonical.outer (data m)) X)
    (h : Atom (data m) X z) (d : Red (stage (data m) k M q) z) :
    ∃ e, Beta (stage (data m) 0 X e) z := by
  let c := data m
  obtain ⟨b,e,p⟩ := shape h
  change Red (recF c a ·ₗ w (Stages.index c k) ·ₗ (a ·ₗ w M) ·ₗ q) z at d
  obtain ⟨_,_,l,r,_⟩ := seeAt p d
  have g := recover l r
  obtain ⟨t,v⟩ := Chooser.range m x
  have s : Beta (w c.e ·ₗ w t) (w X) := Factor.weaken v some
  have y : Beta (a ·ₗ w X) (b ·ₗ w X) :=
    (Beta.app .refl s.symm).trans ((read g (w t)).symm.trans (.app .refl s))
  exact ⟨e,(Beta.app (.app (.app g.symm .refl) y) .refl).trans p.sound⟩

end FrontierResearch.DuplicationGroups.Reader
