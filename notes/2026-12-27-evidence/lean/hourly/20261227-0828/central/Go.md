# Go.lean

Historical Lean input for hourly/20261227-0828/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
def bare {A : Type} : W A → T A
 | v _ x => .var x
 | a _ f x => .app (bare f) (bare x)
 | l _ t => .lam (bare t)

theorem barePaint (b : Bool) (x : W A) : bare (paint b x) = bare x := by cases x <;> rfl
theorem seeBare (h : Nat → Bool) (u : D A B) : bare (view h u) = drop u := by
   induction u <;> simp only [bare,view,drop,barePaint, *]

theorem realize (m : D A B) (s : Move (view h m) y) :
    ∃ o, Step m o ∧ view h o = y := by
  induction m with
  | var => rw [view] at s;cases s
  | tag b _ ih =>
    obtain ⟨_,u,f⟩ := ih s
    exact ⟨_,.use b u,f⟩
  | box i b r d ih =>
    obtain ⟨_,p,e⟩ := unPaint (b && h i) (view h d) s
    obtain ⟨_,u,f⟩ := ih p
    exact ⟨_,.region i b r u,by rw [view,f,e]⟩
  | lam d ih =>
    rw [view] at s
    cases s with
    | under _ k =>
      obtain ⟨_,u,f⟩ := ih k
      exact ⟨_,.under u,by rw [view,f]⟩
  | app f t l r =>
    rw [view] at s
    generalize z : view h f = g at s
    cases s with
    | left _ _ k =>
      rw [← z] at k
      obtain ⟨_,u,e⟩ := l k
      exact ⟨_,.pair u (.refl _),by rw [view,e]⟩
    | right _ _ k =>
      obtain ⟨_,u,e⟩ := r k
      exact ⟨_,.pair (.refl _) u,by rw [view,z,e]⟩
    | beta _ c body =>
      have fh : drop f = T.lam (bare body) := by rw [← seeBare h,z];rfl
      obtain ⟨_,b⟩ := ready f fh t
      obtain ⟨d,w,p,e⟩ := seeHit (h:=h) b
      rw [z] at p
      cases p
      exact ⟨_,.root b (.refl _) (.refl _) b, by rw [e,paint0]⟩

inductive Walk : W A → W A → Prop
 | refl (x : W A) : Walk x x
 | more {x y z : W A} : Move x y → Walk y z → Walk x z

theorem Walk.real (b : Walk x y) (m : D A B) (e : view h m = x) :
    ∃ o, Path m o ∧ view h o = y := by
  induction b generalizing m with
  | refl => exact ⟨_,.refl _,e⟩
  | more d _ ih =>
    rw [← e] at d
    obtain ⟨_,k,f⟩ := realize m d
    obtain ⟨_,t,w⟩ := ih _ f
    exact ⟨_,.cons k t,w⟩

theorem supplied {m n : D A B} (b : Path m n) (f : A → D C E) (g : B → E) :
    Path (ps f g m) (ps f g n) := by
  induction b with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (s.supplied g (fun i => .refl (f i))) ih

theorem selector (m : D A B) {i : A} (red : Red (drop m) (.var i))
    (h : Nat → Bool) (s : A → D C E) (g : B → E) :
    ∃ o b, Path (ps s g m) o ∧ view h o = paint b (view h (s i)) := by
  obtain ⟨t,p,e⟩ := liftPath m red
  have b := seeBare h t
  rw [e] at b
  obtain ⟨r,z⟩ : ∃ r, view h t = v r i := by
    cases z : view h t with
    | v r j => rw [z] at b;cases b;exact ⟨r,rfl⟩
    | l | a => rw [z] at b;cases b
  exact ⟨_,r,supplied p s g,by rw [seePs,z];rfl⟩
#print axioms Walk.real
#print axioms selector

```
