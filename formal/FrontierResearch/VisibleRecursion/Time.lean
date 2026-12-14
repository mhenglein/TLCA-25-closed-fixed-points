import FrontierResearch.Directed.Budget
import FrontierResearch.Tail

/-! A time budget counts parallel rounds, including idle ones. A conversion
    of one argument has an overhead independent of the outer observer. -/
namespace FrontierResearch.VisibleRecursion.Time
open T BohmView BohmSeed Bohm Directed.Budget
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

def Within (i : Nat) (X : Closed) (v : View Empty) : Prop :=
  ∃ q, Rounds i X q ∧ See none id q v

theorem eventual (a : Within i X v) : Reads X v := by
  obtain ⟨_,d,b⟩ := a
  exact ⟨_,erase d,b⟩

theorem budget (a : Reads X v) : ∃ i, Within i X v := by
  obtain ⟨q,d,b⟩ := a
  obtain ⟨i,t⟩ := count d
  exact ⟨i,q,t,b⟩

theorem extend (a : Within i X v) (e : i ≤ j) : Within j X v := by
  obtain ⟨_,d,b⟩ := a
  exact ⟨_,pad d e,b⟩

theorem faster (a : Within i X v) (r : Red X Y) : Within i Y v := by
  obtain ⟨_,d,b⟩ := a
  obtain ⟨_,c,u⟩ := rectangle d r
  exact ⟨_,c,b.red u⟩

theorem prepend (a : Within i Y v) (d : Rounds j X Y) : Within (i+j) X v := by
  obtain ⟨_,r,b⟩ := a
  rw [Nat.add_comm]
  exact ⟨_,append d r,b⟩

theorem shiftTime (e : Compare j Y X) (a : Within i (H ·ₗ X) v) :
    Within (i+j) (H ·ₗ Y) v := by
  obtain ⟨_,r,s⟩ := e
  exact prepend (faster a (.app .refl s)) (Directed.Budget.map (app H)
    (fun d => .app (.refl _) d) r)

variable {A B C : Type} {m : T A} {s : A → T B} {f : C → A} {g : C → B}

theorem recover {w : View C} (d : Probes.inert s)
    (a : ∀ x y, s x = var (g y) → x = f y) (r : See none g (sub s m) w) :
    See none f m w := by
  induction m generalizing B C with
  | var x =>
    rw [sub] at r
    rcases d x with ⟨y,e⟩ | e
    · rw [e] at r
      cases r with
      | skip => exact .skip
      | sym => rw [a _ _ e]; exact .sym
    · rw [e] at r
      cases r with
      | skip => exact .skip
      | ap u z _ =>
        obtain ⟨_,q⟩ := z.headed u
        cases q
  | app _ _ l r' =>
    cases r with
    | skip => exact .skip
    | ap u z w => exact .ap u (l d a z) (r' d a w)
  | lam _ ih =>
    cases r with
    | skip => exact .skip
    | abs z =>
      apply See.abs
      refine ih (Probes.inertUp d) ?_ z
      intro x y b
      cases x with
      | none => cases y <;> first | rfl | cases b
      | some x =>
        rw [up] at b
        rcases d x with ⟨u,r⟩ | r
        · rw [r] at b
          cases y with
          | none => cases b
          | some y =>
            change var (some u) = var (some (g y)) at b
            cases Option.some.inj (T.var.inj b)
            exact congrArg some (a _ _ r)
        · rw [r] at b
          contradiction

def bottom : Bool → Closed := fun _ => Probes.loopZero

theorem openBottom {t : T Bool} (a : Reads (sub bottom t) v) :
    Observes Empty.elim t v := by
  have b : Probes.inert bottom := fun _ => .inr rfl
  obtain ⟨_,d,u⟩ := a
  obtain ⟨_,r,e⟩ := Probes.pullRed b d
  rw [← e] at u
  exact ⟨_,r,recover b (fun _ y => nomatch y) u⟩

/-- Observations at the two opposite specializations suffice. No cost
    bound for this combination or uniform choice of preimage is assumed. -/
theorem both {t : T Bool} {W : Closed}
    (a : Reads (sub (fill W Probes.loopZero) t) v)
    (b : Reads (sub (fill Probes.loopZero W) t) v) (x y : Closed) :
    Reads (sub (fill x y) t) v := by
  have left : Mask false t (sub (fill (closedIn W) (var true)) t) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have right : Mask true t (sub (fill (var false) (closedIn W)) t) :=
    Mask.inst _ _ _ (by intro d hd; cases d <;> first | contradiction | rfl)
  have q : Observes Empty.elim t v := by
    refine twoAxes left right ?_ ?_ (by decide) (fun j => nomatch j) (fun j => nomatch j)
    · apply openBottom
      rw [subFill,closedSub,closedSelf]
      exact a
    · apply openBottom
      rw [subFill,closedSub,closedSelf]
      exact b
  exact q.instantiate (s := fill x y) (g := id) (fun j => nomatch j)

end FrontierResearch.VisibleRecursion.Time
