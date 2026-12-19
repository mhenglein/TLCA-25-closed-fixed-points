# Checking the extra argument

19 December 2026 · [Argument](../notes/spare-argument.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865793852) · Base `d8683a51ffc6c8c90c4b854618b31c56043ed0e2`

## Proof checks

* **Independent symbols.** One review tested the original single-operator argument. A second pass checked the simultaneous indices, in particular nonnormal labels copied under extra binders and the case where F z retains z but F² z loses it. Only operators erasing the input at the **first** step are removed from the grammar. For example, with K′ = λu v.v and standard Church pairs, F z = ⟨z K′,I⟩ keeps z while its square gives ⟨I,I⟩. The extension to mutually recursive constants uses a projection proof in each direction. No arbitrary element of the target is assumed to be a tuple.
* **Open reading.** The private name in a pending call locates the operator binder, which is then applied to the final operand. This is necessary for (6), where the operand can be an ordinary abstraction. Added the freshness condition for intermediate proofs after review. Equality at all closed fillings is insufficient to justify an open β-equality.
* **Periods.** Two readings checked the difference between the existence of an open period for F, a closed period for H_F, and a closed period for F. The period comparison assigns any returning term to one constant. For the translated side one must verify the equation on this arbitrary term, which need not be in the image. The c.e. test for absence uses finite proofs, with only *positive* conversion certificates identifying any symbols. An enumeration can name symbols by arbitrary representatives and include an identification rule with such a certificate.
* **Inverse.** Independent reviewers suggested testing an arbitrary homomorphism whose image contains Ω. Both possible left identities fix every member of the image. The arbitrary second probe version of the [probe proof](../formal/FrontierResearch/Probes.lean#L117) below handles even a divergent second probe. For the actual homomorphism question it suffices to have two distinct values in the image, one of which equals Ω, with no decision procedure for the range.
* **Groups.** A separate review of §6 checked generation cuts after copying and erasure, the fixed k as b grows, the join for repeated and distinct requests and the application to §1. Different tags at a given Q give disjoint literal redexes even after reductions **at the marked root** because we track only the new whole call. The tree is inserted by conversion before taking a common reduct. No forward expansion of a fixed term is assumed. The proof specializes z to the group's own centre. It does not give persistent sites in all H X, unlike the different setting in [Deed box](../notes/deed-box.md). The multiplicity statement has no bound on the time taken to reach the common reduct.

## Focused replay

From `formal/` with dependencies available, pass the block below to `lake env lean --stdin` with one thread. The [parallel relation](../formal/FrontierResearch.lean#L112) and [inert substitution proof](../formal/FrontierResearch/Probes.lean#L79) are used in the base translation and probe checks. The four axiom reports printed just `propext` and `Quot.sound`. The first check gives a contradiction from an image element proved different from Ω together with a hit of Ω. The second rules out the retraction. The last two give the β-equivalence test for the unextended D and fixedness of the literal call, for arbitrary f before specializing f to D(F).

The grammar with new symbols, period theorem, arity extension and §6 are ordinary arguments. No kernel verification of those claims or of the unrestricted fixed count is asserted.

```lean
import FrontierResearch.Contexts
import FrontierResearch.Probes
open FrontierResearch T
namespace Spare
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {x y z p q : T A}

def I : T A := lam (var none)

def D {A : Type} : T A → T A
  | var v => var v
  | lam m => const (lam (D m))
  | app m n => D m ⋅ₗ I ⋅ₗ D n

theorem renConst (m : T A) (f : A → B) :
    ren f (const m) = const (ren f m) := by
  simp only [const,ren,renRen]
  rfl

theorem liftD (m : T A) (f : A → B) : D (ren f m) = ren f (D m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => simp only [D,ren,l,r]; rfl
  | lam m ih =>
    simp only [D,ren,ih,renConst]

theorem subD (m : T A) (s : A → T B) :
    D (sub s m) = sub (fun a => D (s a)) (D m) := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => simp only [D,sub,l,r]; rfl
  | lam m ih =>
    simp only [D,sub,ih]
    have e : (fun a => D (up s a)) = up (fun a => D (s a)) := by
      funext a
      cases a with
      | none => rfl
      | some v => exact liftD _ _
    rw [e]
    unfold const
    rw [sub,BohmSeed.shift,sub]

theorem preserve (h : Beta x y) : Beta (D x) (D y) := by
  induction h with
  | refl => exact .refl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact .app (.app i .refl) j
  | lam _ i => exact BohmSeed.constCongr (.lam i)
  | @root A m n =>
    have e : (fun a => D (plug n a)) = plug (D n) := by
      funext a
      cases a <;> rfl
    rw [D,D,subD,e]
    exact (Beta.app (constApply _ _) .refl).trans .root
inductive Read : {A : Type} → T A → T A → Prop where
  | var {A : Type} (v : A) : Read (.var v) (.var v)
  | lam {A : Type} {m n : T (Option A)} : Read m n → Read (const (.lam m)) (.lam n)
  | full {A : Type} {m n a b : T A} : Read m n → Read a b → Read (m ⋅ₗ I ⋅ₗ a) (n ⋅ₗ b)
  | half {A : Type} {m n : T (Option A)} {a b : T A} :
      Read m n → Read a b → Read (T.lam m ⋅ₗ a) (T.lam n ⋅ₗ b)

theorem canonical (x : T A) : Read (D x) x := by
  induction x with
  | var a => exact .var a
  | lam _ i => exact .lam i
  | app _ _ i j => exact .full i j

theorem Read.rename (h : Read x y) (f : A → B) : Read (ren f x) (ren f y) := by
  induction h generalizing B with
  | var => exact .var _
  | lam _ i => rw [renConst,ren,ren]; exact .lam (i _)
  | full _ _ i j => exact .full (i f) (j f)
  | half _ _ i j => exact .half (i _) (j f)

theorem Read.repl (h : Read x y) {s t : A → T B} (d : ∀ v, Read (s v) (t v)) :
    Read (sub s x) (sub t y) := by
  have lifts {U V : Type} {a b : U → T V} (e : ∀ v, Read (a v) (b v)) :
      ∀ v, Read (up a v) (up b v) := by
    rintro (_|v)
    · exact .var _
    · exact (e v).rename some
  induction h generalizing B with
  | var => exact d _
  | lam _ i =>
    unfold const
    rw [sub,BohmSeed.shift,sub,sub]
    exact .lam (i (lifts d))
  | full _ _ i j => exact .full (i d) (j d)
  | half _ _ i j => exact .half (i (lifts d)) (j d)

theorem Read.under {m : T (Option A)} (a : Read x y)
    (eq : x = const (T.lam m)) : ∃ n, y = T.lam n ∧ Read m n := by
  cases a with
  | lam h =>
    have e := Generator.renInj some (fun _ _ => Option.some.inj) (T.lam.inj eq)
    cases T.lam.inj e
    exact ⟨_,rfl,h⟩
  | var => cases eq
  | full => cases eq
  | half => cases eq

theorem Read.unique (a : Read x y) (b : Read x z) : y = z := by
  induction a with
  | var => cases b; rfl
  | lam _ i =>
    obtain ⟨_,rfl,h⟩ := b.under rfl
    exact congrArg T.lam (i h)
  | full _ _ i j =>
    cases b
    congr 1 <;> first | exact i (by assumption) | exact j (by assumption) | exact congrArg T.lam (i (by assumption))
  | half _ _ i j =>
    cases b
    congr 1 <;> first | exact i (by assumption) | exact j (by assumption) | exact congrArg T.lam (i (by assumption))
theorem Read.advance (a : Read x y) (e : Par x z) : ∃ w, Read z w ∧ Par y w := by
  induction a with
  | var => cases e; exact ⟨_,.var _,.var _⟩
  | @lam A m n _ ih =>
    cases e with
    | lam p =>
      obtain ⟨_,q,rfl⟩ := Recurrence.unrenameStep (T.lam m) p
      cases q with
      | lam b =>
        obtain ⟨_,u,v⟩ := ih b
        exact ⟨_,.lam u,.lam v⟩
  | @full A m n u v ma _ ih jh =>
    cases e with
    | app l r =>
      obtain ⟨_,nr,pr⟩ := jh r
      cases l with
      | app f i =>
        obtain ⟨_,nf,pf⟩ := ih f
        cases i with
        | lam j => cases j; exact ⟨_,.full nf nr,.app pf pr⟩
      | root f i =>
        cases ma with
        | @lam _ body _ h =>
          obtain ⟨_,p,rfl⟩ := Recurrence.unrenameStep (T.lam body) f
          cases p with
          | lam b =>
            obtain ⟨_,nx,px⟩ := ih ((Par.lam b).rename some |>.lam)
            obtain ⟨_,rfl,s⟩ := nx.under rfl
            rw [cancel]
            exact ⟨_,.half s nr,.app px pr⟩
  | half _ _ ih jh =>
    cases e with
    | app l r =>
      cases l with
      | lam q =>
        obtain ⟨_,a,b⟩ := ih q
        obtain ⟨_,c,d⟩ := jh r
        exact ⟨_,.half a c,.app (.lam b) d⟩
    | root l r =>
      obtain ⟨_,a,b⟩ := ih l
      obtain ⟨_,c,d⟩ := jh r
      refine ⟨_,a.repl ?_,.root b d⟩
      rintro (_|v)
      · exact c
      · exact .var _

theorem Read.path (a : Read x y) (e : Red x z) : ∃ w, Read z w ∧ Red y w := by
  induction e generalizing y with
  | refl => exact ⟨_,a,.refl⟩
  | step u _ i =>
    obtain ⟨_,b,f⟩ := a.advance u
    obtain ⟨_,c,g⟩ := i b
    exact ⟨_,c,.step f g⟩

theorem faithful : Beta (D x) (D y) ↔ Beta x y := by
  refine ⟨fun h => ?_,preserve⟩
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  obtain ⟨_,a,l⟩ := (canonical x).path p
  obtain ⟨_,b,r⟩ := (canonical y).path q
  cases a.unique b
  exact l.sound.trans r.sound.symm
def core (f : Closed) : Closed :=
  lam (lam (ren some (ren some f) ⋅ₗ I ⋅ₗ
    (var none ⋅ₗ var (some none) ⋅ₗ var none)))

def solution (f t : Closed) := core f ⋅ₗ t ⋅ₗ core f

theorem actual (f t : Closed) : Fixed (f ⋅ₗ I) (solution f t) := by
  apply Beta.symm
  unfold solution
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [core,sub,BohmSeed.shift,cancel,up,plug,I]
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .refl


theorem binder {a : A} (path : Red (x ⋅ₗ y) (var a)) : ∃ b, Red x (lam b) := by
  generalize h : x ⋅ₗ y = v at path
  generalize h' : var a = w at path
  induction path generalizing x y with
  | refl => cases h; contradiction
  | step p _ i =>
    cases h
    cases p with
    | root => exact ⟨_,.refl⟩
    | app l _ =>
      obtain ⟨_,d⟩ := i rfl h'
      exact ⟨_,.step l d⟩

open Factor (omegaTerm omegaControl)
theorem isI {j a : Closed} (u : Fixed j omegaTerm) (v : Fixed j a)
    (ne : ¬ Beta omegaTerm a) :
    Beta j ident := by
  let m := ren (Empty.elim : Empty → Unit) j ⋅ₗ var ()
  have h (x : Closed) : sub (fun _ => x) m = j ⋅ₗ x := by
    unfold m
    rw [sub,subRen]
    have e : (fun _ : Empty => x) = var := by funext a; cases a
    rw [e,subId,sub]
  have p : Beta (sub (fun _ => omegaTerm) m) omegaTerm := by rw [h]; exact u
  have r : Red m (var ()) := by
    obtain ⟨_,p,q⟩ := churchRosser.mp p
    rw [omegaControl.2.1 _ q] at p
    obtain ⟨w,d,e⟩ := Probes.pullRed (s := fun _ : Unit => omegaTerm)
      (fun _ => .inr rfl) p
    cases w with
    | var => exact d
    | lam => cases e
    | app l s =>
      obtain ⟨g,r⟩ := T.app.inj e
      have same {t : T Unit} (ht : sub (fun _ => omegaTerm) t = Factor.self) :
          sub (fun _ => a) t = Factor.self :=
        (Probes.normalUnchanged (s := fun _ => omegaTerm) (m := t)
          (by rw [ht]; rfl) (by intro _ k; cases k)).trans ht
      have w := Probes.subRed (fun _ => a) d
      rw [h,sub,same g,same r] at w
      exact False.elim (ne (w.sound.symm.trans v))
  have a := Generator.renameRed r (fun _ => (none : Option Empty))
  unfold m at a
  simp only [ren,renRen] at a
  have t : (fun _ : Empty => (none : Option Empty)) = some := by funext w; cases w
  rw [t] at a
  obtain ⟨_,l⟩ := binder a
  obtain ⟨b,d,e⟩ := Recurrence.unrename j l
  cases b with
  | var | app => contradiction
  | lam b => exact d.sound.trans (.lam ((Generator.openRed d).sound.symm.trans a.sound))

theorem collapse (h : Closed → Closed)
    (respect : ∀ {a b}, Beta a b → Beta (h a) (h b))
    (star : ∀ a b, Beta (h (a ⋅ₗ I ⋅ₗ b)) (h a ⋅ₗ h b))
    (d : Closed) (hit : Beta (h d) omegaTerm) (a : Closed)
    (ne : ¬ Beta omegaTerm (h a)) : False := by
  have both (v : Closed) (u : Beta (v ⋅ₗ I) ident) : Beta (h v) ident := by
    have fixes (w : Closed) : Fixed (h v) (h w) :=
      (star v w).symm.trans (respect ((Beta.app u .refl).trans (identFixed w)))
    exact isI ((Beta.app .refl hit.symm).trans ((fixes _).trans hit)) (fixes _) ne
  have eq : Beta (h ident) (h (D ident)) :=
    (both _ (identFixed I)).trans (both _ (constApply ident I)).symm
  let c : Closed := const (lam (var none ⋅ₗ ren some (const d) ⋅ₗ ren some a))
  have step (v : Closed) : Beta (h c ⋅ₗ h v) (h (v ⋅ₗ const d ⋅ₗ a)) := by
    apply (star c v).symm.trans
    apply respect
    apply (Beta.app (constApply _ _) .refl).trans
    apply Beta.root.trans
    rw [sub,sub,cancel,cancel]
    exact .refl
  have e := (step ident).symm.trans ((Beta.app .refl eq).trans (step (D ident)))
  apply ne
  exact hit.symm.trans ((respect ((Beta.app (identFixed _) .refl).trans
    (constApply d a))).symm.trans (e.trans (respect
     ((Beta.app (constApply ident _) .refl).trans (identFixed a)))))

theorem noReturn (h : Closed → Closed)
    (respect : ∀ {a b}, Beta a b → Beta (h a) (h b))
    (star : ∀ a b, Beta (h (a ⋅ₗ I ⋅ₗ b)) (h a ⋅ₗ h b))
    (base : ∀ a, Beta (h (D a)) a) : False :=
  collapse h respect star _ (base _) (D ident) (fun e => Probes.omegaNotI (e.trans (base _)))

#print axioms collapse
#print axioms noReturn
#print axioms faithful
#print axioms actual
end Spare
```
