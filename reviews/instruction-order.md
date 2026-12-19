# Review of the order of instructions

19 December 2026 · [Argument](../notes/instruction-order.md) · [Replay](../experiments/instruction-order/replay.py) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7859669210)

Reviewed against base `f874497585e51c1516e13a3536bd217ac525d8ea`. Main was `b93cc680`. The ordinary statements concern finite pure β. The strongest unrestricted statement here about projection, §2, also has the marked-term check below. No result here decides whether P and S in the one-list program agree.

## Issues checked

* Separate readers examined the single-step construction, its use in the actual closed trial, the two-round restriction and the stream comparison. A first attempted exposure omitted the padding around the spelling in the auxiliary slot. A raw print cannot reach arbitrary applications directly. The repaired exposure uses the actual B powers throughout. The right arm and the stationary early tests were read back with that correction.
* The one-step proof keeps the operator redex by contracting a different step under a lambda. It never uses η conversion. At a selected site the outer mark does not contract. Its eventual contraction on the projected side duplicates or erases its argument just as the requested step does.
* An initial candidate bound for two rounds counted occurrences in the original binder body. The example in §3 rules this out. The proof counts after the first selected development. In the constructor check retain the second choice as marks on applications, even if the temporary unary constructors would block a later use of their operators. We do not fire those second steps with the extra constructors in place. The statement tested here has precisely two source rounds.
* The finite-development calculation requires every redex at the old child to have an old ancestor via b. Allowing just one survivor made by an earlier step can invalidate the induction. Extra work inserted at the repeated child is also outside it. The padding change in §5 bounds a particular alternative in the [endpoint estimate](../notes/terminal-forks.md#5-the-alternative-actually-reached-at-a-first-disagreement). We retain the hypothesis N at least the length of b. The no-minimum conclusion in that paragraph concerns the indicated padding convention.
* In §6 the literal trial input W already contains both installed generators. They are normal at their formal arguments. There is no invocation of the printer to form W. Once j with the given trial exists the term Y(z) is available, and only after its approval is X(z) needed. The traversals give I or L_I as required, with k equal to I or K. The tail shift of a cell containing B^r[W] works by **actual** openings at its remaining W. The early alternative precedes those openings. Each read uses one sequence of second projections then the first projection, with no choice of which copy should have been advanced.
* The shortest-depth check (7) was suggested independently after the construction. It rules out using these trials as the first source of a merger. Replacing Q′ by Q at the outset would require an approval for P. The direct trial with empty b would fail its very first root test. Existence of some such approval is itself equivalent to the merger.

## Reproduction

From this checkout use

```sh
python3.12 -B experiments/instruction-order/replay.py
python3.13 -B experiments/instruction-order/replay.py
export LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/instruction-order/replay.py --stdin | lake env lean --stdin
```

The experiment SHA-256 is `43a2eda6c18c2c85e55ed38f93a121fe0bd6dec33030037cb35f26eb3eeb01d0`. It uses the base revision's existing residual, substitution and field helpers. It has no random inputs. Python 3.12.4 and 3.13.13 give

```json
{"one_round": [4, 2, 16, 4, 8, 2], "opening": 21, "squares": 1488, "stream": [[1, 0, 0], [1, 3, 6], [2, 4, 20], [3, 5, 45]], "two_rounds": [[1, 2, 1], [2, 4, 2], [2, 4, 2], [4, 16, 2]]}
```

The six one-round cases include a free variable, a step under a binder, nested choices and repeated self-application. All 36 target subsets are checked by projecting the single step across the constructed path and comparing the actual sets of positions. The projection routine checks both sides of each labelled square, with separate named and de Bruijn substitution. For two rounds the triples record the number of exposed I I positions in the first source development, subsets tested on those positions and maximum different patterns after copying. The second test uses one nested duplicator and four different first-round choices.

The last test uses D and Q′ with small normal placeholders of arities six and four for the two generators. The path to the field stops before operating them. The test checks its 21 steps, then the ordered histories for unrolling before and after advancing the seed, the number of charged tags and both arms of the reads including the last seed. The stream triples give u, k, tag count. It performs the checks at k up to five. It does not simulate approval, the installed program, the entire controller evaluation, the minimum over displays or the fixed set.

## Lean input

Lean 4.33.1 reports only `propext` and `Quot.sound` for `wholeSquare`. The term constructor `hit m n` denotes the marked redex (λ.m) n. The unmarked application constructor can also have an abstraction on the left. Every subset of old redexes has this representation, including subsets with nested members. A `Path` is the compatible transitive closure with reduction of either kind of redex, retaining marks by ordinary substitution. It has no rule for inserting new marks. `readH` erases the marks and `devH` develops them. The theorem proves the single initial mark, existence of the marked path for **every** requested final marked syntax over a reduct and both ordinary sides of its square. It does not identify particular administrative label values or formalize the list arguments.

```lean
import FrontierResearch

namespace FrontierResearch.SelectedApplications
inductive H : Type → Type 1 where
  | var {A} : A → H A
  | app {A} : H A → H A → H A
  | lam {A} : H (Option A) → H A
  | hit {A} : H (Option A) → H A → H A

open H
variable {A B C : Type}

def mapH {A B : Type} (f : A → B) : H A → H B
  | var x => var (f x)
  | app m n => app (mapH f m) (mapH f n)
  | lam m => lam (mapH (Option.map f) m)
  | hit m n => hit (mapH (Option.map f) m) (mapH f n)

def raiseH (s : A → H B) : Option A → H (Option B)
  | none => var none
  | some x => mapH some (s x)

def bindH {A B : Type} (s : A → H B) : H A → H B
  | var x => s x
  | app m n => app (bindH s m) (bindH s n)
  | lam m => lam (bindH (raiseH s) m)
  | hit m n => hit (bindH (raiseH s) m) (bindH s n)

def inst (n : H A) : Option A → H A
  | none => n
  | some x => var x

theorem bindMap (m : H A) (f : A → B) (s : B → H C) :
    bindH s (mapH f m) = bindH (fun x => s (f x)) m := by
  have eq {D E G : Type} (u : D → E) (t : E → H G) :
      (fun x => raiseH t (Option.map u x)) = raiseH (fun x => t (u x)) := by
    funext x; cases x <;> rfl
  induction m generalizing B C <;> simp_all only [mapH, bindH]

theorem bindId (m : H A) : bindH var m = m := by
  have eq {D : Type} : @raiseH D D var = var := by funext x; cases x <;> rfl
  induction m <;> simp_all only [bindH]

def readH {A : Type} : H A → T A
  | var x => T.var x
  | app a b => T.app (readH a) (readH b)
  | lam a => T.lam (readH a)
  | hit a b => T.app (T.lam (readH a)) (readH b)

def devH {A : Type} : H A → T A
  | var x => T.var x
  | app a b => T.app (devH a) (devH b)
  | lam a => T.lam (devH a)
  | hit a b => sub (plug (devH b)) (devH a)

theorem develops (h : H A) : Par (readH h) (devH h) := by
  induction h with
  | var x => exact .var x
  | app _ _ i j => exact .app i j
  | lam _ i => exact .lam i
  | hit _ _ i j => exact .root i j

theorem readMap (h : H A) (f : A → B) :
    readH (mapH f h) = ren f (readH h) := by
  induction h generalizing B <;> simp_all only [mapH, readH, ren]

theorem readBind (h : H A) (s : A → H B) :
    readH (bindH s h) = sub (fun x => readH (s x)) (readH h) := by
  have eq {D E : Type} (t : D → H E) :
      (fun x => readH (raiseH t x)) = up (fun x => readH (t x)) := by
    funext x; cases x <;> simp only [raiseH, up, readMap, readH]
  induction h generalizing B <;> simp_all only [readH, bindH, sub]

inductive Path : {A : Type} → H A → H A → Prop where
  | id {A : Type} {x : H A} : Path x x
  | trans {A : Type} {x y z : H A} : Path x y → Path y z → Path x z
  | app {A : Type} {x y z w : H A} : Path x y → Path z w → Path (app x z) (app y w)
  | lam {A : Type} {x y : H (Option A)} : Path x y → Path (lam x) (lam y)
  | hit {A : Type} {x y : H (Option A)} {z w : H A} :
      Path x y → Path z w → Path (hit x z) (hit y w)
  | fire {A : Type} {x : H (Option A)} {y : H A} :
      Path (app (lam x) y) (bindH (inst y) x)
  | take {A : Type} {x : H (Option A)} {y : H A} :
      Path (hit x y) (bindH (inst y) x)

theorem underlying {m n : H A} (p : Path m n) : Red (readH m) (readH n) := by
  have fire {D : Type} (x : H (Option D)) (y : H D) :
      Red (T.app (T.lam (readH x)) (readH y)) (readH (bindH (inst y) x)) := by
    have he : (fun i => readH (inst y i)) = plug (readH y) := by
      funext i; cases i <;> rfl
    rw [readBind, he]
    exact .step (.root (.refl _) (.refl _)) .refl
  induction p with
  | id => exact .refl
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact .app i j
  | lam _ i => exact .lam i
  | hit _ _ i j => exact .app (.lam i) j
  | fire | take => exact fire _ _

def driver : H A :=
  lam (lam (hit (app (var (some (some none))) (var none)) (var none)))

def encode {A : Type} : T A → H A
  | T.var x => var x
  | T.app x y => app (app driver (encode x)) (encode y)
  | T.lam x => lam (encode x)

theorem encodeMap (m : T A) (f : A → B) :
    encode (ren f m) = mapH f (encode m) := by
  induction m generalizing B <;> simp_all only [ren, encode, mapH, driver, Option.map]

theorem encodeSub (m : T A) (s : A → T B) :
    encode (sub s m) = bindH (fun x => encode (s x)) (encode m) := by
  have eq {D E : Type} (t : D → T E) :
      (fun x => encode (up t x)) = raiseH (fun x => encode (t x)) := by
    funext x; cases x <;> simp only [raiseH, up, encode, encodeMap]
  induction m generalizing B <;>
    simp_all only [sub, bindH, encode, driver, raiseH, mapH]

theorem expose (u v : H A) : Path (app (app driver u) v)
    (hit (app (mapH some u) (var none)) v) := by
  apply Path.trans (.app .fire .id)
  simp only [bindH, raiseH, inst]
  apply Path.trans .fire
  simp only [bindH, raiseH, inst]
  have e : bindH (raiseH (inst v)) (mapH some (mapH some u)) = mapH some u := by
    rw [bindMap, bindMap]
    exact (bindMap u some var).symm.trans (bindId _)
  rw [e]
  exact .id

theorem restore (u v : H A) : Path (app (app driver u) v) (app u v) := by
  apply Path.trans (expose u v)
  apply Path.trans .take
  simp only [bindH, inst, bindMap]
  rw [bindId]
  exact .id

theorem keep (u : H (Option A)) (v : H A) :
    Path (app (app driver (lam u)) v) (hit u v) := by
  apply Path.trans (expose _ _)
  apply Path.hit _ .id
  rw [mapH]
  apply Path.trans .fire
  rw [bindMap]
  have eq : (fun x : Option A => inst (var none) (Option.map some x)) = var := by
    funext x; cases x <;> rfl
  rw [eq, bindId]
  exact .id

theorem simulate {m n : T A} (p : Par m n) : Path (encode m) (encode n) := by
  induction p with
  | var x => exact .id
  | app _ _ i j => exact .app (.app .id i) j
  | lam _ i => exact .lam i
  | @root D m m' n n' _ _ i j =>
    have eq : (fun x => encode (plug n' x)) = inst (encode n') := by
      funext x; cases x <;> rfl
    rw [encodeSub, eq]
    exact (.trans (.app (.app .id (.lam i)) j)
            (.trans (restore _ _) .fire))

theorem pick (h : H A) : Path (encode (readH h)) h := by
  induction h with
  | var => exact .id
  | app _ _ i j => exact .trans (.app (.app .id i) j) (restore _ _)
  | lam _ i => exact .lam i
  | hit _ _ i j => exact .trans (.app (.app .id (.lam i)) j) (keep _ _)

def abstractAt {A B : Type} (c : B) (f : A → B) : T A → H B
  | T.var x => var (f x)
  | T.app x y => app (app (var c) (abstractAt c f x)) (abstractAt c f y)
  | T.lam x => lam (abstractAt (some c) (Option.map f) x)

theorem install (m : T A) (c : B) (f : A → B) (s : B → H A)
    (hc : s c = driver) (hf : ∀ x, s (f x) = var x) :
    bindH s (abstractAt c f m) = encode m := by
  induction m generalizing B with
  | var x => exact hf x
  | app _ _ i j => simp only [abstractAt, bindH, hc, encode, i _ _ _ hc hf, j _ _ _ hc hf]
  | lam _ i =>
    rw [abstractAt, bindH, encode, i]
    · rw [raiseH, hc]; rfl
    · intro x
      cases x with
      | none => rfl
      | some x => simp only [Option.map, raiseH, hf, mapH]

def start (m : T A) := app (lam (abstractAt none some m)) driver

def marks {A : Type} : H A → Nat
  | var _ => 0
  | app x y => marks x + marks y
  | lam x => marks x
  | hit x y => 1 + marks x + marks y

theorem uniqueMark (m : T A) : marks (start m) = 1 := by
  have h {D : Type} (x : T D) {E : Type} (c : E) (f : D → E) :
      marks (abstractAt c f x) = 0 := by
    induction x generalizing E <;> simp_all only [marks, abstractAt, Nat.add_zero]
  unfold start
  rw [marks, marks, h]
  rfl

theorem universal (m : T A) (h : H A) (p : Red m (readH h)) :
    Path (start m) h := by
  apply Path.trans .fire
  rw [install m none some (inst driver) rfl (fun _ => rfl)]
  suffices s : ∀ {u v : T A}, Red u v → Path (encode u) (encode v) from
    .trans (s p) (pick h)
  intro u v q
  induction q with
  | refl => exact .id
  | step h _ i => exact .trans (simulate h) i

theorem devMap (h : H A) (f : A → B) :
    devH (mapH f h) = ren f (devH h) := by
  induction h generalizing B <;> simp_all only [mapH, devH, ren, contractRen]

theorem devBind (h : H A) (s : A → H B) :
    devH (bindH s h) = sub (fun x => devH (s x)) (devH h) := by
  have eq {D E : Type} (t : D → H E) :
      (fun x => devH (raiseH t x)) = up (fun x => devH (t x)) := by
    funext x; cases x <;> simp only [raiseH, up, devMap, devH]
  induction h generalizing B <;> simp_all only [devH, bindH, sub, contractSub]

theorem projectHit {a b : T (Option A)} {c d : T A} (p : Red a b) (q : Red c d) :
    Red (sub (plug c) a) (sub (plug d) b) := by
  apply Red.trans (p.map (f := sub (plug c)) (fun h => h.contract (.refl c)))
  exact q.map (f := fun v => sub (plug v) b) (fun h => (Par.refl b).contract h)

theorem otherSide {m n : H A} (p : Path m n) : Red (devH m) (devH n) := by
  have e {D : Type} (x : H (Option D)) (y : H D) :
      devH (bindH (inst y) x) = sub (plug (devH y)) (devH x) := by
    have he : (fun i => devH (inst y i)) = plug (devH y) := by
      funext i; cases i <;> rfl
    rw [devBind, he]
  induction p with
  | id => exact .refl
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact .app i j
  | lam _ i => exact .lam i
  | hit _ _ i j => exact projectHit i j
  | fire => rw [e]; exact .step (.root (.refl _) (.refl _)) .refl
  | take => rw [e]; exact .refl

theorem wholeSquare (m : T A) (h : H A) (p : Red m (readH h)) :
    marks (start m) = 1 ∧ Path (start m) h ∧
    Red (readH (start m)) (readH h) ∧ Red (devH (start m)) (devH h) ∧
    Par (readH (start m)) (devH (start m)) ∧ Par (readH h) (devH h) :=
  ⟨uniqueMark m, universal m h p, underlying (universal m h p),
   otherSide (universal m h p), develops _, develops _⟩

#print axioms wholeSquare
end FrontierResearch.SelectedApplications
```
