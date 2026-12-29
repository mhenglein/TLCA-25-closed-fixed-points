# Review of the stronger question about a single surface pair

28 December 2026 · [Read the disposition first](finite.md) · [Lean inputs](../../notes/commands28/finite-replay.md). The following are dated working notes. Local filenames identify the original trials. Where a claim changed, see the disposition above.

# Surface-uniqueness plan

Question from #150 comment 8156138782: audit whether one closed spelling y
can have an ordinary beta reduction to a root `W(F,m) · W(F,n)` for more
than one tag pair, especially in the coated C021 head.  The prompt's phrase
“two inequivalent values of m with m =β n” is parsed explicitly below: literal
inequivalence conflicts with `m =β n`, so test both the same-class pair
interpretation and the genuinely inequivalent-tag interpretation.

Blind tests before source details:

1. Check what ordinary beta reduction can preserve at a root.  Distinguish a
   root term reached by internal child reductions from a weak-head prefix that
   has never exposed the root; do not assume an abstraction is reached merely
   because the two children have a desired shape.
2. Try to construct one closed y with two distinct root outcomes using
   nondeterministic-looking beta choices, then use confluence and the exact
   syntax of W to look for a uniqueness proof.  Test the coated case where
   the outer Ω never weak-head normalizes.
3. If literal root uniqueness fails, bound the number of possible β-classes or
   identify the exact residual/weak-head hypothesis needed by the finite-prefix
   argument.  Record whether the result concerns `m =β n` (same class) or
   inequivalent m,n.

Stop at a counterexample, a proof, or five failed probes on one obstruction.
Keep all work private in this sibling; no repository, GitHub, automation or
public changes.

---

# Blind review before exact source audit

The literal wording “m and n inequivalent, with m =β n” is contradictory:
β-inequivalence is the negation of `Beta m n`.  I will therefore test two
separate readings:

* same-class surface: `m =β n`, asking whether one y can expose many literal
  representatives of that class at the root;
* different-class surface: `¬(m =β n)`, asking whether one y can expose two
  inequivalent W-halves.

Confluence alone does not force a unique reduct: a term can have many
beta-equivalent reducts and can contain a root redex whose children reduce in
different ways.  However, if the *whole root term* is literally
`W(F,m) W(F,n)`, the displayed syntax of W may make its tag fields recoverable.
The likely distinction is therefore:

* many same-class pairs may occur through different internal reductions or
  beta-expanded children, while all tag fields remain β-equivalent;
* two inequivalent tag pairs would require a single reduct of y to contain two
  incompatible literal W fields, which confluence/injectivity may rule out
  only if the comparison reaches the W root and not merely an internal prefix.

The coated head may hide this behind Ω: weak-head nontermination does not by
itself prevent an internal reduction under the outer application, so any
uniqueness proof must inspect arbitrary `Red`, not only weak-head paths.

This is an abstract starting point, not yet a lambda-term counterexample or
proof.

---

# Surface-pair controls (private)

Source: `lead/TraceTags.src`, SHA-256 `7981a393ff0a1aed16eb8d9ddcacf8c88b19159e04e8a2a45c7de1e9a8f24971`.

## Control 1: exposed F cannot return to a W-pair

The direct dependency compiles by stdin:

```lean
theorem exposed_no_pair (f : Frame F B)
    (h : Red (F ·ₗ X F n) (W F p ·ₗ W F q)) : False := f.stop h
```

This is just `Frame.stop`, and is PASS for both `plain` and `rigid` after choosing the corresponding frame.

## Failed stronger shortcut

I first tried to derive

```lean
Red (G F (W F n) m ·ₗ X F n) (W F p ·ₗ W F q) -> False
```

by composing `readG` with the proposed path and applying `Frame.stop`. Lean correctly rejects this: `readG` gives a *different branch* from `G ... X` to `F X`; it does not turn a path from `G ... X` into a path from `F X` to the same endpoint. Confluence only gives an unspecified common reduct, not a W-pair endpoint. Thus `Frame.stop` alone does not close the root-contracting branch.

This is the exact current obstruction: an endpoint can be made at a root contraction whose result is `G ... X`, and the path may continue by internal reductions before the `readG` route exposes `F`. A separate weak-head theorem for the actual `G` is required.

## Control 2: one non-root parallel application step

The following stdin theorem compiles with `-DwarningAsError=true` (the source imports and theorem diagnostics are otherwise unchanged):

```lean
theorem pairParApp (l : Par (W F m) (W F p)) (r : Par (W F n) (W F q)) :
    Beta m p ∧ Beta n q := by
  exact ⟨detects l.sound, detects r.sound⟩
```

Thus any `Par.app` step which leaves the displayed W-pair shape aligns both tag classes. Iterating this is the clean branch of the proposed surface proof. It says nothing about a `Par.root` step, exactly where the wrapper can be newly created.

## Control 3: conditional full path theorem

The following stdin check compiled from the pinned source with
`LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1 --stdin`.
It proves the stronger two-coordinate conclusion for any `Red` path, under
the sole missing weak-head premise `NoGPair`:

```lean
theorem pairRedAux (nr : ∀ {m n p q : Closed},
    ¬ Red (G F (W F n) m ·ₗ X F n) (W F p ·ₗ W F q))
    (h : Red (W F m ·ₗ W F n) z) (e : z = W F p ·ₗ W F q) :
    Beta m p ∧ Beta n q := by
  generalize hs : W F m ·ₗ W F n = s at h
  induction h generalizing m n p q with
  | refl =>
    cases e
    obtain ⟨lm,rm⟩ := app.inj hs
    have mp : m = p := inject lm
    have nq : n = q := inject rm
    exact ⟨mp ▸ .refl,nq ▸ .refl⟩
  | @step _ _ _ a rest ih =>
    cases a with
    | var => cases hs
    | lam a => cases hs
    | app l r =>
      obtain ⟨rfl,rfl⟩ := app.inj hs
      obtain ⟨m',lm,hm⟩ := half l
      obtain ⟨n',rn,hn⟩ := half r
      have z := ih (m := m') (n := n') (p := p) (q := q)
        (hs := by rw [hm,hn]) e
      exact ⟨lm.sound.trans z.1, rn.sound.trans z.2⟩
    | @root _ m0 p0 n0 q0 l r =>
      obtain ⟨left,right⟩ := app.inj hs
      have ll : Par (W F m) (lam p0) := by
        rw [left]
        exact .lam l
      have rr : Par (W F n) q0 := by
        rw [right]
        exact r
      obtain ⟨m',lm,heq⟩ := half ll
      obtain ⟨n',rn,rfl⟩ := half rr
      cases lam.inj heq
      rw [supply] at rest
      exact (nr (e ▸ rest)).elim

theorem pairRed (nr : ∀ {m n p q : Closed},
    ¬ Red (G F (W F n) m ·ₗ X F n) (W F p ·ₗ W F q))
    (h : Red (W F m ·ₗ W F n) (W F p ·ₗ W F q)) :
    Beta m p ∧ Beta n q :=
  pairRedAux nr h rfl
```

The root case is exact: `Par.root` under the source pair is first rewritten
to `G F (W F n') m' ·ₗ X F n'`, and `NoGPair` closes it. No assumption that
the two children at either endpoint are syntactically equal is used.

## Scope warning for the clarified surface quantifier

The theorem above is **not** yet the requested whole-source statement. It
starts from one displayed W-pair and proves a conclusion about a *directed*
reduct that is another displayed W-pair. The clarified target instead has a
single arbitrary closed `y` with two paths

```text
y ->* W F m · W F n       y ->* W F p · W F q
```

and only assumes `m =β n` and `p =β q`. Church--Rosser makes the two displayed
pairs β-convertible, but does not orient that conversion as a pair-to-pair
reduction. Therefore `pairRed` cannot be applied to those two paths. A second
missing ingredient is a surface-origin or β-invariant projection that recovers
the diagonal tag from an arbitrary common ancestor; `half` and `pairRed` only
control reductions after a W-pair has already been reached.

---

# Surface uniqueness review — first verdict

Status: **UNKNOWN / unresolved**, with a verified conditional reduction
lemma. I found no closed counterexample for either actual head, but I also did
not prove that a single closed source has only one diagonal W-pair class.

## Exact target

For one arbitrary closed `y`, assume

```text
y ->* W(F,m) W(F,n)       y ->* W(F,p) W(F,q)
m =β n                    p =β q.
```

The requested conclusion is `m =β p`. The two children at one endpoint need
not be syntactically equal; only their diagonal β-conditions are assumed.

The review used base `2d6fe3160a8816a06a16f183d0a870122a509a89`, draft
`ee3d683ed0a0f387e4872fba99973685d0f31d7b`, and the exact
`lead/TraceTags.src` input with SHA-256
`7981a393ff0a1aed16eb8d9ddcacf8c88b19159e04e8a2a45c7de1e9a8f24971`.
All material here is private and git-neutral.

## Verified controls

1. `Frame.stop` compiles for the two actual heads. It rules out a path
   `Red (F · X) (W(F,p) · W(F,q))` once the classifier head is already
   exposed.

2. A non-root parallel application step preserves both tag classes. The
   stdin theorem

   ```lean
   theorem pairParApp
       (l : Par (W F m) (W F p)) (r : Par (W F n) (W F q)) :
       Beta m p ∧ Beta n q := by
     exact ⟨detects l.sound, detects r.sound⟩
   ```

   passes with `LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -j1
   --stdin` from `formal/`.

3. I proved and kernel-checked the stronger conditional theorem `pairRed`:
   if no state of the form

   ```text
   G(F,W(F,n),m) · X(F,n)
   ```

   can reduce to a W-pair, then any directed reduction from one W-pair to a
   second W-pair forces `m =β p` and `n =β q`. The `Par.root` case is explicit:
   it rewrites the residual to exactly that G-state; the app case uses `half`
   and `detects`. The complete stdin proof is archived in `control1.md`.

## Decisive obstruction

The actual source exposes the outer pair by

```text
W(F,m) W(F,n)  ->  G(F,W(F,n),m) · X(F,n).
```

`readG` is a separate branch from `G(F,W(F,n),m) · X(F,n)` to `F · X(F,n)`.
It cannot be composed with an unrelated branch from the same G-state to a
W-pair. Lean rejects the tempting `readG` + `Frame.stop` shortcut for exactly
this source mismatch. Thus `Frame.stop` does not establish the needed
`NoGPair` lemma. A weak-head/no-return theorem for the literal G-state is still
needed even for the directed pair-to-pair subproblem.

More importantly, the clarified target is a **common ancestor**, not a
directed pair-to-pair path. From the two paths out of `y`, Church--Rosser gives
a common reduct of the two W-pairs, but does not orient that conversion as a
reduction from one W-pair to the other. Consequently `pairRed` is only a
conditional control, not a proof of the requested uniqueness. The remaining
needed statement is a surface-origin/β-invariant projection from any common
ancestor to the diagonal tag, or an equivalent theorem that every such
conversion can be oriented without contracting the outer W-pair.

## Attempts and disposition

- Direct `Frame.stop` on the G-state: **FAIL**, because `readG` and the target
  path are parallel alternatives, not composable paths.
- Generic confluence as tag extraction: **FAIL**, because it supplies only an
  unspecified common reduct and no tag projection.
- Induction on a directed W-pair path: **PASS conditionally**, yielding
  `pairRed` under `NoGPair`.
- Applying that induction to the two paths from `y`: **FAIL**, orientation is
  absent; the source is arbitrary and may create both surface pairs through
  different redex histories.
- Directly treating `half` as a backward/source lemma: **FAIL**, since `half`
  starts with a W wrapper as the source and says nothing about an arbitrary
  predecessor that reduces to one.

No finite bound follows from these controls. The finite fallback therefore
remains **UNKNOWN**, not refuted.

## Next decisive test

Prove or refute, separately for `F = classifier c` and
`F = coat (classifier c)`, the pair of lemmas:

1. `NoGPair`: no actual G-state above can reduce to any W-pair; and
2. `SurfaceOrigin`: if one closed `y` reduces to two diagonal W-pairs, then
   the two left tags are β-equivalent.

The first closes only the directed control. The second is the real missing
implication for the clarified whole-source question.
