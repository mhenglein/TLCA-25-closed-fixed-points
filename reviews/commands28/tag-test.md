# Tag diagnostic and correction

[Back to the price review](ladder.md) · [Replay](../../notes/commands28/ladder-replay.md)

**Current status.** The final-tag argument below is an exploratory proposal preserved for review. The early declarations of proof in the scratch note should be read subject to this correction. The actual C021 extension is UNKNOWN. A reduction from the decoder to C does not prove that every stop lies below C. An ordinary price lower bound has to concern every spelling of a class. A delay on one spelling alone does not provide it. With the identity all classes have ordinary price zero and a literal application of the identity is enough to witness it on the unrestricted side. For the mixed upper bound on a tagged variant the final tag must also be an eligible free operand. The one-binder tags in this diagnostic do not have that property. Distinct normal two-binder tags would supply that narrower condition.

The diagnostic in fact inlined I or λx a.a x in W and supplied I in the unused code slot. It did not enumerate the states of the actual decoder. It tests two specific control programs, each at two tags. Its tag(k) has k+3 occurrences of the bound name. Heights 0–2 were explored to depth five, 3–4 to depth six, per side, counting ordinary single redex contractions anywhere. A bounded miss is UNKNOWN.

**Substitution correction.** [The archived reducer](../../experiments/commands28/raw_tag_control.py) failed to decrement indices above an eliminated binder. On λx.(λy.x) I it returned a dangling index in place of λx.x. [The repaired driver](../../experiments/commands28/tag_replay.py) checks this counterexample and recomputes every child set independently by assigning fresh names, substituting and converting back to indices. Both versions of the corrected calculation agree on every visited parent. At h=0, 18 parent comparisons per operator differ from the original over the two runs. For identity this changes 161 to 158 reachable terms per side. For the linear operator it changes 167 to 166. No bounded intersection was seen in the [corrected run](../../results/commands28/ladder/tag_replay.txt). We retain the [old output](../../results/commands28/ladder/raw_tag_control.txt) only to make the difference auditable.

The proposed exact occurrence argument also requires an invariant preventing tags from being independently assembled during decoding. It does not follow solely from linear use at the chosen call. We do not rely on this argument or on the attempted classifier case split. The [discount test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8153342533) is a separate route.

## Original plan and disputed sketch

# Fixed-price delayed tags

28 December 2026. Private scratch for issue #150, following `Moving.src`
and the `Deliver.brUse` correction. No repository or public changes.

## Question

Can one keep the exact compulsory delay `h` while producing infinitely many
pairwise inequivalent delayed fixed points by appending distinct normal tags
and passing each tag through the recursive call?

The baseline is

```text
W_h = lambda v q. (q box(ar) box(br)) (v I^h v q)
N_h = suspend_h(W_h)
X   = N_h I^h N_h Q
Q   = tr(encode(F)).
```

The tagged candidate will be checked in both forms:

```text
W_h^tag = lambda v q tag. (q box(ar) box(br)) (v I^h v q tag)
N_h^tag = suspend_h(W_h^tag)
X_tag   = N_h^tag I^h N_h^tag Q tag
```

and the single shared operator

```text
W_h^* = lambda v q tag. (q box(ar) box(br)) (v I^h v q tag)
N_h^* = suspend_h(W_h^*)
X_tag  = N_h^* I^h N_h^* Q tag.
```

The second form is preferable because every tag is a final argument of the
same normal suspended term. First test it with `F = I`, where fixedness is
literal and no classifier can erase a tag.

## First falsifiers and evidence

1. Check fixedness and the exact h-delay path for the shared `W_h^*`.
2. Check whether every beta reduct of `X_tag` retains exactly one literal tag
   occurrence; this must include weak-head stops before `Q box(ar) box(br)`
   decodes the second field.
3. Use tags with no proper closed subterms, e.g. distinct normal
   `e_i = lambda z. z^(i+2)`, and prove a common reduct cannot contain both
   `e_i` and `e_j`. This is the direct C019-style live-argument test.
4. Try to transfer the proof to an arbitrary classifier `F` using
   `Payload.shorten`; look for an F-redex that erases the recursive tagged
   argument. A single such example is a decisive obstruction to the general
   claim.
5. Compare the result with C019/C020/C025: distinguish a proof for the
   explicit identity control from a theorem for the actual classifier.

## Stop rule

Stop on an ordinary proof, a concrete erasing counterexample, or five failed
variants of the same weak-head obstruction. Archive exact controls, commands,
and limitations here. No source changes, agents, commits, or public posts.

---

# Fixed-price tagged witnesses: verdict and head audit

28 December 2026. Private ordinary proof sketch. The final conclusion is
split between an unconditional identity control and the classifier extension,
whose only non-formalized part is the tagged-head case split below.

## 1. Construction and fixedness

Use one shared operator with an explicit final tag argument:

```text
W_h^* = lambda v q t.
          (q box(ar) box(br)) (v I^h v q t)
N_h   = suspend_h(W_h^*)
X_t   = N_h I^h N_h Q t
Q     = tr(encode(F)).
```

Here `t` is a closed normal tag and `Q box(ar) box(br) ->* F` is the
`Deliver.read` path in `Moving.src`. The fixedness path is literal:

```text
X_t ->* W_h^* N_h Q t
    ->* (Q box(ar) box(br)) (N_h I^h N_h Q t)
    ->* F X_t.
```

The first prefix consumes exactly the `h` suspended binders. The final tag is
substituted once into the recursive call and is not inspected by the decoder.
Therefore every `X_t` is a closed fixed point of `F`, independently of the
tag's syntax.

The same outer-spine argument as `Slow.cost`/`Slow.spent` gives the price
bound with a final normal argument: if a reduction from `X_t` reaches an
abstraction, it spends at least `h` rounds removing the suspended binders.
The tag is a separate normal child, so it cannot create a competing redex.
The forward path to `F X_t` has the same fixed decoder overhead for every
tag. Thus all tags have the same exact delay profile at a fixed `h` (the
classifier comparison only needs the lower bound `h`).

## 2. A fully explicit control: `F = I`

For `F=I`, take `Q` to be the normal encoded code of `I`. Then the only
productive head path after the suspended prefix is

```text
W_h^* N_h Q t ->* I (N_h I^h N_h Q t) -> X_t.
```

Choose

```text
e_i = lambda z. z (z (... (z z)))
```

with `i+2` occurrences of `z`, using a fresh binder for each `i`. Each
`e_i` is beta-normal, has no proper closed subterm, and the `e_i` are pairwise
distinct. Every beta reduct of `X_(e_i)` retains exactly one occurrence of
that literal tag:

* an `N_h` binder ignores its `I` argument;
* each `W_h^*` binder substitutes the tag once in the recursive call;
* `Q box(ar) box(br)` is independent of the tag;
* the decoded `I` consumes the recursive call once and returns it; and
* reductions inside the recursive call cannot manufacture another tag or
  erase its unique occurrence.

Consequently a common reduct of `X_(e_i)` and `X_(e_j)` would contain both
literal tags. Since neither tag occurs in the fixed skeleton and neither has
a proper closed subterm, this is impossible for `i != j`. This proves an
infinite pairwise inequivalent family at every fixed `h` for the identity
control.

The same direct argument works for the genuinely non-erasing linear control
`F_lin = lambda x. lambda a. a x`: after the decoder, the first exposed body
is `lambda a. a X_t`, so an arbitrary common reduct either preserves the
pending tag or projects to a smaller common reduct of the two recursive
arguments. This gives an explicit fixed-price family for a nontrivial
non-identity `F`, though it is not itself the C025 classifier.

The bounded de-Bruijn enumeration in `tag_control.py` checks *all* one-step
beta contractions, including under binders, through depth five for `h=0,1,2`
and through depth six for `h=3,4`; all intersections of reachable states are
empty. The check is only evidence for the control, not the general theorem.

## 3. Classifier extension via `Payload.shorten`

Use the constant-list C025 control

```text
c = <const ident, s, d, t0>
F = classifier(c).
```

`Payload.constantList` says no listed endpoint is fixed. Since each tagged
`X_t` is fixed by the delay equation, `Payload.outside` gives
`¬ Listed c X_t` for every tag.

The intended separation proof is induction on the node count of a common
reduct `R` of `X_s` and `X_t`, with `s != t`. Factor both beta paths at their
weak heads. There are three cases:

1. **Suspended/pending prefix.** Before the decoder has consumed the second
   field, the outer spine is still an application and the literal final tag
   is retained. If both paths stop in this region, exact weak-head
   factorization gives a common reduct of the two literal normal tags, hence
   `s =beta t`, contradiction. If only one path is pending, the other exposed
   lambda cannot have the same root constructor.

2. **Pending decoder or recursive argument.** A common application endpoint
   splits into its operator and argument reductions. If the decoder has not
   yet exposed the classifier action, the argument branch gives a common
   reduct of the two tagged witnesses in a strictly smaller subterm. This is
   exactly the case that prevents a proof from assuming that the second
   field was already decoded.

3. **Exposed classifier output.** Once the decoder has exposed the literal
   classifier body, the two paths have reductions

   ```text
   Shorten.out (body c) U ->* R <-* Shorten.out (body c) V,
   X_s ->* U,                         X_t ->* V.
   ```

   Any reductions performed in `U` or `V` before the classifier contraction
   can be replayed under `Shorten.out`, so this remains true when the decoder
   exposes a partial body under the outer binder. Since `X_s` is off the
   C025 list, `Payload.shorten` supplies a common reduct `S` of `X_s` and
   `X_t` with `nodes S < nodes R`, contradicting the induction hypothesis.

This is the C019 pattern (`Shorten.separate`) with C020's classifier-specific
projection (`Payload.shorten`). It is stronger than merely saying that the
literal endpoints are distinct: arbitrary weak-head stops are either
tag-preserving pending states, a smaller argument comparison, or a genuine
`L(U),L(V)` comparison.

## 4. Limitation and exact unresolved formal obligation

There is a decisive obstruction for an arbitrary `F`: if
`F = lambda x.I`, then the same fixedness path gives
`X_t ->* F X_t -> I` for every tag. All tagged witnesses are therefore beta
equal to `I`, despite the final tag. Any general theorem must assume a
non-erasing classifier shape such as the C025 `Shorten.out` body.

The identity control is a complete ordinary proof. For the C025 classifier,
the remaining obligation is to formalize the finite tagged-head case split:

> every common reduct of two `X_t` paths either preserves the final tags,
> splits to a strictly smaller recursive argument, or lies below the literal
> classifier outputs `Shorten.out (body c) U` and
> `Shorten.out (body c) V`.

`Payload.shorten` alone does not establish this split; applying it directly
before proving the split would be circular. The split must explicitly allow
work under the pending decoder and under the recursive argument. If an
alternative decoder can consume an argument while erasing it before the
literal classifier body is exposed, the classifier extension fails; the
constant-list C025 decoder is designed to rule this out via its stage head
analysis.

## Status

* Identity control: PROVED informally; bounded all-redex control PASS.
* Same-h fixedness and delay: PROVED from the `Moving.src` equations,
  conditional only on the obvious extra final-normal-argument variant of
  `Slow.cost`.
* Constant-list classifier: strong ordinary proof sketch; pending a formal
  `taggedHeadCases` lemma combining weak-head factorization with
  `Payload.shorten`.

## Relation to the existing claims

`C019` supplies the exact descent pattern once pending tagged applications
are ruled out. `C020` supplies the classifier-specific `Payload.shorten`
projection, but only for an input known to avoid the listed fixed classes;
the constant-list control supplies that exclusion here. `C025` supplies the
uniform directed delay bound, but by itself says nothing about inequivalence
of separately tagged delayed witnesses. The new head split is the missing
bridge between the price theorem and the C019/C020 separation theorem.
