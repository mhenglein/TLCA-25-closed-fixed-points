[Back to the price review](price.md) · [Earlier argument](../../notes/commands28/row-images.md)

# Audit of the replacement strict lemma in [four-step](../../notes/commands28/four-step.md)

28 December 2026. Independent review of the earlier argument.

## Question

Does the replacement strict-reading argument, and its use in the existing
word construction, silently assume `D b = b` (or any other fixedness of the
second anchor), despite claiming to use only `D a = a` and `R^p b = b`?

## Dependency audit

| location / operation | actual fact used | verdict |
| --- | --- | --- |
| distance of `D^n d` from `a` | `D a = a`; `R^p b = b`; the finite `N_(pn)` diagonal/row calculation | safe. The lower-bound calculation never applies `D` to `b`. |
| strict reply `t = K c` | `L a = a` and `Q d` is not adjacent to `a` | safe for powers (`D^r a=a`, `D^r d` is two steps from `a`), and for the one constant (`K b(d)=b`, four steps from `a`). No `D b=b`. |
| permanent-wait marker descent | only the impossible open comparison and the clean-stage/zero marker argument | semantic fixedness is not used after the reply is ruled out. The proof does not invoke an anchor return. |
| exclusion of `D^r(t u)=a` or `b` | pair the power with `K a` or `K b` in the strict test; choose the other operand independently | safe; this is exactly why the new mixed pairs include `K a`/power and power/`K b`. |
| ordinary history equation | for `i <= j`, `D^l(t_i x)` becomes `D^(l+j-i)(t_j x)` | safe. Only `D` powers are inserted; `j >= i` makes the exponent nonnegative. |
| weak-head word identities `C C = C Q C`, `C^3=C^2`, and `A B A=A` | literal composition equations and the self-instruction | safe. These are syntactic and do not require any observer to fix `a` or `b`. Keep the old word retraction `A` distinct from the problem diagonal `D`. |
| safety of labels `a,b` in the word induction | no power of `D` applied to `t_j u` can be `a` or `b` | safe if the strict marker lemma is accepted for all specified common reducts. No use of `D b=b`. |
| safety of `J x` labels | a power-observed `t_j` call cannot have a common reduct with a word whose second field is a literal abstraction; strict descent and binder cancellation | safe under the same all-reductions lemma; no anchor fixedness. |
| first permanent-wait stream replacement | active cell `h` has `k <= h <= j`, so `t_k` is replaced by `D^(j-k)(t_j ...)` | safe. This is the exact place where a negative/unknown exponent would be fatal, but the release schedule supplies the inequalities. |
| replay of a short path | at `-j`, tags return `R^s c`/`R^s d`, the bridge is `R^s e`, and endpoint is `R^s b`; later folds use `D a=a` and `V(a,x)=R x` | safe. Periodicity is used only for the endpoint; no diagonal fixedness of `b`. |
| positive-time path fold | `(a,c,d,e,b) -> (a,Dc,Dd,V(c,e),R b)` | safe; the Lean `fold` check has hypotheses `Diagonal V D` and `Fixed D a`, not `Fixed D b`. |

## Concrete remaining proof obligations

1. The strict marker claim is quantified over **every specified common
   reduct**, but the Lean artifact currently checks the distance/no-comparison
   part (`DistanceTest`), not the full marker replay and strict-subterm
   theorem. This is the main semantic gap.
2. The word proof still needs the all-reductions weak-head/selector lemma:
   an unavailable selector must retain a final application with a zero
   operator, and an active cell must expose only an observer
   `D^r(t_j <tag,w>)` at the third stop. The intended evaluator path is not
   enough; arbitrary reduction under selectors and copied payloads must be
   covered.
3. The construction uses two different symbols named `D`: the problem
   diagonal and the old word retraction `C C`. The draft explicitly says to
   call the latter `A`; this distinction must remain explicit in any final
   proof, or a spurious fixedness premise can be reintroduced by notation.

## Verdict

**No new `D b = b` dependency found.** Conditional on the stated
all-reductions strict-marker and selector lemmas, the replacement is a valid
drop-in for the old two-anchor strict reading. Unconditional status remains
`UNKNOWN`, because those lemmas and the complete self-referential word
installation are ordinary proof obligations rather than compiled Lean
proofs. The old two-anchor proof must not be cited as if it supplied them.

## Evidence

- [four-step](../../notes/commands28/four-step.md), §§1--4, especially the explicit mixed observer pairs and
  the exponent condition `k <= h <= j`.
- `notes/commands28/DistanceTest.md`: compiled `powers`,
  `noComparison`, and `powerTests`; the hypotheses include a fixed `a` and a
  periodic row endpoint, not `D b = b`.
- `notes/commands28/Fold.md`: compiled `fold` and
  `historyWalk`; `fold` assumes only `Diagonal V D` and `Fixed D a`.
- The separate packet tests and their logs are unrelated
  to the guarded construction and do not upgrade this audit to a solution.
