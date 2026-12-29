# Compiler audit and a literal closed reifier

28 December 2026 · [Argument](../../notes/commands28/surface.md) · [Test program](../../experiments/commands28/reify.py) · [Replay](../../notes/commands28/surface-replay.md)

## Readback for both kinds of tickets

For a fixed index supplying the uniform enumerator, a small ticket can carry a closed term u, a threshold j, and a finite number d of steps. Run for that many steps and accept if the pair (u,j) is among the outputs. Alternatively first accept j ≥ H. Either procedure gives the equivalence in Tests. For a fixedness ticket use a pair of finite reduction scripts as in the reviewer’s control below. The unbounded part of the task is distributed over addresses, one fully finite test per address. Enumerate arbitrary finite trees using paired natural numbers with a smaller code for every child. Reject any out-of-scope index at its binder depth. Every well-formed closed tree has a code by constructor recursion. Pair a ticket number with a second arbitrary number, giving arbitrarily late occurrences of the very same finite test.

At the even address of a failed test, wrap the diagonal in H literal applications of F. At an odd address omit that wrapping. At a successful even address build the selected syntax by insertion of closed trees, which do not capture names. In particular W is formed by computing the tree of the pack operation on the tree of F, then building the translation and the boxes. This is finite syntax manipulation even when F has no head normal form. All the above operations are on natural numbers or finite trees. Compose them with the worker described in [Late §5](../../notes/commands28/late.md#5-build-the-closed-worker-without-presupposing-a-solution). The numerical part can return a Scott tree assembled recursively by reading its code. At a node use three handlers for a bound variable (with its Scott depth), an application (with two child trees) and a binder (one child tree). Recursion is on smaller codes. No operation on an open term is required of the numerical part.

## Converting those data to the exact code

The [reifier](../../experiments/commands28/reify.py) is a single closed untyped lambda term. Its output needs two fresh constructor parameters a,b and genuine bound variables. Work under their binders. Let e be a stack of references to surrounding binders, newest first. Extend by (λs.s v e). Lookup by self-application uses

    find find i e →* i (e first) (λp.find find p (e second)).

The Scott zero takes the top reference. The successor strips one pair and decreases the index. Induction on an in-bounds index proves lookup. The bottom of an initially empty stack is never inspected. For the main recursion self-apply a fixed loop to a Scott node and e. On a variable return lookup. On an application return a applied to both recursive results, and on a binder return b applied to λv with recursive result for the body at the extended stack. The fresh v is chosen under the output binder. Induction on the tree proves that this is precisely the pack operation with bound names from the stack. The induction includes open subtrees, since lookup can return any of the enclosing names. On a closed input start with the empty stack and close the two constructor parameters. The resulting two-binder code is normal, irrespective of the represented computation. The finite run tests both binder order and non-evaluation against a direct structural specification.

This supplies an ordinary compilation argument. A checked compiler taking the enumerator index to closed syntax is still outside the Lean development. The following separate review examines the preceding installation and the controls on which the adaptation relies. Its references to temporary names denote the input and transcript names in the replay or readback commands. Certs and Payloads add axiom readbacks. SuccAudit is the successor control.

# Worker/compiler audit plan

## Question

Can the `Table` and `Worker` hypotheses used by `Mark.prescribe` be realized
by an ordinary total compiler for an infinite computable set `A`?  The
proposed worker receives a syntax code `n` for a closed source `x`, forms
`Jx = x (sc n)`, builds `c = Mark.data Jx` and
`F = operator r c`, then prints the literal `encode` of
`shade r c (select F i)` on selected rows and `point F` otherwise.  It must
not evaluate `x` or the selected term; it must only construct their finite
syntax codes.

## First falsifiers

1. The proof-search selector cannot be total on every closed `F` or cannot
   cover every fixed spelling exactly.
2. De Bruijn shifts or the two fresh lambdas in `encode` change the generated
   term under a binder.
3. `K (sc (code K))` cannot reconstruct the exact syntax of `K`/`J` without
   an illicit evaluation or a second fixed-point assumption.
4. The row-index calculation for sparse computable `A` is not total.
5. The generated output is only beta-equivalent to `encode(v)`, not a forward
   reduction to it.

## Method and stop rule

Read `TraceTags.src` and the preceding `Mark` definitions, isolate the exact
`Table`, `Worker`, `jobAt`, `encode`, `sc`, `data`, `operator`, `shade` and
`prescribe` interfaces, then write a finite register-machine/Scott-data
specification.  Check the code path on arbitrary `x` and separately at
`x = K`.  Use Lean stdin for a focused structural/de Bruijn check if it
answers a named concern.  Stop at a proof, a concrete falsifier, or five
failed variants of one obstacle.  All outputs remain in this private folder;
no repository or GitHub changes.

---

# Ordinary worker/compiler audit — first verdict

## Question and scope

Target: the ordinary (forward `Red`) realization of `Mark.Worker` in
`TraceTags.src`, using a computable infinite predicate `A` and the proposed
finite-certificate table.  This is private scratch for the #150 / J28 audit;
it makes no repository or GitHub changes.

Source under audit: `TraceTags.src`, SHA-256
`7981a393ff0a1aed16eb8d9ddcacf8c88b19159e04e8a2a45c7de1e9a8f24971`.

**Verdict: CONDITIONAL PASS for the table and the ordinary compiler route;
no mathematical falsifier was found.  The end-to-end Worker is not yet a
verified theorem in the current formal source.**  The remaining obligation is
an explicit universal-lambda compiler theorem with literal, forward output.

## Important endpoint correction

Write the candidate term as `v` and the common endpoint as `z`.  The useful
certificate is

```
        F v  --Red--> z  <--Red--  v.
```

If “common end `y`” in the task is meant literally as “both paths end at the
candidate `y`”, the proposal is too strong: it asks for `Red (F v) v`, while
the source definition of `Fixed` is only `Beta (F v) v`.  Church–Rosser gives
the displayed common `z`, not necessarily a forward path to `v`.  The rest of
this report uses `v` for the candidate and `z` for the common endpoint.

## Total certificate table

Use a total, F-independent decoder

```
decode : Nat -> Option (v, z, leftPathCode, rightPathCode).
```

The natural `j` is parsed as finite syntax for two closed terms and two finite
path codes.  To make the checker manifestly total, each path code can contain
an explicit finite derivation tree for every `Par` step (rather than asking the
machine to search for a `Par` proof).  `check F payload` then recursively
checks those finite constructor trees, their endpoints, and the common `z`.
It does not evaluate `v` or `F`.

For `i`, compute the finite rank

```
rank_A(i) = |{n < i : A n}|.
```

Define the selector (with `j = rank_A(i)`) by

```
select F i =
  if decode j = some (v,z,p,q) and check F (v,z,p,q)
    then v
    else point F.
```

This is total: the rank loop is finite, decoding is total, checking a finite
syntax/path object is total, and `point F` is a finite syntactic constructor.

Soundness is immediate.  A valid certificate gives

```
Beta (F v) z       -- Red.sound on the left path
Beta v z           -- Red.sound on the right path
Beta (F v) v       -- transitivity with the second fact reversed
```

and the fallback is fixed by `pointFixed`.  Therefore every A-row is fixed,
including malformed or F-inapplicable certificate indices.

Coverage uses exactly the project's `churchRosser` theorem.  If `Fixed F x`,
then `Beta (F x) x`, hence there is a `z` with `Red (F x) z` and `Red x z`.
The complete natural enumeration contains the payload `(x,z,p,q)` at some
index `j`.  Since A is infinite and decidable, `rank_A` is onto `Nat`; choose
an A-index `i` with `rank_A(i)=j`.  The selector then returns the literal
syntax `x`, not merely a beta-equivalent spelling.  This establishes both
fields of `Mark.Table`.

The rank-surjectivity premise is the only arithmetic fact used here.  It fails
if A is merely asserted infinite but has no executable decider.  The target
task says “computable infinite A”, so K can contain its total decider and the
usual increasing search for the next A-element terminates.

Every `Red` witness is finite by its inductive definition (`refl` or a finite
`Par` step followed by another `Red`), so it has a finite derivation code.  The
decoder need only enumerate such derivation codes; it never has to decide the
existence of a proof.  This is the cleanest implementation of the requested
“return `v` on valid proof, `point F` otherwise” rule.

Concretely, the proof-code grammar mirrors the constructors in
`formal/FrontierResearch.lean`: term codes have `var/app/lam` cases; a parallel
proof code has `var/app/lam/root` cases; and a reduction code has `refl/step`
cases.  The `root` checker computes `sub (plug q) p` and compares it with the
recorded target.  All of those operations recurse over finite trees, so the
checker is a primitive-recursive Boolean function.  Pairing all four payload
components with the source `pair`/unpair scheme (using the harmless `+1`
offset, since the displayed `pair` starts at 1) gives a surjective natural
enumeration without any proof search at run time.

## Independent Lean checks

`payloadcheck.lean` models the F-independent decoder plus total Boolean
checker and proves the selector-validity and coverage implications.  It
compiled with:

```
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 payloadcheck.lean
```

Result: `rc=0`.

`certcheck.lean` is a second check using dependent certificates carrying the
two actual `Red` proofs.  It proves the fixedness calculation directly from
`Red.sound`, and uses `churchRosser` for certificate existence.  The same
command returned `rc=0`.

`TraceTags.src` itself was replayed from the pinned formal tree with

```
LEAN_NUM_THREADS=1 lake env lean --stdin -DwarningAsError=true -j1 < TraceTags.src
```

Result: `rc=0`.  A separate readback stream appended these checks and also
returned `rc=0`:

* `encode m` is definitionally two lambdas around `pack`;
* `Deliver.read m` has exactly the stated `Zero (tr (encode m)) ... m` type;
* `code Empty.elim` is injective on `Closed` via `codeInj`.

The saved `sccheck.append` was appended to the same source and checked that
the custom numeral is an ordinary Scott numeral operationally:

```
Red (sc (n+1) · z · s) (s · sc n).
```

This returned `rc=0`.  In particular, `pi` is literally `lambda a. lambda b.
a` (source line 1026), so the apparent custom spelling does not hide a
non-decodable numeral.

The relevant source declarations are `pack`/`encode` (lines 1158–1164),
`sc`/`job` (1218–1227), `code`/`codeInj` in `formal/FrontierResearch.lean`
(378–408), and the actual `Mark.Table`, `row`, and `Worker` (3921–3935).

## Ordinary compiler construction

The required K can be built from one standard computation lemma:

> For every total computable finite-syntax function on Scott data, there is a
> closed lambda term whose application to the Scott inputs reduces by a finite
> forward `Red` path to the *literal reified output syntax*.

This must be the ordinary forward/literal form, not only a beta-equivalence
statement.  A self-contained construction is a register machine on Scott
lists/trees, compiled to lambda terms.  Each primitive instruction (constructor,
case, equality, pair arithmetic, and finite list traversal) has a finite
forward reduction table.  Induction over the machine trace gives the required
`Red` path.  A final `reify` traversal converts a Scott syntax tree to an
actual lambda term: application nodes emit applications, abstraction nodes
emit a fresh binder and recurse with that binder pushed on the de Bruijn
environment, and variable nodes select the corresponding environment entry.
Structural induction on the finite tree gives literal output, including
correct shifts under binders.  No input syntax is evaluated.

For this task K performs these finite stages:

1. Decode `sc(code x)` to its natural `n`, then invert `code` to the exact
   closed syntax `x`.  The `sc` shape is structural (`pi` for zero and the
   two-binder successor in lines 1218–1220).  `codeInj` establishes uniqueness
   on the image; a recursive inverse is defined by the three `code` tags,
   inverse pairing, and the `next` variable environment.
2. Construct the syntax `Jx = x (sc n)` by constructors, without reducing x;
   construct `c = data Jx`, `F = operator r c`, and all finite templates by
   their structural definitions.
3. Decode the second Scott numeral to `i`, evaluate the embedded total A
   decider, compute `rank_A(i)`, decode/check its finite certificate, and form
   `row r c A select i`.
4. Reify the raw row syntax through the exact `pack` recursion in lines
   1158–1164.  The two outer lambdas are emitted first; an application emits
   the application marker and recursively both children; a lambda emits the
   binder marker and recurses under `Option.map`, i.e. with one scoped name
   pushed.  This produces the literal `encode(row ...)`, not an evaluated or
   beta-normalized version of the row.

On all required inputs these stages terminate.  The only totality inputs are
the A decider and the finite syntax checker.  Consequently the compiler
lemma yields exactly

```
Red (K · sc (code x) · sc i)
    (encode (row r (data (jobAt code x)) A select i))
```

which is `Mark.Worker.prints`.

## Self-application check (`x = K`)

The worker receives `sc (code K)`, not a hidden hard-coded `code K`.  Its first
stage decodes the code back to the literal term K and then constructs

```
J_K = K (sc (code K)) = jobAt code K
```

by the definition at line 3921.  Therefore its `data`, `operator`, `shade`,
and row are exactly the objects used by `Mark.prescribe` (lines 3956–3964).
No evaluation of K is used in this argument; only syntax quotation and finite
constructor computation are used.  This is ordinary quine-style parameter
passing, not an extra fixed-point assumption.

## Hostile probes and remaining risks

* **Wrong endpoint/orientation:** fixed by using a common `z`; literal endpoint
  equal to the candidate would not cover all beta-fixed spellings.
* **Malformed certificate:** falls back to `point F`; `pointFixed` makes this
  safe even on every bad index.
* **Certificate for another F:** the checker receives the actual F and checks
  the left source `F v`; such a payload is rejected for the current F.
* **Sparse A:** rank, rather than raw i, is used.  Infinitude plus a decider
  supplies every finite rank.
* **Binder capture/shift:** the exact `pack` equations and `Deliver.read`
  replay pass; the compiler still needs the ordinary syntax-reifier induction
  described above.  `read` proves the semantic readback of `encode`, but does
  not by itself prove that an object-level compiler emits the literal encoder.
* **Nontermination on arbitrary x:** no evaluation of x occurs.  Only the
  quoted code tree is traversed, so divergent x is harmless.  Malformed input
  outside `sc(code x)` need not satisfy `Worker` and can be assigned any
  total fallback behavior.
* **Hidden formal gap:** the current `TraceTags.src` assumes `Worker`; it does
  not contain the universal compiler/reifier theorem or the concrete closed K.
  Thus this audit validates the ordinary route and isolates the exact missing
  lemma; it must not be reported as a completed end-to-end proof yet.

## Files and reproducibility

Private artifacts in this folder:

* `plan.md` — scope and falsification plan;
* `TraceTags.replay.log` — source replay (`rc=0`);
* `encodeprint.log` and `readback.log` — exact definitions/readback checks;
* `certcheck.lean`, `certcheck.log` — direct certificate proof check;
* `payloadcheck.lean`, `payloadcheck.log` — independent F-independent
  decoder/checker table check;
* `sccheck.append`, `sccheck.log` — Scott successor elimination check;
* this verdict.

No files in the repository were changed; the repository worktree remained
clean at the pinned base during the audit.
