# A constant function rules out a finite nonsingleton set of composition idempotents

27 December 2026 · [CI27 on #149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8124778320) · [Lean source](ParameterCut.md) · [Review](../../reviews/dec27-constants/parameter-cut.md) · [Original studies](README.md)

**Result.** Let a closed program R retract the closed λβ classes onto a set M closed under actual composition. If M contains **any** constant function Kc, then either Kc is its only idempotent or M has countably infinitely many distinct idempotents. No identity in M is required. The closed term c may supply arbitrarily many lambdas. The proof also gives a test for other associative operations.

**Limit.** The conclusion is about idempotents of M. [Q001](../../research/questions/Q001.md) remains open. The two [tests for arbitrary F](#5-what-can-be-said-for-every-f) below do not give a representation of its fixed classes by such idempotents. Under the theorem, a hypothetical finite nonsingleton example cannot have a count-preserving representation of that kind.

## 1. Definitions and the exact fixed set

All terms are finite. Equality below is β-conversion, with capture-avoiding substitution and full reduction under binders. Write Kc = λb.c for closed c, and x ∘ y = λb.x (y b), including when x or y cannot produce an abstraction. Use a fresh b. No η or inference of open equality from pointwise agreement is used. A retraction satisfies R(Rx) = Rx on all closed x.

In fact the Lean statement only assumes
```text
R ((R x) ∘ (R y)) = (R x) ∘ (R y)          for all closed x,y.
```
This follows from the hypotheses on M. Write x * y = (R x) ∘ (R y) and S x = x * x. The displayed condition makes * associative on **all** closed classes, by β-reducing the inner composition at a fresh name. The exact fixed set is
```text
S t = t    iff    R t = t  and  t ∘ t = t.
```
Indeed t = S t makes t a product fixed by R. Substitution gives t ∘ t = t. The converse follows by substitution in S. This includes divergent t. For a retraction the right side is exactly the idempotents in M. These are `imageAssoc` and `exactFixed`.

Suppose z = Kc is fixed by R and a is a different R-fixed composition idempotent. Then z * x = z for every closed x, a * a = a, and the two products a * a and a * z agree with actual composition. It suffices to prove that S has infinitely many closed fixed classes under just these conditions and associativity.

## 2. A single uniform choice at every parameter

Assume S has no infinite sequence of pairwise distinct closed solutions. We use [Flexible.finite](../../formal/FrontierResearch/Flexible.lean#L145) twice. A closed program whose outputs all solve S must be constant modulo β. Indeed the lemma supplies one common input at which the output agrees with every other output.

First, each x * z is idempotent since (x * z) * (x * z) = x * (z * (x * z)) = x * z. The program x ↦ x * z is therefore constant, and evaluation at z gives z. This is `rightOfLeft`.

Next use a single closed operator
```text
G w s = ((w s) * s) * (w s).
```
Choose u = picker G as in §3, and define r = u s and q(s) = r * s. Then r = (r * s) * r. Associativity gives q(s) * q(s) = ((r * s) * r) * s = r * s. Thus q is a closed program with all values fixed by S. Evaluating at z gives q(z) = z. Constancy gives q(s) = z for every closed s, hence u s = z * (u s) = z. See `solve`, `isPoint` and `selected`. Compare the equation y = y w y in [the earlier input test §4](erasure/report.md) and the use of a projected product in [Uniform calls §3](../resolution/uniform-calls.md#3-application-to-an-entire-retract). Using one picker for the whole function of s matters in the next step.

## 3. Replaying a finite loss at a parameter

**Lemma.** Take any closed G, parameter a, target v and observer o. Suppose for every closed t,
```text
t a = v    implies    G t a = v.
```
If o (picker G a) b reduces to a term without the free name b, then o v X = o v Y for **all** terms X,Y over that one free name. In particular X and Y can contain b. An actual β equality with a closed right side suffices for the loss by Church–Rosser and preservation of closedness.

Here is why this particular picker works. The [seed construction](../../formal/FrontierResearch/BohmSeed.lean) for the compiled program of G supplies a call with two normal halves. Wrap its loop with [the read map](../../formal/FrontierResearch/Factor.lean#L157). This is `picker`. The library proves the loop equation, and reading gives G (picker G) = picker G.

Track the distinguished seed in the reduction witnessing loss. [Track.red](../../formal/FrontierResearch/BohmSeed.lean#L295) labels remaining recursive calls by generation and supplies a finite number n of unfolding equations sufficient to replay that reduction as a β-equality. Unmarked material is tracked literally. On descent under a binder both kinds of names are shifted. When the seed opens, its normal halves allow the single recursive generation to be advanced. Independent copies can later open at different times.

For any closed tail t, put the library's nested term of depth n−d with bottom `pack t` at each generation d up to n. These substitutions obey the required chain equations. Use the same tail on both sides, substituting X and Y separately for the ordinary name b. At the endpoint the two substitutions agree at every token and every surviving ordinary name, since b is absent. This is `agree` and `finiteCut`. At the starting expression the result of reading this nested term is G applied n+1 times to t, by `tailZero` and `tailNext`. Thus
```text
o ((G^(n+1) t) a) X = o ((G^(n+1) t) a) Y.
```
The depth is common to all t, X, Y. Now take t = K v. Every iterate at a gives v by the hypothesis. This proves `atParameter`. The proof never replaces an arbitrary fixed point by a different one in a reduction. It replays the marked calculation with finite tails.

## 4. The contradiction and a more general test

In §2 set v = a. If t a = a then G t a = (a * a) * a = a. Since u a = z, any closed observer o with o z b equal to a closed term must satisfy o a X = o a Y on the open inputs of §3. This is `transfer`. Consequently a single contrary observation forces infinitely many fixed classes of S for an arbitrary closed associative product with two-sided absorber z. See `infiniteSquare`.

For the composition result take o = I, the actual identity program. Since z = Kc, z b = c. Take X = a b and Y = z b. The lemma gives a (a b) = a (z b) with b **free**. Abstract it. We have
```text
a = a * a = a ∘ a = a ∘ z = a * z = z,
```
contradicting the choice of a. This does not require a to act as the identity on the states. See `constantAbsorber`, `constantLeft`, `compositionCase` and `manyIdempotents`. The last theorem returns a sequence of R-fixed composition idempotents and proves pairwise β separation. Finite syntax gives the countable upper bound.

## 5. What can be said for every F?

Here a closed observer o **forgets** the last argument at m if o m b is β-equal to a closed term c at a fresh name b. A conclusion o m X = o m Y for all one-name terms implies forgetting. Choose X = b and Y = I. Two different observations can have different closed results.

**One fixed point witnesses the uniform losses.** For any closed F there is one closed fixed point m, chosen before the observer. Whenever o forgets at m, some positive power N of F satisfies
```text
o (F^N v) X = o (F^N v) Y     for every closed v and all one-name terms X,Y.
```
The depth can depend on the observation, never on v, X or Y. Conversely, substitute v = m. In particular every other fixed point forgets every argument forgotten at m. Equivalently, if some fixed point retains the name for a given observation then m retains it too. This says nothing about whether all retained inputs have different results.

For `uniformPower`, take G w s = F (w s), m = (picker G) I. Apply §3 to this G at I. A finite tail K v after n+1 iterations, evaluated at I, gives exactly F^(n+1) v. This proves the assertion even for an infinite fixed set. It does **not** make an arbitrarily prescribed solution the chosen m.

**One parameter tests all families when F has finite count.** The theorem `finiteTest` has the following quantifier order. For every closed F of finite count there is a closed k such that, for every closed G, d, a and o, write w = picker G. Assume

1. d (w k) and d (w a) both solve F.
2. o forgets at d (w k).

Then there exists N ≥ 1 such that
```text
o (d ((G^N u) a)) X = o (d ((G^N u) a)) Y
```
for every closed tail u and all one-name X,Y. Only the two indicated outputs need solve F. The decoder d may give arbitrary results elsewhere. There is no associativity, retraction, or composition law on F here.

Take the k from [Flexible.finite](../../formal/FrontierResearch/Flexible.lean#L145) and use it on the closed composite of d with w. The two solutions in premise 1 agree, so the loss in premise 2 occurs at a too. Apply `finiteCut` with observer o ∘ d and use the tail identities from §3. In particular, if t a = v implies G t a = v, choose u = K v. Then o forgets at d v, whether or not d v is a solution.

**How to falsify finite count.** For each candidate k one would need a family satisfying 1 and 2, and tails that retain the marker at every depth. One invariant value v with o retaining the marker at d v suffices. The construction may depend on k. A witness for one convenient k alone does not suffice. The composition argument above instead gets constancy of an entire family, which avoids finding k.

## 6. What this closes and what remains

The [earlier test](erasure/report.md) sought one exceptional return at an input K i whose payload i has no abstraction reduct. The argument here bypasses that existence question for the constant-function case. It applies even if no such exceptional zero input has been identified. The [older free-state test](../resolution/common-factors.md#4-constant-absorber) required a zero at a free input. Neither that assumption nor a bound on the number of binders in c occurs here. The [split argument](monoid/report.md) remains a separate result about intermediate values. No count of those intermediate values is used.

Three limits matter for the unrestricted question.

1. Taking a closed selector directly onto a finite nonsingleton fixed set cannot work. If it maps every closed term into Fix(F) and fixes two different answers, [Flexible.finite](../../formal/FrontierResearch/Flexible.lean#L145) contradicts their distinctness. This is `noFixedSelector`. A proposed encoding would have to allow, for example, an infinite carrier with only finitely many idempotents.
2. With no constant function in M, an absorber may itself need the free state. The proof above would then require another observer o that loses the state at z and retains it at an idempotent a. The closed identity x * z = z alone supplies no such open observation.
3. For an unrelated F one still needs a construction and a proof that infinitely many distinct solutions of the auxiliary square yield infinitely many distinct F-solutions. If pursuing a finite example, every closed solution must be accounted for. The square calculation alone cannot classify them.

**Next test.** In a proposed representation without a constant function, look for a closed observation o and prove the two open facts o z b = c and o a X ≠ o a Y. A useful control is to test observations on two closed zeros. A closed zero cannot supply a binder, so restoration of a free marker at one such input transfers loss to all other fillings. See [the earlier restoration argument](erasure/report.md). This rules out using an unexplained observation to distinguish arbitrary inputs.

## 7. Recheck

From the repository root with Lean 4.33.1 and Python 3.12.5 run

```sh
python3.12 -IB experiments/dec27-constants/check_cut.py --build
python3.12 -IB experiments/dec27-constants/check_cut.py --extract
```

The first command builds the direct imports, verifies the source hash, compiles in a temporary directory with warnings as errors, compares the [axiom inventory](../../results/dec27-constants/axioms.txt) and invokes `leanchecker ParameterCut`. The second prints [the exact input](ParameterCut.md). Source SHA-256 `073cb0300d4f112b091d121463dd1ebc2f3e7f8b1ee983519f9fe6f0bd2dc032`. The theorem uses only the listed Lean axioms. The [definitions of fixedness and infinitude](../../formal/FrontierResearch.lean#L268) quantify over all closed terms. This is a separate checked proof experiment on the unchanged formal tree of [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89).
