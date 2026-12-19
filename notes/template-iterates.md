# Templates for iterates

Exploratory note for [#157](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/157),
19 December 2026. Scope: [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/157#issuecomment-7864024834).
Base `dc3ef9c` on `codex/tlca-25-20261214`. Script: [template.py](../experiments/small-census/template.py).
Companions: [rigid shapes of iterates](passive-shapes.md) and the [small-operator census](small-census.md).

**Status.** An ordinary soundness proof (Theorem T), a script that searches for the certificate, and
bounded runs over every closed β-normal operator through size 12. Not yet reviewed.
[Q001](../research/questions/Q001.md) remains open.

## Result

- A *template certificate* proves that every iterate Fⁿ p has a normal form containing p, so that
  Lemma O of the census gives F infinitely many fixed classes. The template is the body of F with
  each call of x replaced by a slot. A slot stands for the normal form of its call at every level,
  and further slots stand for the self-applications and substitutions that the step produces. The
  certificate holds when the slots close under one symbolic step.
- It settles, with no hand input, the twenty operators of size 12 that
  [passive-shapes §6](passive-shapes.md#6-census) proves by inductions on the form of Fⁿ p. It
  also settles λx y.y y (x (λz.y y)), the last row of the abstraction arguments in §6, whose family
  Pₖ = λz.a a is constant. And it settles λx y.y (x x (λz.y) x), one of the two operators of size 12
  with only the dichotomy, without the Θ argument. Its iterates normalize, while those of the other
  one do not.
- On all 48,036 closed β-normal operators of size at most 12 it certifies 32,692 of the 34,529 with
  infinitely many classes and none of the 13,507 with one class. A certificate for an operator with
  one class would have shown an error in the census or here. The replay of every certificate agrees
  with direct normalization of the first iterates.
- Three of the 18 operators that the [audit of size 12](../reviews/operator-twelve.md) leaves to
  ordinary hand proofs get a certificate: λx y.y (x (λz.y)) (x y), λx y.y (x (x (λz.y))) y and
  λx y.y y (x (λz.y y)). So 15 hand proofs remain at size 12: the eight operators without a normal
  second iterate and seven of the eight with abstraction arguments.

## 1. Slots and values

Let F = λx.B be closed and β-normal, and let p be a fresh variable.

A **slot** s has an arity k(s). Slot G has arity 0. *Extended terms* are built from variables,
abstraction, application and occurrences s⟨A₁, …, A_k⟩ of slots with k = k(s) arguments, which are
extended terms in the scope of the occurrence. Every slot s other than G has a **key** K_s: an
extended term whose free variables are among the parameters a₁, …, a_k of s, and whose occurrences
are of slots created before s.

A *valuation* v assigns to each slot s a λ-term v(s) whose free variables are among p and the
parameters of s. The **instance** X[v] of an extended term X replaces each occurrence s⟨A⃗⟩ by
v(s)[a⃗ := A⃗[v]], a simultaneous substitution. It captures nothing, because v(s) has no other free
variables and nothing binds p.

The **values** at level n ≥ 1 are vₙ(G), the normal form of Fⁿ⁻¹ p, and for the other slots in
order of creation, vₙ(s), the normal form of K_s[vₙ]. They need not exist.

The **template** T replaces in B each *maximal call* c = x A₁ … A_j, j ≥ 1, an application with head
x that is not the function part of a larger application, by s_c⟨b₁, …, b_k⟩. Here b₁, …, b_k are the
free variables of c other than x, all bound in B, and s_c is a slot of arity k with key
c[x := G⟨⟩][b⃗ := a⃗]. Every other occurrence of x becomes G⟨⟩.

## 2. Flags and safe terms

A **flag triple** for a slot s of arity k is (h, U, π), where h is p, one of a₁, …, a_k or ?, U is a
set of parameters, and π is yes or ?. A term V *satisfies* it when:

- if h = p, then V = p B₁ … B_j for some j ≥ 0, and if h = aₘ, then V = aₘ B₁ … B_j;
- no parameter in U occurs applied in V, that is, as the function part of an application;
- if π = yes, then p occurs in V.

A valuation *satisfies* a family Φ of triples when every v(s) is normal and satisfies Φ(s).

Relative to Φ, an extended term is **neutral** if it is a variable, an application, or an occurrence
s⟨A⃗⟩ where h(s) = p, or h(s) = aₘ and A_m is neutral. It is **safe** if it has no β-redex, the head
of each application in it is a variable or a safe neutral occurrence, and each occurrence s⟨A⃗⟩ in it
has safe arguments, each of which is neutral or has its parameter in U(s).

**Lemma 1.** Let v satisfy Φ. If X is safe, then X[v] is normal. If X is also neutral, then X[v] is
not an abstraction.

*Proof.* Induction on X. Abstractions and variables are clear. The instance of an occurrence s⟨A⃗⟩ is
v(s)[a⃗ := A⃗[v]], where v(s) is normal because v satisfies Φ and each A_m[v] is normal by
induction. A redex in it must lie where v(s)
applies a parameter aₘ whose argument A_m[v] is an abstraction. Safety excludes this, since either
aₘ ∈ U(s) or A_m is neutral, so that A_m[v] is not an abstraction by induction. If h(s) = p, the
instance is p B⃗′. If h(s) = aₘ, it is A_m[v] B⃗′, which is A_m[v] itself or an application. In both
cases it is not an abstraction when the occurrence is neutral. Finally, the head H of an application
is a variable or a safe neutral occurrence, so H[v] is normal and not an abstraction, and the
arguments are normal by induction. ∎

For a safe term E whose free variables are among a₁, …, a_k, the script computes a triple φ(E):

- h: if E is not an abstraction and its head is p or aₘ, then p or aₘ. If its head is an occurrence
  s⟨A⃗⟩ with h(s) = p, then p. If h(s) = aᵢ, then the head computed for A_i. Otherwise ?.
- U: the parameters aᵢ such that no applied occurrence of aᵢ can arise in E[v]. Such an occurrence
  arises in one of three ways. An application of E has a function part whose instance is aᵢ or has
  head aᵢ. Or it lies inside some A_m[v] of an occurrence s⟨A⃗⟩. Or v(s) applies aₘ and A_m[v] is aᵢ
  or has head aᵢ, which needs aₘ ∉ U(s). The script excludes aᵢ whenever one of these can happen.
  For an occurrence with h(s) = ? it assumes that the instance may have head aᵢ whenever aᵢ is free
  in one of its arguments.
- π: yes if E contains, outside the arguments of occurrences, an occurrence of a slot with π = yes.

**Lemma 2.** If v satisfies Φ and E is safe, then E[v] satisfies φ(E).

*Proof.* The head follows from the case analysis of Lemma 1. For U, every applied occurrence of a
parameter in E[v] arises in one of the three ways listed. For π, substituting for the parameters of
v(s) keeps every occurrence of p in v(s). ∎

## 3. The step

Put E_G = T. For a slot s other than G, let θ_s be K_s with each occurrence t⟨A⃗⟩ replaced by
E_t[a⃗ := A⃗′], where A⃗′ are the arguments after the same replacement. A **move** on an extended term
is one of:

- (β) contract a β-redex;
- (fold) replace a subterm Y with free variables b₁, …, b_k by r⟨b⃗⟩, where r is a slot of arity k
  with key Y[b⃗ := a⃗]. A new slot r is created after all existing slots;
- (flatten) replace an occurrence r⟨A⃗⟩ by t⟨B⃗[a⃗ := A⃗]⟩ when K_r = t⟨B⃗⟩.

**Theorem T.** Let F = λx.B be closed and normal. Suppose a finite system of slots and a family Φ of
flag triples satisfy:

1. for every slot s, v₁(s) exists and satisfies Φ(s), where v₁(G) = p;
2. T is safe, φ(T) is at least as strong as Φ(G), and π(T) = yes;
3. for every slot s other than G, moves lead from θ_s to a safe term E_s, and φ(E_s) is at least as
   strong as Φ(s);
4. every slot that occurs in T, in a key or in some E_s belongs to the system.

Then for every n ≥ 1, Fⁿ p has a normal form that contains p, and F has infinitely many fixed
classes.

*Proof.* We show by induction on n that vₙ exists and satisfies Φ. For n = 1 this is condition 1.
Suppose it holds for n.

Slot G. Fⁿ p = F (Fⁿ⁻¹ p) reduces to B[x := Fⁿ⁻¹ p] and then to B[x := vₙ(G)]. There a maximal call
c becomes c[x := vₙ(G)], which is K_{s_c}[vₙ] with b⃗ for a⃗. It reduces to vₙ(s_c)[a⃗ := b⃗], the
instance of s_c⟨b⃗⟩. Every other x becomes vₙ(G), the instance of G⟨⟩. So Fⁿ p reduces to T[vₙ],
which is normal by Lemma 1. Hence vₙ₊₁(G) = T[vₙ] = E_G[vₙ], and it satisfies Φ(G) by Lemma 2.

Slot s. Suppose vₙ₊₁(t) = E_t[vₙ] for every slot t created before s. Then K_s[vₙ₊₁] = θ_s[vₙ], since
both replace each occurrence t⟨A⃗⟩ by E_t[vₙ] with the instantiated arguments for its parameters.
Each move preserves the instance up to β-conversion:

- β commutes with instantiation, because the values have no free variables besides p and their
  parameters;
- a fold replaces Y[vₙ] = K_r[vₙ][a⃗ := b⃗] by its reduct vₙ(r)[a⃗ := b⃗], the instance of r⟨b⃗⟩;
- a flatten replaces vₙ(r)[a⃗ := A⃗[vₙ]] by vₙ(t)[a⃗′ := B⃗[vₙ]][a⃗ := A⃗[vₙ]], which reduces to it
  because vₙ(r) is the normal form of vₙ(t)[a⃗′ := B⃗[vₙ]].

The values of the slots that the moves use exist by the induction hypothesis. So θ_s[vₙ] is
β-convertible with E_s[vₙ], which is normal by Lemma 1. By the Church–Rosser theorem K_s[vₙ₊₁]
reduces to E_s[vₙ]. So vₙ₊₁(s) = E_s[vₙ], and it satisfies Φ(s) by Lemma 2.

This completes the induction. For every n ≥ 1, Fⁿ p reduces to the normal term T[vₙ], which
contains p by Lemma 2 and π(T) = yes. Lemma O of the
[census](small-census.md#4-the-two-operators-beyond-the-automated-certificates) gives infinitely many
fixed classes. ∎

## 4. The search

The script builds T, creating the slots of the calls, and then runs rounds. A round computes E_s for G
and for every slot reachable from T through keys and expressions, in order of creation, by
normal-order reduction of θ_s. The slots are opaque during this reduction.

- An occurrence whose arguments are not safe for the current triples is flattened if its key is an
  occurrence, and folded otherwise.
- An occurrence at the head of an application that is not neutral is folded together with its first
  argument. G (λz.G) in the first example of §5 is folded this way.

At the end of a round every triple is replaced by its meet with φ(E_s), all at once. The triples start
from the exact triples of v₁, so they only weaken. When a round changes none of them, the conditions
of Theorem T hold: condition 1 because the triples are weaker than those of v₁, conditions 2 and 3 by
the last round, and condition 4 because the round reaches every slot that occurs. The script checks
safety once more and that π(T) = yes.

Bounds: 40 slots, 30 rounds, keys of at most 400 nodes, and 3,000 β-steps and 3,000 nodes for each
normalization, including each value at level 1 and each θ_s. The script computes the size of every
instance and every β-contractum before building it. Without that, the level-1 values of
λx y.x (λz.x (y y)) grow from 17 to 61 to 781 nodes and then exhaust the memory: its keys nest,
as in s1⟨λy.s1⟨s2⟨s3⟨a a⟩⟩⟩⟩. A run that exceeds a bound gives no certificate, which says nothing
about the operator.

## 5. Examples

**λx y.y (λz.y) x (x x)** (row 12 of passive-shapes §6). T = λy.y (λz.y) G s1, where s1 has key G G.
The step from T T reaches G (λz.G) applied further, and G is not neutral, so the search folds G (λz.G)
into s2. The expressions are E_s1 = s2 G s1 s1 G s1 and E_s2 = s2 G s1 s1, both with head p. These
are the recurrences of the table, Cₙ₊₁ = Rₙ₋₁ G Cₙ Cₙ G Cₙ and Rₙ = Rₙ₋₁ G Cₙ Cₙ.

**λx y.y y (x (x (λz.y)))** (row 4). T = λy.y y s1⟨y⟩ with key G (G (λz.a)). At level 1, a is never
applied in s1, but the step gives E_s1 = a s1⟨λz.a⟩ …, in which a is the head. After the triple is
weakened, the occurrence s1⟨λz.a⟩ is folded into s2 with key s1⟨λz.a⟩. Then
E_s1 = a s2⟨a⟩ (a s2⟨a⟩) s1⟨a s2⟨a⟩⟩ and E_s2 = a a s1⟨a⟩. This is the recurrence
Mₙ₊₁ = T T Mₙ[y := T] with T = y Mₙ[y := λz.y]. The fact (V) of §6 is not needed: the step
computes the substitution as a slot.

**λx y.y (x x (λz.y) x)**, with the normal fixed point λy.y (λa b c.a). T = λy.y s1⟨y⟩ with key
G G (λz.a) G, and E_s1 = s1⟨T⟩ s1⟨s1⟨T⟩⟩ (λz.a) T, with head p and a never applied. Every iterate
is normal, and the certificate gives infinitely many classes directly.

The other operator with only the dichotomy, λx y.y (x x (λz.y y)), gets no certificate, rightly:
F p (F p) reduces to F p (p p (λz.F p (F p))), which contains itself under an abstraction, so F² p
has no normal form.

## 6. Validation

All runs use the commit that adds this note, with Python 3.13.

**Known operators.** The default run certifies the twenty and λx y.y (x x (λz.y) x). Their replays
agree with the normal forms of F p through F⁴ p, except row 1 of §6, λx y.y (x (x (x (λz.y)))), where
F⁴ p passes the replay bound and the replay stops after F³ p. None of the ten operators of size 12
with a divergent iterate gets a certificate: the eight of §6, λx y.y (x x) (x (λz.y)) and
λx y.y (x x (λz.y y)). PASS, in about 2 seconds.

**All operators through size 12.** Each certificate is replayed. The values of the slots at levels 1
to 4 are built from the expressions, checked to be normal and to satisfy their flags, and compared
with direct normalization of their keys. T at each level is compared with the normal form of Fⁿ p
from census.py. The replay stops at 4,000 steps or
8,000 nodes. The census verdicts come from census.py with `--proposed`, and the operators that it
leaves open are counted as §4 of the census and §6 of passive-shapes settle them.

| Size | Operators | One class | Infinitely many | Certified | Not certified |
|---|---:|---:|---:|---:|---:|
| 2 to 10 | 3,614 | 1,095 | 2,519 | 2,451 | 68 |
| 11 | 9,254 | 2,665 | 6,589 | 6,320 | 269 |
| 12 | 35,168 | 9,747 | 25,421 | 23,921 | 1,500 |
| Total | 48,036 | 13,507 | 34,529 | 32,692 | 1,837 |

- No operator with one class gets a certificate. For each of them the rounds stabilize and T has no
  p, so the search ends with `no p`.
- Of the 32,692 replays, 32,190 agree through F⁴ p, 466 through F³ p, 31 through F² p and 5
  through F p. In the others the next iterate passes the replay bound. No replay disagrees.
- At size 12 the certificate settles 21 of the 37 operators that the census leaves open: the
  twenty and λx y.y y (x (λz.y y)). It misses the eight without a normal second iterate (seven on
  size, one on steps), λx y.y (x x) (x (λz.y)) (steps) and seven abstraction arguments (slots). At
  size 11 it misses both open operators of census §4, again on slots.
- The 1,837 operators with infinitely many classes but no certificate stop at 40 slots (860), at a
  level-1 value beyond the bounds (661), at a key above 400 nodes (180), at a term above 3,000 nodes
  (85), at 3,000 steps (45) or at 30 rounds (6).
- Certificates use 1 to 12 slots, counting G. 31,191 of them use at most two.

The ten shards take about 40 seconds each, and the template script's cross-check prints PASS.

**Mutation tests.** Six deliberate bugs run on all 1,065 closed normal operators up to size 9 and
on the ten divergent operators. Each is caught, by a certificate for a divergent operator or by a
failed replay:

| Bug | Divergent operators certified | Replays that fail |
|---|---:|---:|
| every occurrence counts as neutral | 1 | 3 of 711 |
| every argument counts as safe | 2 | 18 of 720 |
| the flags of level 1 are kept without the check | 1 | 543 of 718 |
| β does not substitute into the arguments of slots | 2 | 192 of 720 |
| arguments of slots are not shifted under binders | 1 | 121 of 711 |
| every slot counts as containing p | 0 | 7 of 718 |

**Earlier versions.** Two weaknesses were found during development and fixed before this commit:

- Without flattening, row 6 of §6, λx y.y x (x (λz.y y)), ran out of slots: each step stacked a
  new substitution key on the last one.
- The flags were first weakened one slot at a time within a round. That is sound but weaker: in
  row 12, the weakened flag of G made the flag of C lose its head p. Now all triples of a round are
  computed under the same flags and weakened together.

An earlier list of divergent test operators also contained λx y.y (x x (λz.y) x). Its certificate
was right and the list was wrong: the normal forms of F p to F⁵ p have 11, 62, 368, 2,204 and
13,220 nodes.

## 7. Limits

- The certificate proves only infinitely many classes, and only when every iterate normalizes.
  It cannot settle the eight operators of size 12 without a normal second iterate or
  λx y.y (x x) (x (λz.y)), whose F⁴ p has no normal form.
- Slots are compared by their keys, syntactically. An operator whose iterates grow under binders,
  such as seven of the eight operators with abstraction arguments in §6, produces new keys forever
  and exceeds the bound. Those need the family inductions of §6.
- The proof rests on the implementation of moves, flags and safety in Python, which no second
  implementation checks. The replay checks the instances only for the first levels, and the
  comparison with the census goes only through size 12.
- The certificate depends on the bounds. A larger bound may settle more operators but never
  changes a certificate.

## 8. Implications and next question

The inductions on the form of Fⁿ p in §6 are now mechanical. They need no guessed forms and no use
of the facts (N), (V) and (P): the step computes every substitution and self-application as a slot,
and Lemma 1 replaces (N) and (P). The claim on #157 planned two kinds of slots, products such as
G G and functions of the binders in scope. One kind with a key covers both, and folding finds the
products that the step needs, such as G (λz.G) in row 12.

Together with the audit of size 12, 15 operators of size 12 still need hand proofs: the eight that
need the one-zero theorem and seven abstraction arguments with family inductions. As a census
certificate, the template certificate would have settled 21 of the 37 open operators of size 12,
and it settles about 95 percent of all operators with infinitely many classes through size 12 by itself.

**Next question.** How many normal operators of size 13 do the census and the template certificate
leave unsettled together, and do they fall into the groups of passive-shapes §6 (abstraction
arguments, divergent self-application, T-EVAL with a choice of calls)? That is phase 2 of #157.

## Commands

```sh
python3 experiments/small-census/template.py
python3 experiments/small-census/template.py --mutations
python3 experiments/small-census/template.py --operator 'λx y.y (λz.y) x (x x)'
```

The first prints PASS in about 2 seconds, the second PASS in about 20, and the third the certificate
of row 12 with `replay: PASS 4`. The census verdicts and the full comparison:

```sh
out=$(mktemp -d)
python3 experiments/small-census/census.py --min-size 1 --max-size 11 --fp-size 7 --proposed \
  --verdicts "$out/v1-11.tsv"
for i in 0 1 2 3 4 5 6 7; do
  python3 experiments/small-census/census.py --min-size 12 --max-size 12 --fp-size 8 --proposed \
    --shard $i/8 --verdicts "$out/v12-$i.tsv" &
done; wait
for i in 0 1 2 3 4 5 6 7 8 9; do
  python3 experiments/small-census/template.py --sizes 1-12 --shard $i/10 --out "$out/t-$i.tsv" &
done; wait
python3 experiments/small-census/template.py --crosscheck "$out"/t-*.tsv \
  --verdicts "$out"/v1-11.tsv "$out"/v12-*.tsv
```

The census runs take about ten minutes per shard and report the same counts as
[passive-shapes §6](passive-shapes.md#6-census). The cross-check prints one line per size, census
status, certificate status and replay status, then PASS.
