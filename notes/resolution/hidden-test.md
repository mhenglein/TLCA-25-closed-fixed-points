# Testing the count with two inputs that have no closed names

23 December 2026. #149. Base 45e3258.
The [least probes](least-probes.md) give a compatibility obstruction
at inputs which need not be denotable. Test whether this can actually
see differences when the closed fixed terms all have the same value.
Also test the converse. If every fixed term has the same value in
every such model, do the observations at other inputs always force
a separation provided there are two different beta solutions?

Use a fresh vacuous binder r and the literal operation

    B_x = λd r.d d x                  E(x) = B_x B_x x.

In the head computation each stored operand is discarded. There
is no abstraction reduct, and there is no one argument pending
forever. The proposed route uses web models with binary conflicts.
Try installing *any finite table* by adding a token p with first
domain {p} for each entry. Test all the mixed pairs of old and new
tokens. A positive implication on its own will not prevent extra
outputs on the empty input. Check minimal supports also in the
other direction.

The target applications are F(z) = E(G(z)) with an occurrence of
the input visible in G, and a single fixed operation inserted at
every constructor, even when the input occurrence in the original
expression is discarded before it could be read. In the latter test
try three values, one for each signal and one for a term with no
signal. In particular allow one name to occur both in a binder
and as a free name in a different branch. Check a concrete web by
an independent finite calculation and the support argument in
temporary Lean. The full problem includes arbitrary F with no E.

## Results

Both infinitude tests work. Write M for a finite term with no free
variable other than possibly z.

1. If a finite path in the Böhm tree of M reaches a head z,
   then **λz.E(M) has countably infinitely many closed fixed
   classes**. There is no restriction on the arguments of that z,
   including further occurrences of z. The test only has to pass
   once, without any condition on higher powers of M. The proof
   below gives a more general condition on finite web assignments.
2. Form M' by inserting the same E at **every** node of the actual
   syntax, recursively. Thus a variable x becomes E(x), an
   application becomes E(M' N'), and a binder becomes E(λx.M').
   Then λz.M' has **one** closed fixed class if z is absent free
   in M and **countably infinitely many** otherwise. This includes
   M = (λx.I) z and terms with arbitrary divergence. Use the
   original syntax before reduction. The same count holds for
   λz.E(M' U) with the closed U from Least probes.

In the separating models in 1 for the stated Böhm path and in
the version of 2 with the final application to U,
**every actual closed fixed point has the empty interpretation**.
Each of the two test values is nonempty and is a semantic fixed
point. They yield a contradiction to an equality of two distinct
labelled probes. The probes themselves, not the semantic inputs,
are the closed solutions counted here. In the last section even
allowing all the web tests at once fails to give a converse.

## Programming E

Use the binary instance of [the web rules](least-probes.md#the-semantics).
Choose a reflexive symmetric relation on tokens. Legal sets are
cliques, meaning all pairs are related. Write x # y for the
failure of this relation. For two codes the required rule is

    [A]s # [B]t     iff     A ∪ B is legal and s # t.                    (1)

There is no equation required between an atom and a code. Begin with
a finite web having some codes missing, with no cycle following
domains or results of existing codes. It may also be the infinite
free completion of such a web, with each token still of finite
rank over atoms. Include any finitely many missing codes needed
for the next instructions, consistent with (1), declaring new codes
compatible with the atoms. Add all missing pairs in rounds as
needed. The old codes, old relations and atoms stay unchanged,
and the rule fixes all code pairs by induction on ranks. More
explicitly, a new code is a fresh token for a previously uncoded
pair consisting of a finite legal set and a result. In an
infinite completion each finite domain is eventually available.

Prescribe a finite set of distinct instructions (B_i,t_i) with
B_i finite legal, subject only to

    the codes q_i = [B_i]t_i are jointly legal.

Install fresh p_i = [{p_i}]q_i. Make every two p's compatible,
as (1) requires, and all p's compatible with atoms. For p_i
and an old code [A]s, (1) gives a consistent definition since
comparison of p_i with members of A uses strictly smaller old
tokens. For p_i and p_j the results q_i,q_j are compatible already.
Complete again by adding fresh codes, with (1) fixed by induction
on the new rounds. The only codes belonging to their own domains
are now the p_i. No new result cycle has been made. Every token
has a finite result chain ending at an atom.

In the resulting model **at every legal input X**,

    ⟦E⟧ · X = {t_i | B_i ⊆ X}.                                         (2)

Here E as a term denotes λx.E(x). Let D be the value of B_x at X.
We have D · A · Y = A · A · X for every legal A,Y. A code
[A][B]t belongs to D exactly when t ∈ A · A · X. In particular
if B_i ⊆ X then p_i ∈ D by taking A = {p_i}, proving inclusion
of that t_i.

Conversely, fix t ∈ D · D · X. Choose a minimal finite A ⊆ D
with t ∈ D · A · X by finite dependence. Then
t ∈ A · A · X, so some w = [A'][B]t belongs to A,
with A' ⊆ A and B ⊆ X. Since w ∈ D we have
t ∈ D · A' · X. Thus A' = A, and w belongs to its own
domain. Only one of the designated p_i can do this. This
proves (2), even allowing derivations using the entire infinite
completion. The term E is fixed once. The program in this
calculation is a choice of model.

## One use in a body suffices

Suppose in the initial well-founded web the interpretation of
G = λz.M takes some two legal inputs to incompatible outputs.
Take one opposing token u_i in each output, i = 0,1. Restrict
the inputs to finite X_i supporting those tokens. They are
incompatible since compatible inputs have compatible outputs by
monotonicity. Install the instructions

    ({u_i}, x)       for x ∈ X_i and i = 0,1.

Their codes are compatible since opposing domains are already
incompatible. Every old positive judgment persists in the new
model, by the finite derivation using the old arrows. In particular
G · X_i contains u_i. It cannot contain both u's. Also G · ∅
contains neither by inclusion in both outputs. By (2) the operation
f of λz.E(M) fixes ∅, X₀ and X₁. The term U of Least probes denotes
the empty set, by its calculation with result cycles, of which
there are none. Consequently all the probes there for b = U
denote ∅. If two different labels gave the same class, for the d
of (2) **in Least probes**, B(X₀,X₁) would contain both
f^d(X₀) = X₀ and f^d(X₁) = X₁, by monotonicity on the two axes.
This is impossible. The fixedness and pairwise separation now
hold on closed syntax in pure beta.

### Building the initial assignment from one path

Use head forms with a finite list of leading binders and a variable
head with a finite list of arguments. At each internal node of the
path follow one such argument. Stop at the first head z. Thus all
earlier heads are locally bound on the path. Rename the binders
distinctly.

At each node j use two fresh atoms c(j,0),c(j,1), conflicting with
each other, with no further conflicts among atoms or between atoms
and codes. Give the input z, in case i, just the token

    [∅] … [∅] c(last,i)

with one empty domain per terminal argument. For each binder on
the path prepare a finite domain. Its members come from the uses
of that binder as head at internal nodes j. At each such use with
l arguments put in both arrows

    [A₁] … [A_l] c(j,i),               i = 0,1,

with every A empty except the chosen argument, whose domain
is the singleton of the corresponding output token for the child.
The output token at each node consists of its own leading
binder domains in order, followed by its atom c(j,i).

This definition is bottom up. A child's output uses only the
binder domains *introduced in that child*, not the earlier
domains in its environment. Both outputs at a child conflict by
(1) since the binder domains agree and the final atoms conflict.
Consequently the two arrows for a use are compatible by (1)
at the chosen argument. Arrows for distinct uses are compatible
since they end at atoms from different pairs, even if they have
different lengths. Every domain is therefore legal. Induction
back up the head forms now yields the two required outputs at
the root, using only the chosen argument and no demands in the
others. The internal head reductions are sound by beta. This
proves the general input condition.

Swap the paired atoms everywhere. The construction extends this
permutation to an automorphism, interchanging the corresponding
instructions and the two inputs. Closed terms have invariant
interpretations by induction on syntax. The only possible outputs
of f are ∅, X₀ and X₁, as its inner argument cannot supply both
opposing tokens. Thus **every closed fixed term** denotes ∅.
For the more general input condition without the symmetry we
only used emptiness of the named probes.

## One fixed finite program works at every node

Use three colors g,0,1. Begin with three pairwise conflicting
atoms a_i and take the following arrows and sets.

    r_i = [{a_i}]a_i                 i = g,0,1
    c_i = [∅]a_i                     i = 0,1
    S_g = {a_g,r_g,r_0,r_1}
    S_i = {a_i,c_i}                  i = 0,1
    b_i = [S_g]a_i                   i = g,0,1.

Declare a_i # b_j precisely when i ≠ j, with no other conflicts
between atoms and codes. The sets S_i are legal. In particular
the three arrows in S_g have mutually incompatible domains.
We have

    S_g · S_j = {a_j},    S_i · S_j = {a_i} for i = 0,1.

The two triggers of color i are a_i,b_i. Every trigger conflicts
with every trigger of a different color. For each of the three
colors install exactly the following instructions of (2).

    ({a_i},v), ({b_i},v)       for every v ∈ S_i.

The sixteen instruction codes are jointly legal since within
one color the results are compatible, and across colors the
domains are incompatible. Equal codes in making the initial
assignment are identified. The codes needed for the instructions
only use the previous tokens. Complete as above. Formula (2)
now says the output is S_i if an input contains any trigger of
color i, and ∅ if none. The interpretation of U is again ∅.

Put S values on the free names of M. The interpretation of M'
is S_i for the color of the first **free** occurrence carrying
a color other than g, in left to right order, with g used when
there is no such occurrence. At a variable the atom in its
value triggers the right answer. At an application use the two
application formulas followed by (2). At λx.N give x the value
S_g when evaluating N', shadowing any previous assignment to x.
By induction the value of N' contains the required a_i, so
the abstraction contains b_i. No other assignment to the bound
variable can force an inconsistent trigger, by legality of the
abstraction. This proves the assertion independently of all
reductions of the original M.

When z is used free, both S_0 and S_1 are therefore fixed,
and so is ∅ by monotonicity and disjointness. As before the
two nonempty test values refute a collision of probes. This
proves infinitude. At the final application to U, if included,
S_0 and S_1 still supply their own atoms and E returns those
same sets. But S_g · ∅ = ∅. Hence in this version S_g is
no longer a fixed point. The web has an involution exchanging
0 and 1, so only ∅ can be the value of a closed solution. In
the version without this application, S_g *is* invariant, is
fixed and even has the closed name E(I) since I contains b_g.
The calculation alone would only put the values of closed
solutions in {∅,S_g}. Having a closed name fixed in the model
does not establish the syntactic equation for that name.

When z is absent free the body is closed in either case. It
represents a fixed point, and every closed solution converts
to the body. This proves the singleton assertion, including
coverage.

## Where all the tests fail together

There are operators with infinitely many closed fixed classes
which satisfy (3) of Least probes in every one of its webs with
d = 1. This happens even with the same E, even when **all** the
closed fixed terms have one interpretation in **each** web.
Take

    F = λz.E(U z).

By the finite cyclic test for Σ in Least probes, Σ · X ⊆ Σ for
every legal X, since a result step stays in the test. For X
containing Σ there is equality, since each predecessor needed
for a token of Σ has domain in Σ. In detail the finite test set
H lies in Σ by the test at closed terms. Thus for every X,

    f(X) ⊆ ⟦E⟧ · Σ = f(Σ) = p,

where p is fixed since it contains Σ. In particular every closed
fixed term has interpretation p, and after one step even the
whole image is bounded by p. This rules out a converse based
only on the compatibility tests.

Here is a direct proof of the count. As in the
[original calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/graph-recursion.md#2-the-common-part-of-all-closed-terms),
U has no abstraction reduct. Indeed in an all-compatible web
with r = [{r}]r and an atom e, freely completed, every closed
abstraction contains [{r,e}]r by the sufficient test with H = {r}
on its body. This token is not cyclic and cannot be in Σ.

In fact let L be any closed term with no abstraction reduct.
For each of infinitely many pairwise distinct closed normal
abstractions t put

    V = λd s.E(L (d d s)),             W_t = V V t.

These are fixed for λz.E(L z) by two steps. The following
detail accounts for reductions before either step. Every
reduct of E(X) is an application whose **last operand** is a
reduct of X. A grammar for a superset of the reducts is

    Y ::= B_A B_C D   |   (λr.Y) D,

with A,C,D independent reducts of X in each use and r fresh.
The inner d binder of B is fresh as well. Contracting B_A B_C
gives λr.B_C B_C A. Other steps inside the B terms can only
change A,C. Erasing a wrapper just returns its body. This
proves the grammar by induction on ordinary reductions, and
in particular the last operand assertion, including after
arbitrarily many erasures.

Every reduct of W_t has last operand either t or **L' W'**
where L reduces to L' and W_t reduces to W'. Until t is
supplied the outer application simply keeps t. Upon supplying
t the body is a reduct of E(L (V' V' t)) for some V' reduced
from V. To see this, before the first head step reductions
under the d and s binders are reductions of the open body.
Substitute the then current right copy V' for d, and after
any further reductions under s substitute t for s. Reduction
is preserved by both substitutions. Now use the grammar and
the fact that the head of L (V' V' t) can never contract.
Its second part is a reduct of W_t since V reduces to V'.

If W_t and W_u for different labels had a common reduct, choose
one of least size. The last operands cannot be t and u, nor
an abstraction on just one side. Thus the last operand is an
application on both sides and its right child is a strictly
smaller common reduct. This contradiction proves pairwise
beta separation by confluence. Take L = U for the promised
example.

## Checks and scope

* On 45e3258 with Python 3.12.5 run
  `python3.12 experiments/resolution/hidden_web.py`. The finite
  core has 40 tokens, 16 self references and 16 distinct
  rules. All pairs, domains, nine application cases and the
  direct supports agree. This checks the finite incidence
  calculation without minimizing a support. It does not check
  exclusion of new outputs in the infinite completion. The
  proof of (2) does that. Script SHA-256
  `41e68e2ed13c041d275ad65d980f9ae729015649837480e9d285d7e612489963`.
* Temporary Hidden.lean outside the tree, SHA-256
  `5eb2e09d31b9e4b480bf17bb19e041e0b1ed0af08f265d88c5039c4cc8fc9590`,
  via `lake env lean --stdin` from formal/ with Lean 4.33.1 on
  45e3258. Web.exactTable checks the minimal support argument
  and positive implication assuming finite domains, unique
  decoding, the displayed equation on subsets of D, the
  self-domain rule for membership in D and that every code
  occurring in its domain has just itself there. Reported
  axioms are propext, Classical.choice and Quot.sound. The
  realization of those hypotheses, the interpretation of
  syntax and the beta separation are ordinary proofs.

The syntactic examples have substantial structure. In particular
the last operand observation for E can also be used for direct
syntactic proofs. The general necessary condition applies even
without this structure. The next question is how to recover
the syntactic information lost at U in a test that still applies
to a general operator. No claim is made here about the unresolved
finite counts.
