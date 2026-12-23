# Fixed point probes below a prescribed bound

23 December 2026. #149. Base 45e3258. For the proposed obstruction
we need *one and the same* family with two properties.

1. An equality between two different labels permits independent
   replacement by an open input on each of two axes, as in C012.
2. There is a common upper bound on the interpretation of each
   probe. It should work in a web with consistency restrictions on
   finite sets of inputs. We cannot assume stable functions.

In particular, when a term b denotes a subset of a set Z mapped
into itself by F, try to keep the value of every probe in Z. Then
look for distinct recursive values above that common value which
cannot have a joint upper bound. This could force infinitely many
actual closed fixed points even if the incompatible test values have
no closed names. To settle the unrestricted problem that way would
need a separating test whenever the count exceeds one. Test this
last implication also on a list with indistinguishable labels.
Use pure finite lambda beta, including divergent terms.

## Test before implementation

Start with two selectors J and G and a normal guarded code Q of F.
Use one stored variable d, one data argument T and two access paths

    J = λd q.d                G = λd q.q I         I = λx.x
    R(v) = v I (λd q.v)
    D = λv.v T G (v T J R(v))
    M = λu k.k D Q            P = D M.

Choose a normal T with T G y reducing to b for arbitrary y. Then
R(M) reduces to M, M T J gives D and M T G gives F. But the new
argument R(v) can be supplied *without* being reduced. Check the
open substitutions on arbitrary conversion paths, especially
pending selectors accumulated by many iterations, including
computations under binders.

In a graph interpretation take a minimal finite A in M with
D applied to A escaping Z. Check whether R(A) must be A. If so,
two steps through the outputs of the tokens must permute A. The
first domain bounds might then force A inside the interpretation
of I, giving the desired contradiction by D I = b. Test the
counting step and the transfer to joins in temporary Lean. If
successful, deduce a consequence for arbitrary finite compatibility
tests and look for the actual limit on their separating power.

## The conclusion

For each closed F and each closed b there is a computable sequence
of closed fixed points P_i. In **every** web as defined below,

    if ⟦b⟧ ⊆ Z and f(Z) ⊆ Z, then ⟦P_i⟧ ⊆ Z                        (1)

for every i. Here f(X) = ⟦F⟧ · X. We can choose a single b = U
independently of F, obtaining the least interpretation among closed
fixed points. The very same P_i work in all the models.

If any two of these P_i agree in pure beta, for some d ≥ 1 and
closed B we have the two **open** equations

    B(z,P_i) = F^d z = B(P_i,z)                                    (2)

at a free z. This uses full beta equality of *terms* as hypothesis.
Consequently if S(F) is finite there is a **single d working in
every web** such that, writing p for the least interpretation
above, for all k ≥ 0,

    X_j ∪ p legal separately for 1 ≤ j ≤ 2^k
       implies
    p ∪ ⋃ⱼ f^(kd)(X_j) legal.                                     (3)

Together the semantic fixed points containing p have a greatest
member, also bounding every complete history above p. There is an
important difference from the [stable model result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/stable-recursion.md).
These models allow disjunction. No preservation of binary meets is
required. They need not make all fixed points equal. Below we use
(3) with **unnamed** values when every closed fixed point has *the
same* interpretation in the separating model. In particular failure
for a single web at all d proves **infinitely many distinct actual
closed terms modulo beta**, without a definability hypothesis on
the test values.

### The semantics

A web consists of tokens. A collection of legal finite subsets is
downward closed and contains the empty set and all singletons.
An arbitrary subset is legal if all its finite subsets are legal.
For a finite legal A and a token t there is a code [A]t, itself a
token. The coding is injective, arrows associate right, and a
finite collection of codes is legal iff for **every** subcollection
with legal union of domains, the set of its results is legal.
For binary conflicts it suffices to say two arrows with compatible
domains must have compatible results, and that this is the only
reason for a pair of arrows to be incompatible. Here compatible
means that the union is legal.

Use the domain of legal sets under inclusion. Put

    X · Y = {s | [A]s ∈ X for some finite A ⊆ Y}.

This is legal. For any finite set of results all their arrow
witnesses are compatible together, and so are all the domains.
Variables read the assignment, application uses this operation,
and λx.M contains precisely the [A]s with s in the value of M at
x = A. This is legal by monotonicity on taking a legal union of
any selected finite set of input assignments. The induction giving
monotonicity also shows that each membership uses only finitely
many tokens from each variable. In the application case take the
union of the supports for the operator and the finitely many
members of one domain. In the abstraction case keep the prescribed
finite assignment to the bound name. Hence applying an abstraction
to a legal set gives its body at that set. Substitution then gives
beta soundness, including under binders. Write κ(X) for the value
of a vacuous abstraction with body valued X. In particular
κ(X) · Y = X.

## The syntax of the probes

For any closed term b use a normal Q_b with Q_b I reducing to b.
For instance abstract a fresh j after guarding every application
M N by j M' N' recursively through both children and through
binders. After supplying I remove the guards, also under binders.
Use Q = Q_F. For N_i take different large normal numerals, and

    T_i = λk y.k N_i Q_b.

Use T = T_i in D and M. We have T G y = b and D I = b.
Since M u k reduces to k D Q, we obtain for all i

    R(M) = M,      M T G = F,      M T J = D,      D M = F (D M).

In fact fixedness does not require T to be normal, nor to have a
particular action. It holds at **every** T, including with a free
variable. At finite count every closed T gives the same class.
Indeed the function of T has finite range and is constant there by
the [finite range argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/finite-index.md#3-what-a-reduction-must-avoid).
In brief, positive search among finitely many distinct representatives
would otherwise give a nonconstant total computable beta-invariant
classifier on all closed inputs. A program waiting for its own label
and then returning a closed input with a different label contradicts
that classification, by the recursion theorem and evaluation in
lambda calculus.

### The argument before its return

Fix one label. Call the following terms carriers, inductively. K(v)
means λu.v, different from the selector G. Put L = λk.k D Q.

    M
    V I (K(K(W)))                  V,W carriers independently
    L (K(K(W)))
    K(K(W)) D Q
    K(W) Q.

Every carrier reduces to M, and its only possible outer abstraction
is M. The list is closed under one parallel beta step, which can
contract any selection of existing redexes inside first. Indeed the
first two-operand application can advance its children or use a
literal M to give L at the first operand. The last three shapes
either keep their shape with a changed carrier or advance one
line, with the last giving the new W. In particular the two
occurrences of a variable copied by R may take **different** paths.

Mark whole terms of the form H W, with W a carrier and H any one of

    D,          V T J,          L J,          J D Q,          K(D) Q.

These terms all convert to P_i. Every parallel step on a mark
stays at a mark except possibly at the root of D W. Indeed the
second form of H can advance V T to L when V is M. Each remaining
form can advance to the next, the last giving D. Only D can supply
a binder at that root. The root contraction gives exactly

    W' T G (W' T J R(W')),

with W' a carrier. Mark the right argument as a new call. The
operator W' T G converts to F. Its further reductions can be left
entirely unmarked.

### Why different labels do not touch

Choose N_i = λh.h … h with strictly increasing numbers of variable
leaves, all longer than any such spine in the fixed terms Q, Q_b
and the selectors. Use the same convention of association for
every numeral. Each occurs under its own lambda. No other such
numeral occurs in a carrier or marked term, even as a subterm.
Indeed the displayed new lambdas have bodies with an abstraction
inside, or are the short fixed selectors or the guarded codes.
The extra abstractions in the carrier grammar always enclose M
or D. A proper subterm of a numeral has no lambda. This proof
also covers the final selector stops. Every mark contains the
literal N_i since its operand contains M. Therefore a mark of
another label cannot be inside it or equal to it. This argument
does not impose a restriction on unmarked parts of a reduction.

### A join

Start with P_i as one mark of generation zero. In a finite path
carry the marks through applications and binders, copying and
erasing them with the enclosing substitutions. Their roots are
applications and they are closed. Thus no enclosing step uses a
marked binder, and no exterior substitution changes the interior of
a mark. At the exceptional root contraction described above increase
the generation of the new mark by one. This describes ordinary
one-redex paths as well as parallel ones.

If P_i = P_j with i and j different, take a finite join. Use d
positive at least every generation on **both** paths including
erased marks. In the common term replace the i marks at generation
r by F^(d−r) x and the j marks at generation r by F^(d−r) y,
with x,y fresh. These replacements are disjoint. Abstract x,y
to obtain B. With y specialized to P_j, all the j replacements
restore their original values by fixedness. The i reading now
replays the path from F^d x. At a root contraction the old reading
is F^(d−r) x, and the next reading is W' T G applied to
F^(d−r−1) x, equal by the operator calculation. All other
internal changes at marks are invisible. Exterior steps replay
by substitution. The same proof in reverse roles and the
hypothesis P_i = P_j give (2). The names on the two axes are
genuinely free.

## A minimal finite set

Use term letters also for their values in one web. Suppose Z is
legal, b ⊆ Z and F · Z ⊆ Z. If D · M is not inside Z, take an
inclusion-minimal finite A ⊆ M with D · A not inside Z. This is
possible by one arrow witness. For A ⊆ M write

    R(A) = A · I · κ²(A) ⊆ M · I · κ²(A) = A,
    D · A = (A · T · G) · (A · T · J · R(A))
          ⊆ F · (A · T · J · R(A)).

There must be s outside Z in the last argument to F. Consequently

    w = [B][C][A']s ∈ A,    B ⊆ T,    C ⊆ J,    A' ⊆ R(A) ⊆ A.

As w belongs to M, the token [A']s belongs to M · T · J = D.
So D · A' has s, forcing A' = R(A) = A by minimality.

Each token in A offers at most one result after two applications.
Since **all** the finite A is covered by A · I · κ²(A), every
token must offer this result, all results belong to A, and the
first domain of every such token lies inside I. In particular,
starting from w, two result steps put [A]s in A. Applying the
first domain assertion to **that** token gives A ⊆ I.
But D · I = b ⊆ Z, a contradiction. This proves (1).

In contrast with forcing a long cycle by a long list of arguments,
the two different uses of A here force a domain bound at one
fixed arity. No bound on a partial web or transfer to a larger
one is needed.

## The common lower bound and the greatest fixed point

For clarity here is the extension of the
[least term calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/graph-recursion.md#2-the-common-part-of-all-closed-terms)
to the consistency condition used here. Take

    J₀ = λx.x (x x)
    a = λy.y (y K(K(y))) J₀              U = a a.

Then ⟦U⟧ is the intersection Σ of all closed interpretations.
Write d(r), o(r) for the domain and result of an arrow r. Say r
is cyclic if a positive number of result steps returns to r.

We use the following sufficient test. Suppose H is a finite legal
set of arrows, o permutes H and for r ∈ H,

    r ∈ d(r) ⊆ H,     d(o(r)) = d(r),     t ∈ d(r) implies d(t) ⊆ d(r).

Then every r in H belongs to every term with variables assigned sets
containing d(r). For a variable this follows from r ∈ d(r). For an
abstraction use the test at o(r), including d(r) as the new argument.
For an application use the predecessor of r in H with the same
domain, and test the operand at every member of that domain. This is
a simultaneous induction on the term.

Given s ∈ U choose a minimal finite A ⊆ a with s ∈ a · A. Put
V = A · κ²(A), X = A · V. Since a · κ²(A) = A we have V ⊆ A.
Then X ⊆ a · A = X · J₀. The set X is finite, so the results must
permute X, with every domain there contained in J₀. In particular
s ∈ X, through an arrow p = [B]s in A with B ⊆ V. Since p is in
a, minimality gives B = V = A. Results permute A too. Thus p is
the unique cyclic predecessor of s, so p ∈ X. It follows that
A = d(p) ⊆ J₀.

For every r ∈ A, membership in J₀ gives
o(r) ∈ d(r) · (d(r) · d(r)). To start this calculation at p we
know all members of d(p) are cyclic. Hence the supplying arrow
must be p, so p ∈ A and A ⊆ A · A. The latter forces every domain
in A inside A. Now for each r ∈ A all members of d(r) are cyclic,
so again only r supplies o(r). Thus r ∈ d(r) ⊆ d(r) · d(r).
Results permute d(r) and each domain there lies in d(r). Taking
the member o(r) ∈ d(r) gives d(o(r)) ⊆ d(r), hence equality by
cycling. The test applies with H = A and s ∈ A. All uses here
evaluate at subsets of already legal sets. This proves U ⊆ Σ,
and the reverse inclusion holds since U is closed.

Use b = U in the probes. For any one probe its interpretation p
contains Σ and is fixed. It is contained in every legal Z ⊇ Σ
mapped into itself by f, by (1). In particular all these probes
have exactly the same interpretation, equal to

    p = ⋃_{n≥0} f^n(Σ).

Indeed Σ ⊆ f(Σ) since F U is closed. This increasing union is
legal and fixed by finite dependence. The interpretation of
every closed periodic term contains p, by iterating the first
inclusion from Σ along multiples of a period. When S(F) is
finite we may use the same p as the centre of (2) in every
model.

For k = 1 in (3) evaluate B on the two arguments X₁ ∪ p, X₂ ∪ p.
By monotonicity and the two open equations its value contains
p and both f^d(X_j). The arguments need only be separately legal.
For general k split in halves and apply the k = 1 result to the
two legal unions at the previous level. Use monotonicity of f^d
to include every required term. No distribution over joins is
assumed.

Let C consist of the legal X containing p with X ⊆ f(X). Its
union H is legal. Every finite selection of tokens uses some
finite number of sets in C. Pad with p to a power of two and use
(3), since each selected X is contained in each of its iterates.
Monotonicity gives H ⊆ f(H), so f(H) itself belongs to C, proving
equality. Thus H is greatest among fixed elements above p, even
if it has no closed name.

A further compatibility conclusion covers unrelated predecessors.
Consider each legal Y ⊇ p having predecessors of every finite
length above p. To see the conclusion,
take the union V of **all** such Y. It is legal by taking, for
each finite selection, predecessors of length kd for k large
enough and then using (3). Also f maps this collection into
itself.
For unrelated finite predecessors one cannot infer a coherent
history by this reasoning. The greatest-fixed-point assertion
above uses only C. In particular the bound by H applies to
complete backward histories X₀,X₁,… with f(Xᵢ₊₁) = Xᵢ and p ⊆ Xᵢ,
since the union over a history is legal by the same finite
argument and belongs to C. This includes all the denotations of
closed periodic points.

## Checks

Temporary inputs outside the tree, each run by
`lake env lean --stdin` from formal/ with Lean 4.33.1 on 45e3258.

* WebReturn.lean, SHA-256
  `6df2115e513cc4ef8d4e58a4ac4899f6b3598fc5d33b53ea774abaf1e99de4dd`.
  Web.lower checks the finite support minimization, two result
  steps, and the conclusion under the displayed inclusions for
  the two selectors and the D application. It assumes
  finite domains and unique decoding. The model construction and
  verification of those inclusions are ordinary. Its reported
  axioms are propext, Classical.choice and Quot.sound.
* DoubleCall.lean, SHA-256
  `4604d4f9fdd60d24989403d5c31489104c4e2133b68144a8030927ef0a346b80`.
  DoubleCall.step, restore, compute and solution check the
  carrier transitions, the mark states, operator recovery and
  fixedness with Q I. The step and solution checks report only
  propext and Quot.sound. Distinct markers, the reading of a
  whole join, and the order conclusions are ordinary arguments.

See [the application and the limit](hidden-test.md). The bound
on legal unions does not assert that equality of interpretations
implies beta equality. The unrestricted problem is still open.
