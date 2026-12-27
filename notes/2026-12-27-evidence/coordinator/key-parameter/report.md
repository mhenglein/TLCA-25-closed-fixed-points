# One cheap operand does not keep a key separate

27 December 2026. C0. [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115103460) · [base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89). Work in pure beta. The question and limits are in plan.md. This tests a proposed change to the list. Its merger does not give a v2 merger.

## 1. What a free parameter really keeps

Use an open input m(z), only z possibly free. On the right of a fixedness trial the old input is θm = m[z H / z] for closed H. Track a p-round horizontal reduction of m and a q-round reduction b starting at θm. Substitute θ in the horizontal reduction without working inside its inserted arguments and project it over b.

In the resulting p rounds **every surviving z keeps one first argument, a reduct of H within q parallel rounds**. The first argument does not change internally during this projected horizontal path. Erasures and copying are allowed. The statement concerns the chosen projected reductions. It makes no claim about arbitrary reductions between the same endpoints.

To verify, consider an ordinary parallel selection with an additional atomic case for z u with H ⇒^j u. Such an atom must be left intact. No bare protected z is allowed, and a newly bound variable is unrestricted. Project this selection over a single unrestricted parallel step. In the atomic case the latter can only advance u by one round. This gives another atomic case at j+1. Under a binder adjust the protected set. In a root tile the residual step uses ordinary parallel substitution. A protected application has a neutral head and the inserted operand has no free variables. Neither is affected by substitution into the surrounding scopes. All other variables can be filled by two ends of another protected round. Thus the tile works with the same bound on all copied atoms. Iterate over p columns and q rows, allowing idling. This is the content of Freeze.lean, with Closed lifted under names. Its theorem persistent gives a particular rectangle and its cost on the chosen horizontal edge. A path has at least one such step for reading atoms, or one can use an idle step. It does not assert that a zero-length proof has a decorated derivation.

When moving to a new open grid row with this same substitution and q opposite rounds the estimate starts again at zero before projection. Restriction to a subtree which is not entered through the protected argument preserves the estimate as witnessed by the inductive rules. No addition of successive q budgets at that first occurrence is needed. A later operand of z or a generative site outside this old subtree has no such protection. In the counterexample below even the first operand stays completely untouched.

## 2. A closed list with the obstruction at every computable threshold

Fix closed K which is literally an abstraction. Use P₀ of the retained-key construction with the middle list replaced by I, so P₀ →* Ω K I P₀. Explicitly take δ=λx.x x, Ω=δ δ, I=λs.s, M=λi l d.d,

    D₀ = λj r s t u. j δ δ Kʲ I            B₀ = λx.x M x D₀ I (x x)
    P₀ = B₀ B₀                            T_c = Ω c I P₀.

As in Heights, j guards the applications in K. The partial result after firing the first call is (B₀ M B₀ D₀ I) P₀. The remaining head calculation gives (I δ δ Kᴵ I) P₀, which restores T_K. The half B₀ is normal. In particular P₀ has a persistent terminal copy. For c =β K the two operands P₀ and T_c are beta equal. No T_c reduces to P₀, by its permanent Ω head.

With [c,u]=λh.h c u, let V_z be the five/three literal list with an extra free name z passed to its print programs. It has the same two head blocks. Each actual printed open word l(z) is produced as the application to z of the delivered closed code for λz.l(z). This is normal on the free numerical index before the supplies since the actual print has a neutral head there. Only plain delivery and the ordinary two expansions realizing a link are needed. Write

    F_c[u]​(z) = Ω z c V_z([c, u(z T_c)]) P₀
    H_c       = λx z.Ω z c V_z([c, x(z T_c)]) P₀

with u(v) denoting literal substitution of v for z in the open template u, and x(z T_c) in H ordinary application. The use of z in the generators need not be linear. They are the same fixed expressions for every c. In particular the full syntax of all print channels uses the usual numerical fixed-program construction of Heights, with K fixed independently, and no circular invocation to form the literal body. Define

    C_{c,L} = λr t z.Ω z c V_z([c,r r t (z L)]) P₀
    X_{c,L,t}(z) = C_{c,L} C_{c,L} t z
    b_c(z) = X_{c,T_c,D}(z),              D = λa b.b
    A(z) = X_{K,P₀,I}(z).

Put F_c^n for iteration on open templates. For every closed c and closed tag t, from X_{c,T_c,t} there are exactly three **specified** single head steps (not a minimum claim) to the literal F_c[X_{c,T_c,t}]. These supply r,t,z. In particular b_c is fixed as an open template. A is fixed at K since T_K =β P₀ and X_{K,T_K,I} is fixed there. No assumption about marker separation is used. Here the recursive outer controller and the stored P₀ are different terms.

Take a total computable complete enumeration of written finite scripts

    m(z) ⇒^p N(z) ⇐^q F_c[m]​(z).

Require only z possibly free and c closed. Count idling as needed. For each well-formed record at numerical address i approve exactly when j(c,K) > s(i,record) with s total computable and j minimum sum of parallel lengths to a common reduct. At each approval print the pair of open words

    [c,F_c^d[m](z T_c)]  ~  [c,b_c(z T_c)],

where d is any nonnegative total computable delay for that record. Apply the displayed substitution after forming the iterate. Rejection can print I on both sides. Each actual iteration has finite syntax. The construction permits any computable padding and any prescribed additional copies of a record. Finding one occurrence of an explicit valid record is effective by complete enumeration.

After i front steps carry the original token to the indicated address. One back versus one front there identifies the list outputs on the two incoming words, by the identical next root and first child used in Heights §2. Since m is fixed, F_c^d[m] =β m. Congruence therefore gives F_c[m] =β F_c[b_c], hence m =β b_c. This works openly, without testing closed substitutions only.

For c not beta equal to K all closed solutions Y of H_c have Y z =β F_c[Y z] with fresh z. A finite written join exists. It passes. Also Y =β λz.Y z since the original fixed equation gives an abstraction, so this proves uniqueness on every such row. There is no eta rule.

### Finding a passing K-equivalent script

Fix the whole installation. For closed c use the explicit three-step proof above at tag I and q=0. Find one index for this very record and compute its actual threshold s_c. Both C and the two literal endpoints can be written from c without reducing c. Thus s_c is total computable on closed syntax. Let g be any prescribed total computable extra margin (zero suffices).

There is an effective diagonal construction of c →* K with j(c,K)>s_c+g(c). Use a closed interpreter U such that U n̄ m̄ reaches I on termination of the nth program on m and has no abstraction reduct on divergence. A deterministic machine loop returning I only at a final configuration gives exactly this property by weak head standardization. Write D_i=(U ī ī) K. Take the program e that, on i, computes the syntax D_i, s_{D_i}+g(D_i), tests by finite search whether D_i and K join within that many parallel rounds in total, and diverges if they do, halting otherwise. The program e needs only the supplied i and the fixed interpreter and listing. Set c=D_e. A positive bounded test forces divergence, contradicting even convertibility to the abstraction K. Hence the test fails, the program halts and c reduces to K. This argument works with an enormous literal expansion cost or with padding chosen as a function of that cost.

At this c the accepted equation implies

    A =β X_{K,T_K,I} =β X_{c,T_c,I} =β b_c =β b_K.

In fact every closed tag t in the displayed family at K has the same value. Repeat with that tag. One c may also be used for any given finite list of tags by taking the maximum threshold. The entire technique only needs a uniformly soluble family of records that specializes to the intended alternative. This is related to the cofinite selector obstruction of Exceptional row §A failed source of examples. Here a specific qualifying proof passes the literal gate with a chosen excess cost. The merger persists for every computable threshold on actual records.

In the explicit proof, the old call uses z T_c at its birth with q=0. From that literal occurrence the forward three-step unfolding can continue at every deeper level, first argument T_c intact. This is compatible with the failure of separation. The equation for A has a representative in the class of T_K at this site. No comparison to an **ancestor of literal P₀** within the required budget follows from having that class. In particular the premise X →* P₀ in Retention §3 cannot be replaced by X =β P₀. Take X=T_c, with p=q=0 and the unboundedly expensive c above. The tail copy is even literally P₀.

This does not say all solutions at K are b_K. It does not give a merger for the original v2 controller. There the old and terminal P share the second half, so changing the key in that half changes the required terminal. The three-step family is not available from this calculation.

## 3. Why a simple reset cannot repair this route

An attempted repair keeps the history H and tests it on an official key or on the latest proposed key. Combining an older a with a current b would ideally preserve a on diagonals and give K on a reset. Test just the following two closed equalities for an arbitrary binary template R with no other free variables:

    R(Ω,Ω) =β Ω            R(a,K) =β K,       Ω ≠β K,  a ≠β K.

Then R(x,y) →* y openly. More precisely if the first equality uses r parallel rounds on the left then r suffice in the open calculation. The second test has no price bound.

Generalize to a template with any set of input labels, having finitely many occurrences. At the second test suppose only the designated label w can have value beta equal to K. At the diagonal all inputs are Ω. The latter is rigid up to stutter, and is never a lambda. Lift an r-round path to Ω through this simultaneous substitution, with the same r rounds, using the inert substitution lemma of Probes. A surviving variable must be the entire result since Ω contains no proper copy of itself. An expression yielding the literal Ω with no surviving variable is constant at that point, contradicted by the other test. At the named inputs it follows that the surviving label must be w.

The cost consequence covers arbitrary finite trees of different such templates. Follow the distinguished input at each node, ending at y. Suppose the open calculations along this path each use at most p rounds. Then the entire tree reduces to y in at most p rounds, regardless of depth, width and all rejected subtrees. More generally if y ⇒^p t the same tree reaches t in p. At a gate simultaneously substitute the designated child's p rounds and idle on all other children, padding the open computation to p. A parallel step respects parallel substitution. Between the two reductions of the designated child the surrounding computation may copy or discard occurrences. No multiplication by the depth occurs. If one first performs r arbitrary rounds on the tree, a rectangle still gives a join to y within p and r on the respective sides.

In particular for a literal abstraction K, an earlier c can be beta equal to K with directed price as large as desired, even if the latest K is already available in just such a reset. Use Delay.point h (const K) and the library lemma Delay.spent. Every delayed term needs h rounds to reach an abstraction on its own side. Every repeated reset chain with that earlier c at the undesignated positions and terminal K still has the bound p. This is a separate obstruction for the reset, not a proof about all possible update languages. Omitting the Ω test, for example when the keys are restricted to a special range, would require a different argument.

## 4. Evidence boundary

Freeze.lean proves the protected square, rectangular iteration, first argument statement and substitution on the actual untyped syntax. It does not prove a blanket assertion for all arbitrary tilings or for occurrences inside a later key. Reset.lean proves the two closed tests, the tree rule and the counterexample to recovering the earlier price. It imports the inert probe and the delayed point. The open list's particular construction and the unbounded diagonal are ordinary proofs. Next test an intrinsically shared half instead of a separately inserted stored operand, where a uniform three-step proof would be unavailable. No claim follows for Q001.
