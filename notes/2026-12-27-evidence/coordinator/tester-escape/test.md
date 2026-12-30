# A moving state inside the input of the actual tester

Private first proof for S26-2040/C0-B4T. 27 December 2026. [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106996253). Base 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. Use [the exact B4 rule](../open-mask/rule.md). No change to its admission or delivery. Ordinary argument subject to adversarial review, with the inherited weighted and field lemmas in heights, weighted-trials and hidden-state. No conclusion for the original unrestricted schedule.

## Statement and first falsifier

Fix any closed Q for which the open term Q z has no β-reduct omitting the fresh free z. This includes every Q nonconstant on closed inputs, by substitution. Then the closed operator

    G = λz.F_{Q z}(z)

has countably infinitely many closed β-fixed classes. They can be taken outside the default b(Q z) at their own key. In particular this defeats the use of the ordinary nonconstant three-way tester at either parameter on this installation, even if its key equation has been independently verified. It is not necessary to assume a test of inequality in a term. No conclusion for a constant Q is sought.

The first risk is that changing the key to Q of the actual input loses the visible copy of the state. Q may erase or duplicate occurrences or use them as operators. Also internal work in a pending operator can predate the supply of its state. We will not assume one address in Q forever survives or that any input can be projected from Q by a λ-term.

## 1. One constructor for each tag

Use I=λv.v, π=λx y.x, σ=λx y.y, L(t)=λw.t with w fresh, and the same C as in hidden-state §1,

    D=λm x.m x (L(x σ (x π x))),      C=D σ D →* L(C).

Take any closed β-normal tag t. Define, with literal inlining of the fields and fresh binders,

    S(a)=λf.f t a,          S(a) σ →* a,
    R=λs v.F_{Q (s s (S(v σ)))}(s s (S(L(v σ)))),
    H=R R,                  X(a)=H (S(a)),
    x=X(C),                 c=Q x.

Only t varies. Two supplies followed by removal of S(C) σ inside the two keys and the old child give

    x →* F_c(X(L(C))) ←* F_c(x).

The right path emits once in the old state. Thus x is fixed by G. No installation of a new controller and no activation are used. We must exclude x =β b(c) **for all spellings**, then distinguish different t.

## 2. Arbitrary pending work

A skeleton E(d,d′,m) is an open reduct of Ω z₁ List([z₂,z₃]) P with independent fresh names filled by d,d′,m respectively. Use the actual installed list. Its three places are rigid to exterior work. The first is under Ω. The others are operands of a fresh neutral pair in the retained old wrapper. The wrapper remains linear, as in heights §4 including the extra tail clause. Interior reductions can proceed independently. Whenever both keys are closed and β-equal to c call this a matching field. Allowing independent spellings in readings changes no certificate. Old versus raw classification uses the key in the selected closed pair. Each matching field is openly β-equal to F_c on its last slot. All occurrences are understood capture-free.

A stack is a composition of L and the removable frames S(a) σ, (σ t) a and I a. Count L only. Take the following finite grammar, with open key conditions deliberately expressed as β-conversions.

* A half is λs v.E(d,d′,s s (S(L(v σ)))) with d,d′ each openly β-equal in s,v to Q(s s (S(v σ))). No other external names.
* A pending operator B is two halves applied, or λv with r≥1 successive skeletons down the old slot, ending in B′ (S(A[v σ])). B′ is an independently chosen closed pending operator. The stack A has r copies of L. The keys in the jth skeleton, j=0,…,r−1, are independently openly β-equal to Q(X(L^j(v σ))) in the single variable v. No other external names.

Each half equals R in β by congruence, and each B equals H. For the latter, unfold H once below the first supply and then in its old operand r−1 times. Each supply substitutes S(a) for the variable used as v σ, so removal gives a. Use induction on B′ and erase removable frames. This does not use η. The grammar is closed under β-reduction. The head s in a half and v σ at the end of a stack are neutral until supplied. Supplying the first half gives r=1 because the other half equals R. An internal supply of the final λ in B′ appends its fields, with S(A[v σ]) σ as the new innermost expression in its stack. This is a removable frame. Substitution and congruence add precisely the preceding r shifts in the new key conditions. Internal key work is unrestricted. A stack can only shorten its removable frames or reduce its input. Normality of t prevents an extra case. No key work changes a skeleton or the recursive child.

From B (S(a)) with arbitrary a, every reduct has k≥0 exposed skeletons followed by a pending application B′ (S(A[a′])) with k new L frames and a→*a′. This follows stepwise, retaining the chosen old sites. If a =β C the two keys at each step are β-equal to c by C=β L(C). For arbitrary a, including an open one, the displayed pending and exposed alternatives imply that X(a) has no abstraction reduct. A pending application has an operator admitting a lambda but is itself an application, and any step revealing fields reveals an Ω spine. A pending application therefore cannot be a matching field or an intact default. An intact default has a last half with field body, unlike S(a). The supply exposing fields is not free in heights §3. Its operator and operand each have just one initial λ with a nontrivial application for body, neither is I. These statements also hold after internal work.

## 3. Price of a reading

At the fixed c for this tag, readings reach h≥0 nested matching fields ending in a pending B (S(a)) with a =β C. For n≥2 the price is the weight of the (n+h)th leading lambda of a after exposing it, denoted g(a,n+h). All prices here use ordinary node weights. They are intrinsic by weighted confluence and persistence of leading binders. Any a =β C with any fixed nonnegative weights has g(a,j)→∞ as j grows. Take a common reduct with C and apply hidden-state §1 after a reset.

Further work preserves the price allowing the depth to grow. Indeed a supply adding r fields adds r L frames to the surviving state. Each added charge on an inserted copy or a removed frame changes only the root of the inner expression. Reading below the first leading binder ignores any such charge. This includes the extra intermediate (σ t) a. The retained old child lies under a neutral head throughout. Each further exposed field increases the observed index by one. Free work preserves depth. Stripping the first field keeps the price and increases the order n by one. All these assertions use the same path for each weighting, with no equality between independent labelled histories assumed.

## 4. Export to an arbitrary tester

Fix a reading. We need an extension with its price recorded inside the first key of the next field, stable under arbitrary further reduction in the sense that at least one node there continues to record that same price. The extension must work simultaneously for both sets of weights on this very path.

Expose the (n+h)th leading λ of a inside S(a) first. Denote the resulting state by a₀ and distinguish that internal λ. If necessary supply the first half of B. The first key in the pending body is a term d(v) satisfying

    d(v) =β Q(X(v σ))

in the open variable v. By confluence choose a common OPEN reduct p(v). Reduce d(v) to it while v is still bound. This step may be arbitrarily expensive. Now supply S(a₀) without touching a₀. The visible first key is p(S(a₀)). At each free v occurrence of p(v), the inserted copy receives a possible root prefix. This does not touch the distinguished λ inside a₀. Its price on either arm is exactly the corresponding original reading price.

Here is why some such copy survives in the key on every continuation. Replay the other open path Q(X(v σ)) →* p(v) after replacing v by S(a₀), using no internal reductions of the inserted terms. This gives the very same syntax p(S(a₀)). On it distinguish **all** the selected λ copies in those actual fillings. Their positions agree on the two paths because p(v) is literally common in the open, even when the two weights differ. We do not transfer a complete weighted history from the other path.

For the replay, start with Q(X(S(a₀) σ)) and regard the argument as a marked closed block. Every reduct comes from an open reduct of Q z by filling surviving z occurrences independently by reducts of this block. A step is internal to a copy, or an exterior step copying, retaining or dropping whole copies. A crossing supply is impossible because the block has no abstraction reduct. This is the ordinary zero-filling lemma with residuals. The open reduct always has at least one z by hypothesis. This applies to the replay followed by **any** later work in the key.

Inside each surviving block keep the state along the chosen old children of §2. Its initial state is S(a₀) σ. Along this route the internal λ remains inside a₀ or its reduct, possibly now below L and removable frames. No use of this particular state copy consumes a₀ as an operator. Its stack may reduce, its inner body may reduce, and the first binder of a₀ may receive prefixes. The distinguished binder has index at least two and receives none. Subsequent supplies of the pending variable copy the state into the next pending state as well as into keys, and we follow the former. By the same reasoning this λ is unchanged through later work after p(S(a₀)). In particular at the common key syntax there is a surviving distinguished λ from the inserted fillings in each retained block, and all have the required price on the actual d(v) side. We need only existence on each continuation. The surviving position can depend on that continuation. No syntactic ability of Q to expose its input as a result is assumed.

## 5. All submitted scripts and all key aliases

For any approved comparison at a spelling of c consider **any** reading from its common endpoint T of depth h and order n. Necessarily h≥1 since T already displays a field. Extend as in §4. On the other path unfold the certified open system h times in the original U. Together with the already exposed field this confines any negative price difference (left minus right) within the last child of h+1 chosen fields. This uses precisely the closed-exterior provision of B4. Join in signed weights, as in the direct finite-reading argument. At this joint endpoint the exported λ is reached after h old choices and then the first key. That address continues by 0,0 and cannot enter a further payload beginning 0,1. Distinct choices in a list cannot overlap because a wrapper uses the list variable on a closed pair. Thus this same address has nonnegative difference. All later price observations in this paragraph refer to one common reduction for both assignments. This proves right ≤ left for the pending reading in question. Empty masks use ordinary pointwise comparison instead.

Take all approved weighted inputs in the key class and the ground defaults there as sources, allowing every proof. If x equals any one source, a reading from some source exists by a common reduct and §2. Minimize over all source readings and all n≥2, obtaining μ. Ground defaults and any ground matching closed raw print must cost strictly above μ. This is weighted-trials §3 with the terminal of §3 here. A default must open. Its child is default or print at smaller depth. For a print compare with free delivery. The closed pair persists. A filler cannot make the pair, a back is a default, a departure in the delivered front gives a raw case at smaller depth, and following all delivered fields costs an extra unit at every supplied node of the input. The identical remaining reading at the assigned weights would be cheaper. Unfinished prints use the same zero-index filling lower bound. None of these comparisons requires that an arbitrary approval dominate its own masks.

A minimizing source is therefore an approved y. Join a μ-reading over its written left path by weighted confluence. On the path out of T replay to the same sites with right weights. The preceding inequality gives cost ≤μ. The chosen first child must be the old one, since a raw print on that ground exterior costs more. Restricting the right path inside that child returns to y with a μ-reading of order n+1. Iterate.

Two μ-readings on a single weighted reduct of y must choose the same sites and stop together. If not, take a pair with the fewest common choices before a disagreement. Pending versus field is impossible. Distinct retained wrappers remain distinct. Join the path to this single reduct over the written left arm, continuing both readings at cost μ, then apply the inequality on each reading with the same replay of the right arm. Both first choices have to be its one old site. Restricting gives a pair on a single weighted reduct of y with earlier disagreement. This contradicts minimality.

Fix one μ-reading with pending state a at depth h. Join it with the unbounded-order readings from y. At each joint term the two routes just proved equal end with the identical weighted pending state. Price preservation along the fixed reading works for every order m, hence also the order of the other reading. It gives g(a,m+h)=μ for arbitrarily large m. This contradicts divergence of g. No source represents x.

## 6. Separation of the tags

Suppose x_t and x_t′ have a common reduct. Follow the actual chosen old routes of §2. Pending versus field is impossible. At a first disagreement the visible keys of the common field imply c_t =β c_t′ by the separate Ω argument. One matching old wrapper is a raw wrapper on the other route. The selected closed pair therefore has second component β-equal to the corresponding default by the inherited print and link lemmas. Yet its selected child still represents x_t or x_t′, as follows from §2 and C=β L(C). This contradicts §5. At a common pending application the last operand is both λf.f t a and λf.f t′ a′. The normal tags are identical. Taking any infinite sequence of different normal tags proves countable infinitude, since syntax is countable.

For the intended tester if q(u,z)=βK exactly on the designated cases including z=β b(q(u,z)), fix u. If it were constantly K, these cases could include only the specified finite set at that key, whereas there are infinitely many normal classes. At least one successful input exists by design. Thus Q=q u is nonconstant. The preceding proof applies separately to each row. This is an obstruction for this particular admission rule, not a result for the unrestricted padded controller.
