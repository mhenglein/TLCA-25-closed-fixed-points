# Which nested calls must a finite list consume?

C0, 27 December 2026. Definitions, assumptions, tests and scope in spec.md. The new protection condition concerns one actual occurrence in an actual reduct. There is no charge for a hypothetical instantiation of enclosing names.

## 1. Two kinds of fields

A field is an open reduct, with z a fresh free variable, of either

    F(z)                           or
    D_y(z) = Ω(λv.A₀(z, J₁(y) G₀))                  (any closed y).

Use the normal first successor index. In the first front step of F(y) the input y moves to the indicated child and a new front is born. D_y(z) puts z in its place. Thus

    D_y(T(P)) →* C(y) ←* F(y)                                      (1)

for an actual first-kind field C. Use the root erasures to P on the left. On the right take the first front and deliver A S, then P. The old y has not moved internally.

Both fields have a single z in one wrapper v^g z. Work outside z cannot consume, copy, or erase this occurrence. Under closed filling, every reduction splits into exterior work and internal work on that one input. These claims are literal. Use the repaired exterior sort proof in Heights §4 with Y for entire wrappers and T for tails. D starts from the same head supply with an extra child applied to a tail. Both are allowed by the T,T application rule. The repeated arguments of the templates use only functions or numerical parameters, and the formal payload and tail occur once. No exterior redex can use the filled input as operator. Reductions under a partial supply are included. In particular every step of complete development acts, on the one input, by precisely its complete development.

In a reduct of F(y) an occurrence of v^g u for **closed** u under the displayed outer binder is from y or from an actual raw. In the first case y →* u. In the second, Raw →* u with an actual numerical iterate. Indeed v only occurs in outer wrappers. The closed input and index programs contain no free v. For g>1 one cannot start a full g-wrapper strictly inside a g-wrapper, since the argument of the last v contains no free v. In the raw case the invariant of Heights §4 lets us fill pending numerical parameters by initial indices. Filling leaves the observed closed u unchanged and gives the forward reduction from an unreduced numerical input. This also applies to the reduct of D_y(x), with x and y as the two possible non-raw sources. No simultaneous alignment of two histories is needed.

## 2. A height on spellings

For the chosen word define families of closed terms

    W₀ = { T(p) | P →* p }
    W_{n+1} = { C(u) | C either field, u ∈ W_n }.

The witness includes the one distinguished stack. Any continuation protecting it stays at the same witnessed depth. For W₀, all arguments are normal, each lambda is unused and only p can move. For W_{n+1}, apply the splitting above and induction. In particular the option to stop protecting on erasure or duplication does not arise on such a witness. Write a(x) for the least n with x →* u ∈ W_n, or infinity if none. Along reductions a can only increase. All statements about minima use the extended natural numbers.

The actual raw delivery to the displayed literal l gives

    a(Raw) = a(l).                                                  (2)

One inequality uses Raw →* l. For the other, project delivery over any reduction to W_n. Every selected delivery step and each residual has an operand different from every letter. In Heights §3 the arguments used are boxes with two unused leading binders, π, σ, the handler E and translated Scott indices. The nonconstant normal words in this list have a different normal form from any allowed letter, the indices have two leading binders. Any use of an operator with at least two leading lambdas also excludes contracting a constituent, since its body here starts with another application or an Ω-headed term. These exclusions survive interior reduction and substitution. More precisely at a stack constituent the operator is a single lambda with body an application, a shape that cannot literally start with two lambdas. The usual free rectangle, by the parallel substitution proof or by projecting a single selected contraction over one other step and iterating, therefore gives a continuation protecting the chosen stack to a reduct of l. No residual theorem for the arbitrary protection predicate of spec.md is being used here. If an operand is a box, the fresh binders remain unused after substitution. For the fixed normal operands the distinction persists by closure.

The value a(A S) equals a(P). Before the root fires a reduct of A S has a lambda as its operator with body a reduct of P. It cannot be in W₀ since either the last argument differs at h=1 or the next operator in the stack is a lambda, whereas p always has operator Ω. Nor is it in W_{n+1}, whose operator is Ω. After firing one has a reduct of P. Also a(I)=a(D)=∞.

Put

    e = min({a(P),a(B)} ∪ {a(xᵢ) | approved i}).

By (2) and xᵢ →* Nᵢ, each raw has height ≥ e. For all closed y,

    1+min(a(y),e) ≤ a(F(y)) ≤ 1+a(y).                               (3)

The upper bound uses the first field. A reduct of F(y) cannot belong to W₀. In W_{n+1} its distinguished wrapper contains a closed W_n member. Read its origin at the exact endpoint by §1. This gives the other inequality even if the distinguished wrapper has moved to an unfinished part of the list.

If e is finite, P and B both have height at least 1+e. Thus some approved xᵢ attains e. For **every** such approval and **every** realization xᵢ →* u ∈ W_e, any path from u to a reduct of F(y), for any y with a(y)≥e, must consume at least one of the h constituent calls on the chosen occurrence. Otherwise it would end in W_e in contradiction to (3). There are such paths for y=xᵢ by confluence. In particular a(Nᵢ)>a(xᵢ) at every minimizer.

Consequently e=∞ under the first condition of spec.md. Even the following weaker hypothesis suffices. For each approval of finite height there is **some** reduct of F(xᵢ) of height at most a(xᵢ). This includes a(Nᵢ)≤a(xᵢ). A replacement occurrence at a smaller depth is allowed. No bound on computing a and no decision rule is asserted.

## 3. Exposing a stack on every representative

Set E(x)=D_x(T(P)). Guard every application M N recursively by d M' N', translating under binders, with the old x a distinguished atom. After translation put r r t d in that hole without translation. Call the body H(r,t,d). Define

    C = λr t d.H(r,t,d)                Z(t) = C C t I.

C here is a controller, not a field. It is finite and normal because d is neutral and the one unguarded application has neutral head r. At d=I remove the guards by the steps I M' → M', leaving the original applications intact. Hence

    Z(t) →* E(Z(t)) →* C₀(Z(t)) ←* F(Z(t)),                           (4)

where C₀ is the particular first-kind field of (1). In particular the template is closed after abstracting t, and all outputs are fixed. Every Z(t) is a zero, by confluence with the Ω-headed result.

Use Δ for complete development of all present redexes. For every k≥0

    Δ^k Z(t) →* W_{k+1}                                             (5)

where this denotes membership of the endpoint. At k=0 use the first arrow of (4). In Δ Z(t) the initial C C fired, and the tag was developed. Thus Δ Z(t) →* C₀(Z(Δ t)). Complete development is monotone for reduction. For a parallel round M ⇒ N the two triangle completions give N ⇒ Δ M ⇒ Δ N. Applying Δ^k to the last field retains one first-kind field with input Δ^k Z(Δ t). Apply the induction hypothesis there. This also proves the same statement with a different prescribed base at k=0, using the same inductive step.

If y =β Z(t), choose a join. Some Δ^k Z(t) is a reduct of that join by cofinality of complete development. Hence a(y) is finite. When e=∞ this excludes P, B, every approval and every raw, independently of spelling. In this case (3) gives a(F^n(y))=a(y)+n. For n≥1 every proof starting on a minimum witness for y and ending at a reduct of F^n(y) must consume part of its particular stack. This does not require the unprojected proof submitted at y to fire a literal constituent in its starting syntax.

## 4. Distinguishing arbitrary closed tags

Here is a separate argument, so that no stack consumption is assumed between two copies of the controller. Fix t and define

    V₀ = { Z(b) | b =β t }
    V_{n+1} = { K(u) | K a first-kind field, u ∈ V_n }.

Every member is beta equal to Z(t) by (4). Every y =β Z(t) reaches some V_n by the same cofinality argument as (5), using the identity path as base. Suppose Z(t) avoids P and B. Thus no V_n can be a reduct of a raw or of T(P), since these are beta equal to P,B,I or D, with I,D impossible for a zero.

If Z(s) reaches V_n then s =β t. Use induction on n. Before C C fires only the tag changes. After this first supply, no reduct can again have form C C b I. Before supplying the tag the leftmost two-argument prefix in that expression would have to be both a lambda and C C. After the tag but before I the operator before I is a lambda. After I the last operand is beta equal to an outer list abstraction and cannot equal I. For the last statement, the top guarded form is d (d δ' δ') L' where the primes denote guards, so the last argument remains in place after d becomes I. By confluence it is beta equal to the list abstraction of (4). That abstraction cannot be I. Its body retains tail sort T and is not the bound variable. Equivalently consider the supplied stage, whose deterministic head path continues indefinitely and cannot reach a variable head. The assertion includes earlier internal work under t and d, since before d is filled all the top d applications stay neutral. This proves the base.

For the successor case the target is Ω-headed. The C C supply has occurred and the endpoint is a reduct of the literal one-step result from Z(s), by commuting earlier tag work. From that same result there is the prescribed administration to E(Z(s)) by the two remaining supplies and removal of guards. Project it over the endpoint path. No projected contraction can consume the displayed C C of the terminal V₀. The tag supply operator has two lambdas with a d-headed body and thus cannot reach the three-lambda normal C, the last supply uses I, and guard removals have operator I. These exclusions persist under substitution and reduction. The endpoint stays in V_{n+1}, because only the terminal tag or exterior fields can change. In the resulting reduct of E(Z(s)) read the distinguished v^g u of the outer field with u ∈ V_n. The raw and T(P) alternatives were excluded. Hence Z(s) reaches V_n. This proves the induction. In particular if Z(t) =β Z(s) then s =β t, provided Z(t) avoids P,B. Preservation follows by congruence.

Thus e=∞ gives a single closed map injecting the entire closed beta quotient. The total fixed set is countably infinite. Conversely a finite total forces e finite for **every** permitted word on this very same list, with the actual compulsory occurrence of §2. This last assertion assumes neither marker separation nor any blanket admission test.

## 5. Shielding a submitted path

For an arbitrary closed fixed y choose a finite join y →* q ←* F(y). Define

    wrap(M) = (λw.M) I              w unused
    hat(x) = x
    hat(λx.M) = λx.hat(M)
    hat(M N) = hat(M) wrap(hat(N)).

The translation commutes with substitution up to fresh names. A source contraction is simulated in its translated context by supplying the wrapped argument and then unwrapping exactly the copies substituted for the bound variable. If there are none nothing is unwrapped. The arguments of selected steps are either applications or I. The final unwrappings from hat(q) to q also use only I. None is a letter. Meanwhile F(hat(y)) →* F(y) →* q with no restriction on that arm, and hat(y) =β y. Therefore the full direct rule of spec.md approves a representative of every closed fixed class. Every approved class is B, and B is fixed, giving exactly one. This works even for banning every contraction at a closed normal operand other than I on the submitted left path. The right path in this proof need not satisfy such a ban.

There is no use of completeness of the list of approvals in §§1–4. In §5 completeness for the described direct witnesses is essential. The decidable instance checks a finite submitted sequence of single contractions. It can equivalently accept those as singleton parallel selections. Additional paths cannot change the conclusion if these single-step scripts remain accepted. Neither test yields a finite nonsingleton example or a general dichotomy for arbitrary closed operators.
