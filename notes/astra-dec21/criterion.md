# Single variable occurrences suffice for the exact open mask criterion

22 December 2026. Pure finite untyped lambda beta, no eta. This extends the [original Ω check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7931322940). See the [Lean check of the leaf criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7932135516) and the [verification record](mask-checks.md). The terms F, v, M and N are closed unless a free letter is shown. Reduction includes all steps under binders, capture-avoiding. A spine with head x means x A1 ... An at the root, n>=0, with no preceding lambda. A zero is a term with no abstraction reduct.

## Result

An open term m with only the free name x passes if it reduces to an x-spine or to a term with no free x. These two alternatives are disjoint by confluence. Passing depends only on the open beta class, since both outcomes persist under further reduction.

A mask of N replaces finitely many disjoint subterms by arbitrary x-headed spines in the corresponding binder scopes. It may include the whole term. At a local variable inside a binder, x always means the same globally fresh free name. Let Forcing(N) mean all masks pass. Let SF(M) mean every reduct of M reduces further to a forcing term, as in sfgen.lean.

These conditions are equivalent.

1. For all F and v with F v =beta M, F x passes.
2. The preceding condition with only v=I.
3. SF(M).
4. Forcing(N) for **every** reduct N of M.
5. For every such N, the result of replacing any **one** subtree by bare x passes.
6. For every such N, the result of replacing any **one occurrence of a variable** by bare x passes.

Point 6 changes a single occurrence, keeping the binder and all other occurrences intact. Necessity includes positions which are not closed subterms. The witnessing operator for failure can be taken from a single variable occurrence b under its original binders by changing it to x b and abstracting x. It hits M at I.

For each individual spelling N, Forcing(N), the single-subtree condition at N and the single-variable condition at N are equivalent, even if N is not recurrent. One may not replace “every reduct” by “only M” in the general statement. See examples.md.

## Proof of 1-4

For 3 implies 1, use the exact proof of classify in sfgen.lean. Join F v to M, continue on the M side to a forcing N, and project through the marked v. The resulting reduct of F x is a mask of N. The Mask.pullRed lemma allows the changed free spine to absorb local operands if v supplied a binder.

The proposed common-I argument for 2 implies 4 works. Given a mask m of a reduct N, build p by using x U at each selected position where U is the **original local subtree** in N. Use the hidden nodes of the mask presentation, without recursing inside their arbitrary replacement spines. All original binder dependencies of U are preserved. Then p[I/x] reduces to N by the displayed identity redexes. This can be done simultaneously even when U is open at the position.

In the notation of BohmView.lean there are both Mask x m p and Mask x p m. At a changed position either side is already x-headed. Elsewhere the constructors agree. If p reduces to a root x-spine, pull that reduction to m using the first relation. A mask of an x-spine is an x-spine. If p reduces to an x-free term, **push** that reduction into m with the second relation (Recurrence.push). A surviving hide on the p side would itself contain x, so the resulting terms agree literally. The push step is valid under arbitrary binders since a hidden x-spine never supplies a binder, internal steps leave it headed by x, and an exterior substitution preserves both the bound names and the head x. No separate substitution into the original subtree outside its scope is used.

Take F=λx.p. By 2, F x passes. Confluence makes p pass, so m passes as just proved. The other directions are immediate. The same mutual-mask observation equates passing for an arbitrary collection of x-spines with passing for bare x at precisely those positions.

## Many sites reduce to one

Use induction on the number of disjoint bare replacements. Zero replacements pass. For at least two, colour one nonempty part with x and the rest with y, obtaining C(x,y). The two terms where one part is restored to the original local subterms pass by induction. Restoring x yields a term u(y) with Mask x C u. Restoring y yields v(x) with Mask y C v. The use of these relations avoids trying to substitute one closed filler for different open pieces.

If either term reaches its free head, pull that path back. The two-colour term reaches a head x or y. Identifying the colours finishes. Otherwise they both erase their free name. Project both paths into C, join the two open reducts and push the projected relations onward. The result R is simultaneously a mask by x of a closed term and a mask by y of a closed term. Thus a surviving free x would have to be inside an argument of a y-spine and conversely. The outermost such head cannot exist. Equivalently, Recurrence.fillUnique says all substitutions at these two names give the same syntax, so the identified term is closed. This is the two-axes reasoning of route-c-visible.md, without an ignored-operand convention.

## One subtree reduces to one variable leaf

For the selected subtree U, follow the operator at each application and enter the body at each lambda. At its leftmost variable occurrence put the fresh x. The resulting U' reduces to

    λa1 ... ak. x B1 ... Bj                                             (*)

where k,j may be zero and the B's may use local binders. Indeed a changed leaf is x, a lambda increases k, and an application either appends an operand at k=0 or consumes the first binder. Substitution for a local binder cannot change the free head x.

If the mask with just this leaf changed passes, it still passes on advancing U' to (*). Root-head success then transfers to the whole-subtree mask by ordinary projection. For erasure, strengthen the relation. At a hidden pair require an x-spine on the left and a term of form (*) on the right. Elsewhere use matching variables, applications and binders. The right side at a hidden pair stays of form (*) under internal reduction and capture-avoiding substitution for local names. If a hidden operator on the right consumes a further operand, the result still has form (*), now with one fewer leading binder. On the left enlarge the spine to include the application. Other exterior redexes project by simultaneous substitution in the two histories. Thus every reduction on the right lifts to the left. When the right result is x-free there can be no hidden pair, proving erasure on the left. This proves 6 implies 5. The extra leading binders are handled explicitly.

## Pointwise constancy

The open erasure alternative implies constancy on closed inputs. The converse for a particular operator cannot be silently assumed. For example take the list J in A123, printing links from every closed term to I. The closed program λx.J[x] is pointwise constant by the kernel theorem. Its old payload persists at cofinal finished forms with x free, so it has no x-free reduct. Its head is a binder. This example separates the two notions for a program. It does not purport to separate two universal properties of a target.

There is an exact simultaneous closed-value version for any M. Require, for every reduct N and every finite disjoint list of positions, that if their joint bare mask does not reach an x-head, **every** replacement of the indicated pieces by local terms in the same binder scopes yields a term beta-equal to M. This is equivalent to saying every hit F v=M either exposes the input openly or F is pointwise constant at M.

Indeed to test replacements U_i -> V_i use the single expression at those positions x U_i V_i. It has the same head test as the bare mask. The two closed projections K and K I recover the two splicings, even under the local binders. In reverse, pull the path from F v to a common reduct N with M. The resulting mask is a reduct of F x. If there is no x-head, the corresponding bare mask also has none. For any closed a, filling x by a in its spines is precisely one allowed local replacement, proving F a=M. This argument is ordinary. I make no general identification of this closed-value criterion with SF without another hypothesis.

**Recurrent targets.** Call M recurrent when every reduct returns to M. In this case it suffices to test the variable leaves of M alone. Moreover the pointwise and open universal properties are then equivalent. Let H be Omega applied to a closed normal tag containing more syntax nodes than M. It stutters and cannot supply a binder. If F H=M, a join followed by recurrence gives F H ->* M. Every surviving copy of H is too large for M. Projection thus gives F x ->* M openly. This applies in particular to a pointwise constant F at M. Therefore failure of any leaf test supplies the explicit operator above with **two different closed outputs at I and H**. The hypothesis also works when M merely has a recurrent representative, by moving to that representative first.

More generally, it suffices that there is a closed zero Z such that every reduct of M has a further reduct containing no reduct of Z as a subtree. Project a join of F Z with M to that further stage, where no mark can survive. For a lambda-I representative one may take Z=Omega K, since K has an unused binder. In a lambda-I target all passing leaf tests must actually expose the head. Wrapping the occurrence b as x b preserves all old binder uses, so free x survives by lambda-I preservation. This last assertion concerns the wrapped term and passes back to the bare test by mutual masks.

## Scope of verification

The [Lean check of the leaf criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7932135516) proves the equivalences 1-6 in the exact syntax and definitions of sfgen.lean, the single-spelling equivalence, the recurrent simplification and the closed-value equivalence for recurrent M. The final claims about lambda-I, the general simultaneous closed-value criterion, and the algorithmic and routing results are ordinary arguments. The one-variable position may be open, and the classifier still concerns open erasure, not the mere statement that two closed outputs agree. Failure says an offending program exists. It says nothing about whether that program has finitely many fixed classes. See left.md for a separate count result.
