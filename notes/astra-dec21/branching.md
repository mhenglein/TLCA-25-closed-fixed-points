# One operator with arbitrary finite pasts at F² Omega and no infinite past there

Supplement to onto.md. This version simultaneously exhibits a much stronger failure of the Omega test and the sparse bounds on all the other roots, including the actual mixed changes. The construction below fixes a single operator at the start.

Keep all definitions of §§2-3, h_i=2i+2, and all charges. Use these four kinds of rows in the self-referential text.

* Index 0 is ordinary, x_0=Omega.
* At i=3j+1 take the ordinary x_i=W_i.
* At i=3j+2 take the ordinary x_i from a total enumeration of all written closed terms.
* At i=3j+3 take the **special** A_i=F[Omega], B_i*=F^h_i[W_i].

Ordinary means A_i=F^(h_i-1)[x_i] as before. No location has two chain instructions. Call instructions for (571) are unchanged, computed for this F. No A_i colour or specific exponent for it was used in the separation proof, and every A_i still belongs to im F. In particular all the following hold together.

1. F has divergent weak head, width one, a singleton fibre over F Omega on all inputs, and hence (736) and (735). It is onto on the common-time quotient by the ordinary enumeration. All closed S values collapse to U. The actual call changes of §4 have the same two open axes. There are infinitely many fixed classes at i=3j+1 and the closed injection X of §3. There is no closed inverse or finite menu even with unbounded delays.
2. D0 is forward invariant and F is injective there, by the same graph proof. Omega and every clean zero are roots. All other roots have orbits disjoint from the Omega orbit, including every mixed change whose two inputs do not map to U. Such mixed changes have an outer list operand, unlike Omega.
3. For every root other than Omega, §§4-5, including the delay formula using *ordinary* rows and the finite past bound, apply verbatim. Indeed a special dash at remaining distance d+1 would imply F^(d+2) Omega=t, impossible for a target t on that orbit. The same excludes a special A at the first nonsingleton fibre. Consequently the least delay is unbounded on clean zeros and on actual mixed changes. In particular there is no bound even for a single prescribed pair of distinguishable labels as the clean testing operator varies through suitable tests: one may include searches excluding any finite list of already used mixed values, by the explanation below.
4. For every n>0 there is a closed zero w with

       F^2 Omega = F^(2+n) w.

   Indeed take a special row with h_i>=n+1. Both F^2 Omega and F^(h_i+1) W_i are F B_i*, so take w=F^(h_i-1-n) W_i. No earlier r works for any n>0, since Omega is outside im F and has singleton fibre for its image. Consequently the same stage r=2 works simultaneously for *all* finite excesses although no coherent history exists, as shown next.

## Why there is no infinite past, despite item 4

Every B_j* with F B_j* in D0 has finite total past. Here we verify the needed extension of §5 explicitly, since B_j* is not itself in D0.

Take t=B_j* and p=h_j. It is not periodic, since its next step enters forward-invariant D0. Each defined b_i with F^b_i W_i=t is unique. We have b_j=p and for each other i with b_i defined, b_i>h_i by separation. No special dash in a child walk leading to this t is possible, since its image F^2 Omega belongs to D0, and a call dash is similarly impossible.

For a proposed missing level C=p+l, l>=1, use as low paths all R_(i,u) with b_i defined and b_i<C, u<=h_i, including the whole j chain. Their remaining distances are b_i-u>=0. A high path has arbitrary origin and written length q with q+d>=C at the same remaining distance d. A long past gives the low/high comparison using R_(j,p) at d=0. Minimize total budget plus u as in §5. At u=0 every W_i is outside im F. On peeling, the old left child is strictly subterminal. Every dash i gives b_i=h_i+d+1, so it cannot be j. All dashes are ordinary. The forward walk and charging argument of §5 applies word for word. Hence all levels p+1,...,p+n are occupied if t has a past of length p+n. They use distinct indices other than j with h_i<=p+n-1. Thus n<=p-1, and all defined b_i other than b_j are at most 2p-1. Every ancestor of t is a protected R since D0 cannot enter its complement. Only the j chain and finitely many i with h_i<=2p-2 occur, proving finiteness of the entire past. No statement about a B_j* fixed by F is being made.

Now suppose there is an infinite past of F^r Omega for some r>=0. While remaining inside D0 it must go back along the unique D0 predecessors through the forward orbit of Omega. Omega has no predecessor. Therefore it must pass through some w outside D0 whose F image lies in D0. By separation and forward motion on the protected chains this is necessarily a terminal B_j*. Its entire past is finite and it is nonperiodic by the preceding argument. This is impossible. The same argument applies after changing representatives in the quotient orbit, since advancing any representative far enough yields some forward iterate of Omega. In particular a computable sequence of witnesses for all finite lengths at one point does not give a single infinite past, even noncomputably.

## Fixed operands, varying clean tests

Fix arbitrary closed u,v. To make many different P(T u,T v) while retaining the clean-operator tests of §4, first construct a sequence of clean operators T_j by a joint first-event search. Include the usual single-operator tests independently at each j, in particular exclude F(T_j w)=U for any w by reply K Y. Also test F(T_i u)=F(T_j u) and F(T_i u)=F(T_j v) for all i different from j. Reply K U at i, K Y at j on such an inter-index hit, which is impossible since U and Y are distinct fixed points. Within a single index u may equal v and no inequality is imposed. The weight of the component of alpha(T_i u) gives at least 1 for the i-th mixed term and zero for all the others. They are distinct roots off the Omega orbit. Thus even when u,v are fixed once and for all, only finitely many of the mixed terms admit any prescribed one-step delay bound. Other compatible first-event exclusions from [mixed.md](mixed.md) can be run on this same sequence. This proof uses neither distinguishability nor inequality of u and v.
