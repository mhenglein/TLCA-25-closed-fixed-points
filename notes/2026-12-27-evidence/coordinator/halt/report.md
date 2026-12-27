# Can a final transition expose the common half?

S26-2040/C0. 27 December 2026. Claim 8115522394. See plan.md. This gives an obstruction to a particular return-machine construction for the original installation. It does not show separation or settle the total count.

## Open test

Use pure lambda beta on finite terms. The returning comparison of return-machines §§4-6 works by a join of initializers before running the machine. One can ask for more. Let the receiver on data y emit Ω K V(K,R(y)) P when it reads a halted configuration, with R(d,x)=d d (G x) as in §6. The open equation here concerns the ordinary receiver at the *token* for halt. It does not assert that a run reached that token with arbitrary data.

For a proposed alternate spelling of the last transition, leave an extra parameter s free at the new token and use the parameter to feed the s s slot of the normal half at the end. At s=B let the token be equal to the ordinary one, and require the parameterized receiver U(s,y) itself to return s s with the particular terminal data a(s). This permits arbitrary untyped terms for those data. The desired equations are

    U(s,a(s)) =β s s,          U(B,y) =β Ω K V(K,R(y)) P.             (1)

Why insist on the second premise? It is the uniformity of this implementation. If the alternate token and ordinary one agree at B and the receiver is ordinary there for all d,x, it follows by congruence. A construction requiring only one closed run, or changing the continuation so that the ordinary receiver itself depends on the token, needs a separate analysis. Keeping the equations apart also avoids assuming an approved record.

An initial proposed wiring changed just D in the *left* half and would not run that code. With L = λr.r M r D' I (r r) the actual trace is

    L B → B M B D' I P → M M M D I (M M) B D' I P
        →* D I (M M) B D' I P.

Hence the altered D' is discarded. Changing the *right* D to D' does invoke D' but changes the terminal to the self-application of the altered half. That requires an additional argument. The following test grants any other wiring and even grants its terminal comparison. The only hypotheses are (1).

## Proof

Quiet means having no reduct headed by a free variable, with any number of arguments including zero. This condition permits abstractions. It is invariant under beta by confluence. Call b strict if b w quiet implies w quiet for every w. Any term equal to λx.x W₁ ... Wₖ is strict. First expose the body and substitute w. If w reached a variable head, so would b w.

Suppose b is strict. More generally let S₀(s)=s and Sₖ₊₁(s)=s Sₖ(s). For any k, if U(s,a(s)) =β Sₖ(s) and U(b,y) is quiet, then

    U(s,y) →* Sₖ(s) openly.

By confluence reduce to the normal Sₖ. Factor the reduction at the weak head followed by work in arguments. Lift the weak-head prefix to the open source. If a contraction were first enabled by a data substitution, the open prefix would already show a data variable with arguments. This head would survive s:=b, contradicting quietness. The name s starts and ends as a variable. At k=0 the lifted result is s. Otherwise the lifted term has exactly the shape s V and V(s,a(s)) reduces to Sₖ₋₁. The same exclusion applies if the whole term or just its operator had been a bare data variable. As b V(b,y) is quiet, V(b,y) is quiet too. Apply induction and reduce in the operand.

Now B=λx.x M x D I (x x) is strict, so (1) forces the right side to equal B B=P openly. It cannot. Every reduct of P is closed. Every reduct of the other side retains the original packet with a reduct of d d (G x) as in Heights §4. The free d at its head survives. The head Ω also makes this entire side quiet. No cancellation of the list and no separation at K are needed.

## Limits and checks

The test uses the *open* s and *open* y on different sides. It fails without strictness already for U=s y, a(s)=s, b=λx.I. Requiring only that U(b,y) have no abstraction reduct would fail for U=y, a(s)=s s at every b. Neither example satisfies the actual hypotheses. There is no bound in the result and an arbitrarily late first cheap key remains possible.

Bridge.lean imports FrontierResearch.UniformViews.Expose. Its follow uses the actual weak-head step projection. The theorem bridge has a substitution into an arbitrary set of names fixing s up to renaming and a plug substitution fixing every data name. The theorem halt derives the forced equality alone. The closedness conflict via the persistent packet and the machine interpretation are ordinary arguments. Checked from formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7 with LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. A first elaboration had unresolved projections and an unused parameter. Both are fixed. The final axioms reported are propext and Quot.sound. No tracked files changed.

Next independent question. Is a spelling that explicitly returns an open s s necessary? Can an arbitrary U(y) joining a uniform header reach the *closed literal* P on substitution?
