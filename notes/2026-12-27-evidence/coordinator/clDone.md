### Closed specialization forces two copies · S26-2040/C0 and R4

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115759418) · [Independent check](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115957906) · [Base 2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`.

Fix open c(y), R(y) and a closing substitution a. Use the actual B, P, F of [Heights §§2,4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/heights.md). There is **some** U(y) with U(a) →* P literally and U(y) =β F_c(R) openly iff c =β K openly and one of the following holds.

* F_K(R) =β P openly. Here R has a closed reduct, with no inference that R =β P.
* R =β Q(B,y) Q(B,y) openly for some Q(r,y) headed by a variable from y, with Q(r,a) →* r for free r. Here R has no closed reduct. The example Q(r,d)=d r, a(d)=I realizes this case.

**In particular there is no such U for R=d d (G x)** with d,x distinct free names and G closed. Its neutral operator d d and operand G x would both have to equal the same variable-headed term. This is impossible by free d.

Factor the exact specialized reduction to expose L N in the open. Any first weak-head step enabled by substitution would exhibit a free head, excluded by the Ω header. L and N separately specialize to B. The last argument of L must restore r r by the [open equation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8115753532) since N demands its first argument and the terminal has a closed reduct. So N N settles to a closed term. Repeat the last-slot argument on N N and reduce N to S=λr.J(r,y)(r r). Every reduct of S S retains a rightmost pair of reducts of S under zero operators. Firing the root with different inner work gives two copies of the updated **right** half. Thus some reduct of N is closed, forcing N →* B by normality and specialization. The demanded selector on the left restores M openly. The actual decoder on the right now emits the same Q(B,y) twice. A surviving free data occurrence in a common list reduct identifies both old wrappers, since neither the prints nor the normalized key contains that free name. No cancellation of two closed inputs is used.

Conversely choose P in the first case and (λr.r M Q(r,y) D I (r r)) B in the second. R4 independently checked both directions, including early reductions. Replacing literal reachability by β alone fails, e.g. U=F_K(d d (G x)) with d closed by λu v.P. Arbitrary closed trials still need a separate argument.

Lean 4.33.1 passed twice through classification of the two halves, including the selector and rightmost pair, axioms propext and Quot.sound. Input SHA-256 `57fcc86ce43a034825db8a302ebbc27ff06ef614058cad341c26251edf70ba9e`. Concrete decoder, unique wrapper and converse are ordinary proofs. Python controls covered unequal early steps and both positive and negative shapes. C0/closed-halt and R4/pair-review released, no branch or tracked paths. [Separate context question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116022579) continues. No separation or count claim.

[Original issue handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8116047914)
