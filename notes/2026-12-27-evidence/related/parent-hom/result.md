# Many ordinary inputs in the same class of every proper quotient

26 December 2026. Private work on #150 at 779e976. Finite untyped lambda
terms modulo beta, all closed unless indicated. A theory here is an
equivalence of closed terms extending beta and respecting both sides of
application. "Strict" means strictly larger than beta. It can be inconsistent.
A fibre of a theory R at z consists of all ordinary beta classes R-equivalent
to z. Classes on which an observer is tested always mean closed classes.

## 1. One map for every theory and every tail

Take C(u,v,x,t) = ⟨⟨u,v⟩,⟨x,t⟩⟩ with Church pairs. There is one closed J
such that for all ordinary u,v,x,t

    J C(u,u,x,t) = J t,                                                   (1)
    J C(u,v,x,t) = J C(a,b,y,s),   u ≠ v, a ≠ b
                  implies u = a, v = b, x = y, t = s.                    (2)

Use the actual list classifier C021 to identify C(u,u,x,t) with t for all
ordinary u,x,t. Read the list as directed deletion from left to right.
At most one successor exists modulo beta by pair projections. No termination
is claimed. At any specified w = C(u,v,x,t) with u ≠ v the predicate
"reaches w by finitely many deletions" is unchanged across each beta equality
and each list link, in both directions. Indeed w has no outgoing edge, and
any other endpoint with an outgoing edge must take that very edge on its way
to w, up to beta. Thus the exact kernel gives (2). This argument includes
malformed pairs, divergent components and tails which reproduce themselves.

For u ≠ v put Q_t(x) = J C(u,v,x,t). This is a closed injection, and for
every theory R identifying u,v **all** its outputs are R-equivalent to J t.
This works for every t with the same J, and Q_t is independent of R. The
listed equation used after passing to R is an actual beta equation with
two equal coordinates. No new links or enumeration of R are required.
For example a single fixed z = J I has a copy of the entire ordinary closed
quotient in its fibre for every strict R, by choosing any witness u,v to
strictness. There need not be a single copy working for all the theories.

## 2. Arbitrary choices among programs

Let A be any finite set of at least two distinct ordinary classes. Write
M for all closed H fixing at least two members of A, which may depend on H.
There is one closed T such that

    L(T x) = H(T y),   L,H in M    implies x = y.                        (3)

This is the ordinary Binder return §1 (dce106aa). Choose different fixed
members for the two observers. The alternative Common retraction §1 at
779e976 gives this statement through a family of projections.

Apply (1)-(2) before T. Set B t = T(J t). For each t and each strict R
the inputs

    X_x = B C(u,v,x,t),              u R v,   u ≠ v

belong to the image of B and to the fibre of B t. For arbitrary choices
L_x in M the results L_x(X_x) are pairwise distinct for distinct x, by
(3) and (2). In particular there is no finite menu of results covering
those inputs by any rule of choice. There is no effectiveness requirement
on the choices or a uniform bound on the menus. At every centre B t,
even if only one finite menu is tested in only one strict theory, there
is a single input in its fibre defeating all choices at once. In fact all
but finitely many of the standard distinct labels do so.

One may instead take B_i t = P_i(J₀(J t)) where P_i and J₀ are from Common
retraction §1 with F fixing A. Then F B_i = B_(i+1) and the conclusion
still holds after also choosing the integer i separately for each label,
with centre B_i t at time i. In this variant no observed X_x belongs to A.
This is a full family of histories. It does not assert that F fixes any
of its values.

## 3. What fails for representatives

* An application-preserving idempotent on ordinary closed inputs is identity
  on classes or constant. This is already a consequence of Binder return §2,
  which needs just congruence of the kernel. A homomorphism has that property.
  It includes the case of arbitrarily many leading abstractions.
* More generally a closed map P with a recoverable pair cannot take only
  finitely many different values on each fibre of any strict R. Here
  recoverability means that C ∘ P ∘ W has two different periodic classes
  for some closed C,W. A common positive power fixes both. Its image of each
  fibre is finite if that of P is finite, by compatibility of W. Apply §2
  with that power as both observations.
* In particular no P preserving each class of a strict consistent theory
  can choose from finitely many representatives per class. Each fibre
  would contain a periodic orbit by iteration through the nonempty finite
  image. Two fibres give the required pair. The same proof excludes even
  finite **eventual** menus per fibre. If for every X there is some
  n(X) ≥ 0 such that P^n(X) X belongs to its fibre's finite menu, this
  alone does not force periodicity when zero is allowed at menu members.
  For positive n(X) it does, by applying the condition repeatedly starting
  at each new hit. Use all multiples of the common period in §2. To convert
  a hit at time h to such a multiple, allow up to that period minus one
  extra steps on each member of the finite menu.
* For a theory with extra constants, any map x ↦ V(D x) of the ordinary
  inputs as in Quotient representatives §2 (dce106aa) with two periodic
  classes must have a theory conservative on ordinary inputs if it takes
  just finitely many values per theory class there. This includes any
  single-valued V on the theory quotient and any term D with the extra
  constants. The ordinary map must itself come from a closed term.

Nothing here excludes a conservative extension with extra constants,
or gives a finite menu on a strict theory from exhaustion of the beta-fixed
points. Even two fixed classes alone force (3) and the large fibres. The
remaining implication would have to use exhaustion.

## 4. Checks

From formal/ at 779e976, with Lean 4.33.1,
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < Fibres.lean
on the sibling private input. SHA-256
f9098c1fc63f6be957625a8b42e417631ce6c38b1b93621af2ce817d3a760a29.
PASS with propext, Classical.choice and Quot.sound. Theorems everywhere,
robust, noMenu use actual closed syntax, explicit Build and Interpret
enumeration, and Links.least and Links.realize. The first is unconditional.
The last two take Protects, precisely (3) for the supplied set of observers.
The probe support, histories, orbit applications and conclusion on the main
count are not formalized by this check.
