# R4 independent review of parameter reflection, fibres and components

**PASS conditional on the specified exclusion and the corrected list invariant. Released to C0.** [Assigned question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8119837156). I read §§1–2 and recorded the provisional verdict before §§5–7. I take the exclusion as given. I did not assess the numerical installation, totality or the proof of that exclusion.

## Exact result

Work on Λ, all finite closed terms modulo pure β, including divergent and observationally indistinguishable classes. For all closed c,d,t,u and all m,n ≥ 0 in the same installation,

    Zₙ(c,t) =β Zₘ(d,u)  iff  n=m, c =β d and t =β u.

This is reflection of equality. It gives no algorithm recovering a tag from an arbitrary spelling. The driver has F_c(Zₙ₊₁(c,t)) =β Zₙ(c,t). Assume §4 excludes at each n ≥ a every periodic point of any row and every Zₘ(d,u) with m<n, at arbitrary keys and tags. Here a=0 ordinarily and a=1 with the extra link. In particular the linked proof cannot apply that exclusion to Z₀.

Every ordinary row is injective. For the rebuilt list with the single link, all rows except the class of K are injective. In row K put Jᵢ=Zᵢ(K,I). Exactly one fibre has size greater than one, namely F_K⁻¹({J₀})={J₀,J₁}. The entire component consists of the fixed J₀ and Jᵢ₊₁ mapping to Jᵢ for all i≥0. In each row, after removing cycles and the entire exceptional component where present, there are exactly countably infinitely many copies each of successor on ℕ and translation by one on ℤ. No price bound, supply of distinguished keys or positive delay is used in this implication.

## Positive levels and exact endpoints

The literal application A_c A_c uₙ t has two head steps to a lambda awaiting t, then the whole supply to Ω c V(c,Zₙ₊₁(c,t)) Sₙ. The fresh binders keep t intact in the old packet. Delivery Sₙ →* P gives the predecessor equation. For any equality of displayed states take these exposures on both sides. A reduct of an Ω spine retains the applications and reduces arguments independently. Confluence therefore equates the keys. By congruence replace equivalent c,d by one spelling before taking a fresh join. Different levels are excluded at the larger index, even when the smaller is zero. Congruence of literal insertion gives the reverse implication.

At the same positive level take a common reduct W and use WeakHead.factor to that exact syntax. If the tag has yet to be supplied, W=L t′ with t →* t′. The operator at the stop has a head path to an abstraction. Even after internal work it has an abstraction reduct, by confluence with that path and preservation of the outer lambda. This includes arbitrary work under its binders. After supply, W has a zero as outer operator because Ω with its first two arguments has no abstraction reduct. A mixed pair of stops is impossible. Comparing the final operands alone would be unsound. A tag can literally equal Sₙ. With both supplies pending, equality of final operands gives a common reduct of the tags.

After both supplies the very same W contains a common reduct p of the two lists. Open the list binder at fresh a. Under the corrected heights §4 rule the old wrapper survives once, including beneath pending supplies and inside a child applied to a tail. Its argument is a closed pair with separately reduced components. At that occurrence the other path either preserves its own old packet or yields a raw origin. Filling pending indices leaves this closed pair unchanged. Delivery and confluence exclude I and give equivalence to the delivered packet in the raw case. Ordinary second fields are fixed in some row. The exceptional fields J₀,J₁ have indices < n+1 since n≥1. Both alternatives contradict §4 at n+1. Hence the second component is a common reduct of the two next states. Its size is at most that of p, strictly below that of W. Opening and re-closing fresh names does not enlarge the closed component. Induct on the size of W, universally quantifying the level. This argument needs an actual subterm bound. A β equality followed by an uncontrolled new join would not give the induction.

## Kernel and the missing zero case

There is a shorter collision test that does not require classifying all approved fixed names. If F_c(x)=βF_c(y) with x≠βy, cancel the Ω spine, and inspect the old packet from each side of the common list endpoint. Old against old would give x=βy. Each therefore faces a print. Comparison of both components forces the printed key equivalent to c. Thus each ordinary candidate is fixed by F_c, by congruence from its own approved row. Two fixed candidates with equal images coincide. This proves ordinary injectivity, and the same proof works off K. Crucially this kernel step needs the key information of heights §4. The weaker Tags.Reading interface by itself omits the printed key.

In the special row the front/back computation gives V(K,J₀)=βV(K,J₁). The predecessor equation gives F_K(J₁)=βJ₀, hence F_K(J₀)=βJ₀. The positive exclusion separates J₁ from J₀. Each side of any distinct collision is now either fixed or equivalent to J₁. Two fixed sides coincide, as do two J₁ sides. In the mixed case the fixed side equals the common image J₀. This both forces and exhausts the double fibre, whether or not J₀ equals b(K) or P.

The blind falsifier was a match to the special back at level zero. Its index is exactly one, so direct exclusion at the child fails. Instead equality of level-zero states gives equal images of two level-one states. Neither is fixed. Reading both directions forces them equal, since only one nonfixed class can collide. Positive reflection then recovers the tags. This holds for every row. If a level-zero output were periodic with period r>0, its level-one predecessor x and F_c^r(x) would have equal images. Unless the output is J₀ its fibre is single, making x periodic. This contradicts the premise. Reflection identifies the exceptional tag as exactly [I] in row [K].

## Why this covers the whole nonperiodic part

J₀ has precisely the two listed preimages. Each positive Jᵢ is distinct from J₀ and has the unique preimage Jᵢ₊₁. The chain is closed in both directions. No other vertex can attach to it. On the complement each vertex has one outgoing edge and at most one incoming edge. A cycle already uses all its incoming edges. At any remaining vertex, following unique predecessors either ends at a source or continues indefinitely without repetition. Together with the forward orbit this exhausts its connected component, giving ℕ or ℤ respectively.

Infinitely many distinct Church numerals supply sources, since images are zeros and these normal abstractions cannot be β-equivalent to a zero. Distinct sources cannot share a component. For two-sided components use inequivalent closed tags in one row, omitting [I] at [K] in the linked version. Each Z₀ has arbitrarily many predecessors, is nonperiodic and is outside the exceptional chain by reflection. If two forward orbits meet, cancel the smaller power by injectivity there. A positive remaining difference k identifies one level-zero point with the other's unique level-k predecessor, contrary to exclusion. Difference zero recovers equal tags. Thus distinct such tags index distinct components. Even omitting [I], the whole closed quotient can index these components by using tags [I,t] = λh.h I t, which reflect t and cannot equal I. Countability of finite closed syntax gives both upper bounds. The tagged terms witness the lower bounds. Exhaustion comes from the component argument for arbitrary vertices.

## Evidence and boundaries

One review cycle, one successful Lean run, deterministic Python 3.12.5, no seed. Verified HEAD and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. All ten input hashes passed before and after the checks. The first-verdict.md SHA-256 is db41d6a746455d275c600e5ac8e45ddae97a619c07e27cd111c764bc13665940. All 12675 supplied bytes of Diagonal.lean (e73eb7d4e3fdd34d2d31dfe9d259549216bfbf3f094eca8453486548146f7c2a) prefix Replay.lean (8de092752e4381580a6fddae4a4363f2bb97bf23469bd681b1c21b2282212c50). Inputs and local outputs are inventoried in inputs.sha256 and outputs.sha256.

* Lean 4.33.1 PASS via the slot, from formal with LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. Replay.log records the signatures. Ordinary.Tags.reflectPositive uses Ready, Good and Headed, including the exact Reading alternative and Good.after only for indices >1. Headed requires the literal pre-tag application and weak-head path. Ordinary.Stage.before uses the specified exposures and deliveries. The supplied proof is conditional on Stage and Table inputs. The appended TagReview.pairOnly checks the collision argument from Prints, congruence and the image of the exceptional input. TagReview.reflectZero uses Prints, level-one nonfixedness and positive reflection with Stage.before. Prints is the one-sided collision implication proved above and is used in both directions. pairOnly has no axioms, before uses propext and Quot.sound, reflectPositive and reflectZero use propext, Classical.choice and Quot.sound. The list instantiation and full component classification remain ordinary arguments.
* Supplied controls PASS on 2366 bounded stack endpoints, 30 unfinished mock-list checks and 160 drivers. The driver uses an open decoder symbol. Independent adverse.py (249c2b94ea41061482604837e1e96eed701cd25f1afe8e0b7c36a5fb63532e2a) uses named substitutions with capture checks and opaque closed program symbols, testing six pre-supply cases, work inside both driver copies and below the tag binder, and identical last operands at mixed stops. A finite logical control admits two distinct nonfixed colliding inputs when two exceptional candidates are allowed. This isolates the single-link hypothesis without claiming another installed example. Neither finite check establishes unbounded exclusion.

Replay from the pinned project using the compiled library.

    T=swarm
    D=$T/C0/no-delay-tags
    W=$T/C0/no-delay
    git rev-parse HEAD origin/main HEAD:formal
    shasum -a 256 -c "$D/inputs.sha256"
    python3.12 -B "$W/controls.py"
    python3.12 -B "$D/adverse.py"
    python3.12 -B "$T/lean-slot.py" < "$D/Replay.lean"
    (cd "$D" && shasum -a 256 -c outputs.sha256)

The earlier delayed return argument gave a sequence under a price envelope. Here, conditional on §4, the parameter reflects the whole quotient and the kernel classifies all nonperiodic components without that envelope. It does not import the previous bounded-price family conclusion. No gap found in the assigned implication. The next unresolved question is whether the forced fixed J₀ differs from b(K) or P. A proposed separation must survive the special back matching J₁ at the equal child index. This review gives no fixed-count conclusion for Q001. No repository edits, builds, publication or retained ownership.
