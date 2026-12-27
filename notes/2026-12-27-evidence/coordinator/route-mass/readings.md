# A quantitative test that permits nested labels

C0, S26-2040. 27 December 2026, #149/8112250040. See statement.md for all quantifiers. This is an ordinary proof. The list certifies a simultaneous statement for all routes. It can start beyond any specified finite open reduction and makes no choice depending on a probability law.

## 1. Two operations on marked calls

Use R(a,b)=P(a) P(b) with the Q of the question. Here b in R(a,b) denotes a term. Elsewhere b is the integer number of histories. The root contraction gives K(a,b) U(b), where K(a,b)=P(b) D Q a →* D D Q b (D D) Q a →* G. Both proper copies of the labels can reduce independently. Outside them the two halves are normal. In one history the current marks are disjoint, closed except perhaps for global free names in the labels. They cannot acquire bound variables from outside.

Recall the age calculation of root-cover §4 and the replay in the preceding power test. At the end of a path from a marked R, replace every surviving mark of age j by G^(h−j) w for a fresh w, with h at least every age on the path. The result is convertible to G^h w. A renewal costs one application of K, proper steps disappear, and exterior steps commute with the replacements. Age h itself means the variable w. Conversely an open reduction on this cut can be followed from the actual endpoint. Open marks forward h−j times, completing each K to G without changing the new call. Replay the chosen open steps with the different current calls in the w sites. Give the occurrences separate names first. Identifying variables neither creates redexes nor changes the syntax tree. Lift the reduction, then insert the separate fillings. This yields exactly the open endpoint with a current R at each w position. The rule covers no survivors as well.

Every G^k z, k≥0, is a zero. This starts with the variable. In a substitution of zeros no beta redex can cross the boundary, since a substituted term cannot supply a lambda. A reduction projects to an open reduction with possibly independently reduced copies at the surviving sites. If the exterior itself becomes a bare name, the replacement there is still a zero. Apply this to G z inductively. Likewise every R(a,b), even with open labels, is a zero. Otherwise cut at any abstraction reduct with a fresh name. The abstraction persists since the marks are applications. This contradicts zero at the corresponding power by confluence.

## 2. Simultaneous suppression inside the labels

Here is the key finite fact. Start with any finite list of terms W_i, each a reduct of some R(a_i,b_i) whose labels may contain the input z. Repetitions are permitted. There are further reducts W'_i such that **any route hits free z in at most one entry**.

Choose one h above all ages on all paths. Cut the calls as in §1. All the cuts are convertible to G^h w, with w fresh. Join them all to one actual reduct J of G^h w, in particular with no free z. This uses finite confluence, not equality of labels. Put back the current calls separately in each list entry. All trees now share exactly the exterior J. Any occurrence of the designated z must lie inside a filling at w. A route can visit only one such aperture, at the same place in all entries.

In entry i, numbered from zero, at every such aperture unroll the call forward another 2i times, finishing each K to the literal G. Inside the resulting right-nested applications G^(2i) R the only z's are inside a label of the final R. To get there the suffix must begin with 2i consecutive right choices. If it goes into any of the G's, G is closed. At R the first two choices cannot both be right, since the right half P has the argument x x on its right after skipping its binder. This rules out hitting z in any two entries. The proof works also if there are no apertures or in an earlier entry there are no labels containing z.

One cannot reason just by taking many right moves. A point mass at the all-right word need never decrease on the right cylinders. The exclusion of two more right moves is essential.

## 3. Align the b readings

Cut history i at the chosen common reduct by G^(n−j) z at all marks of that history. Each reading is convertible to G^n z. For this paragraph n≥p. Consider the outermost marks of the **union** of histories. At each of these sites there is a unique owner. Two marks at the same root would give a common reduct of their original labels. Any nested mark must be in a label since it is a proper redex. Use one fresh placeholder at each outermost site, obtaining the same open exterior H for all readings.

At a site of owner i, reading i contains G^(n−j) z. In any other reading it contains R(a,b) with possibly edited labels. This is a statement of literal shape, not an assertion that the edited call stays beta-equivalent to a particular fixed point. All these fillings are zeros by §1. The exterior has no free z. An edited label can contain z even when the unedited call could not.

Join each reading to the prescribed E, possibly at different reducts. Project these reductions to H. By confluence the resulting exteriors can be brought to one identical open exterior H'. Replay on all b sides with their own fillings. There is no z in H'. Every surviving placeholder site in H' now has exactly one reading with a reduct of G^(n−j) z and b−1 readings with reducts of calls of §2. Copies can have different residues and can be treated separately. The owner and j are recorded in the placeholder name. Identical ordinary subterms from other origins are irrelevant.

## 4. Induction on d

For d=0 repeat E exactly l times. For d>0 set N=b^(d−1) l. Take the b aligned reducts of §3. Each contributes N new entries. Work independently at every surviving placeholder position in H'.

* In its owner reading, by induction make N further choices with at most l+d−1 successes per suffix. This is applicable because n−j≥(d−1)p.
* Across all the other readings at that site use §2 on the (b−1)N entries, repeating each starting residue N times. Thus at most one additional entry succeeds. If the original union was disjoint, these nonowner entries are closed, so none can succeed. In that case carry the sharper induction bound l at every level.

Match the N chosen residues in any order at the different sites of each reading. Independent reduction at disjoint positions realizes all bN actual reducts of E. Every route follows H' identically through its binders and applications up to a first variable. Either it misses the placeholders and cannot succeed, or it enters one specified site with the same unspent suffix. Its success count is bounded as claimed. This includes a bare placeholder at the root and an empty collection of sites.

Average a fixed route law over the list. At least one reduct has probability at most (l+d)/(l b^d). Let l increase without bound to obtain the infimum assertion. For a finite family of k routes covering every reduct, use the uniform distribution to conclude k≥b^d. Finitely additive cylinder weights suffice. With no fixed prescribed law one may take the supremum of these infima over laws and over starting expressions. The bound is uniform. In the case with nesting this proof does not claim existence of a single reduct attaining the limiting infimum.

Taking just b=2, any collision of inequivalent labels supplies a finite p independent of n. Thus the subexponential hypothesis of the statement rules out every such collision. The fixedness computation is in §1. There are countably many closed terms and infinitely many classes of normal ones. This counts all fixed classes in the successful case and does not infer a finite count from failure.

## 5. Relation to the earlier bounds and two controls

The earlier §6 of background-calls gives a probability inequality on literal powers by using disjoint normal-tag histories to construct one big open template. It explicitly does not conclude an injection on arbitrary inputs. Here opening a call may alter labels of surrounding calls. §2 deals with exactly this failure of the two literal readings. §3 also lets the adversary first choose any presentation and prefix, just once for all routes. The finite list then does not depend on the probability law.

The cone condition differs even in the zero case. Let K(z) be any open expression whose every reduct ends on the rightmost path at z, e.g. D D Z z with D = λr u v.r r u v and Z any closed term as in the other controls. Put G=λx.(λu.K(x)) I with u fresh. In its literal G^n z each level can be left as G t or reduced once to (λu.K(t)) I. To reach the inner expression from the first requires R and from the second requires L. For K(t)=D D Z t there is just one t, reached in the second case by LR. Choosing these levels from the outside inward gives 2^n disjoint requirements (the words R and LR are prefix free). Thus even the best literal uniform probability is at most 2^(-n). Yet reduce away the added redexes first and the open K^n(z) has success probability one on every further reduct at the all-right route. The driver grammar gives that fact directly. The new test gives an injection using the actual U of the unshortened G. This is a comparison of hypotheses, not a claim that infinitude of the example was hard to show by other methods.

The zero premise matters for the step from two axes alone. Let V=I, G=λx a.x a, M(x,y)=λa.x(y a). Then M(x,V)=β G x=M(V,x) openly and G V=β V. But every G^n z for n≥1 reduces to λa.z a, with probability 1 for an all-left route. The inactive I can consume the argument in the other reading. This only refutes replacing the zero-based alignment by the abstract two-axis identity. It is not a collision at U. In fact the cofinal absence test of the preceding result forbids one here.

## 6. What remains

Even when a positive open power never loses its argument, route probability can be extremely small. The result does not produce a successful route for every nonunique operator, or cover lambda-valued operators in general. It does give a necessary quantitative restriction on every cone in the stated zero case, from a single collision, without finiteness of the total fixed set.
