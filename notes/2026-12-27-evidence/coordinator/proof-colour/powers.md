# When one open iterate has an extra parameter on every call

27 December 2026. C0 local ordinary proof for #149. See statement.md for the precise tests. All terms are finite. Work modulo alpha and beta only. The first test allows arbitrary closed terms as extra arguments, including programs capable of printing any of the test calls. It does not impose a grammar on the fixed points. The second test concerns cofinal absence, not mere absence on one display.

## 1. Calls that unfold without reading their labels

Use D, Q, P and U from the question. One can guard each application in the syntax of G with a fresh variable i by recursively writing M N as i M' N', then abstract i to get a normal Q with Q I →* G. Put

    R(a,b) = P(a) P(b)
    K(a,b) = P(b) D Q a.

The two labels can differ. The following are forward reductions at arbitrary labels, including open labels.

    R(a,b) → K(a,b) U(b)
    K(a,b) → D D Q b (D D) Q a →* Q I →* G.

Consequently G fixes each U(s). Each proper redex of R is inside a label. A mark placed on R stays around that call on an internal step, is copied or erased outside, and goes to just the new U(b) on the first step displayed. Its age goes up by one in that last case. With labels free only in the globally fresh parameters, substitutions by outside binders cannot alter the mark. Starting with U(s), both labels at every mark are reducts of s. Marks in a single history are disjoint.

Suppose two inequivalent closed labels s,t give equal fixed classes. Take two paths to an actual common reduct and follow both markings, S from s and T from t, further along any common continuation. They cannot coincide at a root. Proper nesting can take place inside a label. Every step is interpreted on the actual finite tree.

## 2. Cutting and putting back

Here is the detail needed for both tests. Start a path at an expression C with disjoint marked calls of age zero in specified places. The calls are closed apart from any common fresh parameters. At an endpoint E of this path cut each mark of age j to G^(n-j) z, with z fresh and n strictly larger than all ages along the path. Write E_n for the result. Then

    E_n =β C[all initial marks := G^n z].                         (1)

At reproduction the age changes by one and the K computation supplies precisely one G. An internal step disappears under the cut. An outside step commutes with the replacements by substitution. This is the age calculation of root-cover §4. In particular with C an initial U, a disappearance of every mark would give an open power losing z, by Church-Rosser. We assume from now on that no such power exists.

If E_n →* J, there is a continuation of E giving J with a possibly different surviving call in each free z position. Indeed, open each mark j by n-j forward unfoldings, reducing K to the actual G before proceeding, leaving intact the final marked successor. The resulting tree is E_n filled at the separate z occurrences by the actual successors. Replay the open reduction. One can name the occurrences separately in E_n and lift the reduction through the identification of names. Identifying variables creates no redex. The resulting J has just those names at free z sites, possibly copied or erased. This gives a genuine continuation. It leaves no extra marks and it works even for unequal pairs and unequal fillings. In particular every other marking at E can be carried through it. It is not necessary to choose the same suffix of a label at several sites.

## 3. The grammar

Use forms as in the statement. In addition use forms with **slots** allowed to mention a single global variable y. Slots are the arbitrary c's in the full application (A c) B. They have no other free names, including no names bound outside the slot. Allow special leaves in place of selected variables when explicitly stated. Variables, applications and binders outside slots are the visible part.

With no special leaves, forms are closed under substitution of forms for visible free variables other than the allowed slot parameter and under reduction. For substitution use freshness of binders. For reduction, a proper step may act inside a slot, leaving its free-name restriction intact. A full application can contract its prefix only when its visible operator is a double lambda with vacant outer binder. This gives the last production (λx.A) B. That production may contract by substitution. A double lambda keeps the unused binder. Those are all possibilities including steps under binders. In particular all positive multiples of m at a free input have representatives which are forms with closed slots.

Two elementary parsing facts will be used. Here special leaves may be literal calls R(a,b), of any labels possibly mentioning y. They are never lambdas, never variables and never naked applications x x.

* In a form with such leaves, any literal R at any depth is inside a slot, inside a special leaf (including the leaf itself), or impossible. A full application has an application on the left. Its prefix cannot be R because a lambda at a visible operator must have two leading binders, whereas P has one. At a last-production root, R would require the visible lambda body to be x D Q a (x x). This body is neither a special leaf nor a variable nor an abstraction. As an application it would need the visible final argument x x, which is not a form even with these leaves. Proper positions follow by descent, including under the lambda of the last production. This also covers a call spanning a graft boundary.
* Suppose a tree has two presentations. On the first it is an ordinary form with closed slots. On the second it is a form with special leaves R, with y allowed only in those leaves and the slots. Then the tree has no free y. The visible parses must agree from the root, using application-left versus lambda-left to distinguish full from last production. A special leaf cannot be an ordinary form by the preceding argument with no leaves, applied at the root. At corresponding slots the first presentation is closed. Descent through binders uses fresh names different from y. There is no need to test the inside of a slot for other possible parses.

## 4. Use the two histories in order

Take a common reduct as in §1. Cut the S history all the way from U(s) to that reduct, with n a sufficiently large multiple of m. By (1), confluence and §3, its open cut reduces to a form A(z) with closed slots. Put the calls back as in §2. We have reached an actual common continuation

    A[each visible z := its own surviving S call].

Each T mark is inside a closed slot or strictly inside an S label, by §3 and noncoincidence. The T marks in the former case need have no relationship to s. The slots really can contain arbitrary computation.

Cut the T history from U(t) to this new endpoint with another sufficiently large multiple N of m and a different fresh variable y. The result W is convertible to G^N y. Its shape is still a form with no visible free y, with y allowed in the slots and in the labels of its S leaves. Each replacement was wholly within one of these regions. The S leaves still have free names at most y. Reset their ages to zero.

Join W to a closed-slot form representing G^N y at y, obtaining W →* B. The tree B is an ordinary form with closed slots and with no possible free name other than y. One cannot assume that the presentation of W by special leaves has been respected on this path. Instead carry the S marks along the path and cut them again at B, with a large multiple r of m, on the history **starting at W**. This gives

    B_r =β W[initial S leaves := G^r z].

The right side is convertible to a form whose slots may contain y but whose visible part has no free y. Use a copy of the representative for the open power at z in each leaf. Confluence and §3 give B_r →* J, retaining those restrictions. The slots of J have no z. Apply §2 to B_r →* J. A genuine continuation of B now has the shape J with each free z filled by its actual successor S call. All these calls are closed apart from y. The continuation is also a reduct of the ordinary form B with closed slots. By the second parsing fact it has no free y, giving a representative of G^N y without y. Confluence makes this a loss of y in an actual reduct of the open power. Contradiction.

Resetting at W is important. It permits the former S labels to change by the T cut and permits completely unrestricted reduction in all proper subterms, including unused argument positions. We never infer equality of two edited labels or assume injectivity of G.

## 5. The cofinal test

For the second test, cut S from the original common reduct with n among the permitted exponents, larger than all ages. Join to a reduct of the indicated power, then take a further reduct lacking every indicated open pattern. Put back the successors via §2. A T mark must be strictly inside an S mark. Indeed if it contained any S marks properly, they could lie only in its labels by normality of the rest, so the open expression before putting back already contained the forbidden open pattern. A mark disjoint from all S marks would have been a closed instance even before filling.

There can now be no S mark inside any T mark, and this absence is preserved on every continuation. A T region is closed. On an outside step it can only be moved, copied or erased with its contents. An internal step cannot acquire an S mark from outside. A T successor comes entirely from its own region. A reproducing S which properly contains a T uses its right half to make the new whole S. It cannot place the fresh S root inside a retained T, since those T descendants come only from the old labels. This also explains why the statement is about marked roots and not occurrences of their syntax from other sources.

Apply the same cut and put-back argument with T to this later endpoint. It forces every S mark inside a T mark, impossible since S is still nonempty. For the weaker test with the two specified normal tags all proper subterms of both calls are normal. Neither nesting nor a crossing of the boundary is possible, so the first cut suffices.

## 6. Count and scope

If some positive power loses its argument at an open variable, every fixed point equals the closed value of that power by substitution. There is always a fixed point by §1. Otherwise each applicable test gives distinct classes for all distinct permitted inputs. With the full hypotheses the closed expression λs.U(s) acts on the entire quotient, which is countably infinite by syntax and distinct closed normal forms. The weaker test on normal tags gives that count if the chosen family is infinite. These implications are independent of whether solutions are distinguished by observations.

The unrestricted implication would require that arbitrary nonunique G admit such a test or a different separation. Even one nonconstant singleton in the sense of an operator with no constant open power and one fixed class must fail both tests. An extra parameter on a call can always be introduced when changing the operator. This does not guarantee that the original operator has any such power.
