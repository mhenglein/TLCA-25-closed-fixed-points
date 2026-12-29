# Two limits of the first-field calculation

29 December 2026 · [Proof](split.md) · [Review](../../reviews/moves28/split.md)

## Diagonal and split reductions

Take p(x) = R and q(x) = x, with S = R and t = s. The open test holds. The split term is R y. It cannot equal R x for distinct free x,y since their three-argument variable heads differ. Thus the split reduction must record the source of each free occurrence. In particular the word and list positions cannot simply be declared to depend only on x or only on y. The two reductions in [the proof](split.md) have exactly the stated diagonal relation.

## The projection can discard the entire label

Fix any t. Let q(x) = λk.k (x K) t. Then q(x) K →* x K openly and q(A(s)) =β A(t) for every s. Take I and Ω as s and t. They are distinct since I is a normal abstraction and Ω cannot reduce to an abstraction. These facts alone do not force equality of labels. We supply no p satisfying the rest of the open test for this example.

## What remains at the old value

Replace the first field of the packet supplied to q by a fresh variable u. The split term specializes to

    p(A(s)) q(⟨u,s⟩) =β S q(⟨u,s⟩).

In the reduct reached from R x, some occurrences of x now correspond to A(s) and others to ⟨u,s⟩. The repeated list stores an old call and also emits a word and a parameter. A shared old call must be recognized in the presence of the two kinds of substitution.

One test is to relate two terms by replacing selected literal Ω subterms by u. The relation must persist through reductions on either side. It must also permit reading a strictly smaller pair from the two literal lists, including when both pending operators are abstractions. Any conclusion about a closed printed parameter has to use that it has no free u. Specializing u to Ω only after the comparison would recover a literal contact at the ordinary packet. This describes the next test. It is not assumed in Fork7.
