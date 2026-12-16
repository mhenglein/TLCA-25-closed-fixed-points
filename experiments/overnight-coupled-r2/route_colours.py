"""Small checks for the bounded-prefix labelling problem in §49.

Only finite directed graphs here. No statement about realizability by
lambda syntax. Python 3.10+, no dependencies.
"""
from collections import Counter
from itertools import combinations, product


def subsets(v):
    for n in range(1,len(v)+1):
        for u in combinations(v,n):
            yield frozenset(u)


def step(rel, start):
    return frozenset(y for x,y in rel if x in start)


def tree(v,rels):
    # Winning sets are closed under taking nonempty subsets.
    parts = list(subsets(v))
    done = {u for u in parts if len(u) == 1}
    depth = 0
    while v not in done:
        nxt = set(done)
        for s in parts:
            if all(any(s <= step(r,t) for t in done) for r in rels):
                nxt.add(s)
        if done == nxt:
            return None
        depth += 1
        done = nxt
    return depth


def cycle(v,rels,word):
    def good(c):
        for j,z in enumerate(c):
            if (z,c[(j+1)%len(c)]) not in rels[word[j]]:
                return False
        # Start in phase zero. Success for it implies eventual coverage
        # for each phase by going around to it and padding at the end.
        s = frozenset([c[0]])
        while s != v:
            before = s
            for i in word:
                s = step(rels[i],s)
            assert before <= s
            if before == s:
                return False
        return True
    return any(good(c) for c in product(v, repeat=len(word)))


def decide(v,rels):
    outcomes = Counter()
    for w in subsets(v):
        r = tuple({(a,b) for a,b in rel if a in w and b in w} for rel in rels)
        if not all(step(rel,w) == w for rel in r):
            outcomes["predecessor"] += 1
            continue
        h = tree(w,r)
        if h is None:
            outcomes["tree"] += 1
            continue
        # Only primitive words up to rotation.
        for n in range(1,max(h,2)):
            for word in product(range(2), repeat=n):
                if any(word >= word[j:]+word[:j] for j in range(1,n)):
                    continue
                if not cycle(w,r,word):
                    outcomes["period "+str(n)] += 1
                    break
            else:
                continue
            break
        else:
            return w,h
    return None,outcomes


def direct(v,rels,h):
    """Independent short-block check. Even a negative answer is bounded."""
    for choices in product(sorted(v),repeat=2**h):
        if all((choices[j//2],choices[j%(2**h)]) in rels[j//(2**h)]
               for j in range(2**(h+1))):
            return choices
    return None


def control():
    # All 256 ordered pairs of binary relations on two vertices.
    v = frozenset(range(2))
    options = [frozenset(),*subsets(list(product(v,repeat=2)))]
    total = Counter()
    for rels in product(options, repeat=2):
        small = next((h for h in range(3) if direct(v,rels,h)),None)
        win,h = decide(v,rels)
        if small is not None:
            assert win
        total[small,win is not None] += 1
    print("two vertices, first short witness / decision",total)

    # Both symbols have self-edges and the predecessor tree succeeds.
    # Alternation requires an index both equal and unequal.
    a,b = [frozenset(range(j,j+3)) for j in [0,3]]
    u = a|b
    r0 = set(product(a,a)) | {(x,x+3) for x in a}
    r1 = set(product(b,b)) | {(x+3,y) for x,y in product(a,a) if x!=y}
    t = tree(u,[r0,r1])
    assert t == 4 and cycle(u,[r0,r1],(0,)) and cycle(u,[r0,r1],(1,))
    assert not cycle(u,[r0,r1],(0,1))
    assert not any((y,x) in r1 for x,y in r0)
    result,h = decide(u,[r0,r1])
    assert not result and h["period 2"] > 0
    print("six vertices, tree depth",t,"failed subsets",h)

    # Positive repair with a depth-one witness.
    r1.add((3,0))
    assert decide(u,[r0,r1])[0]
    assert direct(u,[r0,r1],1) == (0,3)
    print("one more edge gives a labelling by first symbol")


if __name__ == "__main__":
    control()
