"""Bounded adversarial contexts for the old-line BB package.

After the literal old line ((lambda s. s s) B) supplies P, BB is fired and
the two emissions are tagged separately: R_TAG is in the BB result wrapper;
A_TAG is in the A wrapper on the next BM operator.  Search small lambda
contexts and short single-redex continuations for a state in which exactly
one tag survives.  The independent B body's x x branch is excluded.

This is a falsification probe, not a proof of the global claim.
"""
import sys
from collections import deque
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import B, bind, positions, redexes
from padded_minimum import decorate, advance, bare

HOLE = 'HOLE'
BB_TAG, R_TAG, A_TAG = 700001, 800001, 800002

lam = lambda t: (t,)
app = lambda x, y: (x, y)
I = lam(0)
K = lam(lam(1))
KI = lam((1,))  # lambda z. I, i.e. an eraser when applied to a value

def at(t, p):
    for bit in p: t=t[1][int(bit)]
    return t

def mod(t, p, f):
    w, u = t
    if not p: return (f(w), u)
    i=int(p[0])
    return (w, tuple(mod(v,p[1:],f) if j==i else v
                    for j,v in enumerate(u)))

def add_word_tag(t, p, want, tag):
    def f(w):
        z=list(w)
        for i,x in enumerate(z):
            if isinstance(x,tuple) and len(x)==2 and x[0]==want:
                # The BB binder marker is the discriminator.  R_TAG and
                # A_TAG are passive words, never term constructors.
                def has_bb(q):
                    if BB_TAG in q: return True
                    return any(isinstance(y,tuple) and len(y)==2 and
                               y[0] in ('R','A') and has_bb(y[1]) for y in q)
                if has_bb(x[1]):
                    z[i]=(x[0],x[1]+(tag,))
                    break
        return tuple(z)
    return mod(t,p,f)

def has_tag_word(w, tag):
    if tag in w: return True
    return any(isinstance(x,tuple) and len(x)==2 and x[0] in ('R','A')
               and has_tag_word(x[1],tag) for x in w)

def has_tag(t, tag):
    w,u=t
    return has_tag_word(w,tag) or (isinstance(u,tuple) and
           any(has_tag(v,tag) for v in u))

def replace_hole(t, p, value):
    if not p: return value
    w,u=t; i=int(p[0])
    return (w, tuple(replace_hole(v,p[1:],value) if j==i else v
                     for j,v in enumerate(u)))

def hole_paths(t):
    return [p for p,u in positions(t) if u==HOLE]

def context_terms(max_depth=3):
    # Every constructor is a genuine lambda context with one or more HOLEs.
    # The duplicate constructor is intentional: it tests copying.
    cur={HOLE}
    allc={HOLE}
    for _ in range(max_depth):
        nxt=set(cur)
        for c in cur:
            nxt.update({app(I,c), app(c,I), app(K,c), app(c,K),
                        app(KI,c), app(c,KI), lam(c), app(c,c),
                        app(lam(app(0,0)),c),
                        app(lam(app(0,I)),c),
                        app(lam(app(I,0)),c),
                        app(lam(app(I,I)),c)})
        # Keep the search finite but retain structural variety.
        cur=set(sorted(nxt, key=repr)[:180])
        allc |= cur
    return sorted(allc, key=repr)

def post_bb():
    old_line=(bind('s',('s','s')),B)
    t=decorate(old_line)
    t,_=advance(t,{''})
    assert bare(t)==(B,B)
    # Mark immediate lambda of the left B supplied by old s s.
    t=mod(t,'0',lambda w:w+(BB_TAG,))
    t,_=advance(t,{''})
    assert bare(t)!= (B,B)
    # Add separate passive tags to the two emissions of this same BB.
    t=add_word_tag(t,'','R',R_TAG)
    # BM's immediate operator is the left child of its application at 0000.
    t=add_word_tag(t,'00000','A',A_TAG)
    assert has_tag(t,R_TAG) and has_tag(t,A_TAG)
    return t

def wrap(ctx, payload):
    tc=decorate(ctx)
    paths=hole_paths(ctx)
    # Replace every hole.  Contexts with two holes explicitly test copying.
    def go(t):
        w,u=t
        if u==HOLE: return payload
        if isinstance(u,tuple):
            return (w, tuple(go(v) for v in t[1]))
        return t
    return go(tc),paths

def search_one(ctx, max_steps=4):
    start,hps=wrap(ctx,post_bb())
    # Independent x x is the right child of the post-BB payload root.
    forbidden=tuple(hp+'1' for hp in hps)
    q=deque([(start,())]); seen={(bare(start),())}
    while q:
        t,path=q.popleft()
        r,a=has_tag(t,R_TAG),has_tag(t,A_TAG)
        if r != a:
            return path,(r,a),bare(t),hps
        if len(path)>=max_steps: continue
        for p in redexes(bare(t)):
            if any(p.startswith(f) for f in forbidden): continue
            try: u,_=advance(t,{p})
            except AssertionError: continue
            key=(bare(u),path+(p,))
            # Histories make repeated syntax useful; cap by syntax/path.
            if key not in seen:
                seen.add(key); q.append((u,path+(p,)))
    return None

if __name__=='__main__':
    contexts=context_terms(3)
    print('contexts',len(contexts))
    found=[]
    for i,ctx in enumerate(contexts):
        ans=search_one(ctx,4)
        if ans:
            found.append((ctx,ans)); print('COUNTEREXAMPLE index',i,'ctx=',ctx,'result=',ans[:2]); break
    if not found:
        print('NO SEPARATION in',len(contexts),'contexts, depth 4; x x branch excluded')
