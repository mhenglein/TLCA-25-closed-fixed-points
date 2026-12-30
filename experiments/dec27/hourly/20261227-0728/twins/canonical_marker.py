"""Old s s line -> P, then the prescribed BB-to-s sequence.

This is a finite provenance probe only.  The old-line supply is explicit:
((lambda s. s s) B).  A passive marker is put on the B binder immediately
before the BB firing and we follow its R/A history through the canonical
head openings.  No B's independent x x occurrence is selected.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import B, M, D, I, P, app, bind, head, positions, kind
from padded_minimum import decorate, advance, bare

TAG = 700001

def sub(t, p):
    for bit in p:
        t = t[1][int(bit)]
    return t

def modify(t, p):
    w, u = t
    if not p:
        return (w + (TAG,), u)
    i = int(p[0])
    return w, tuple(modify(v, p[1:]) if j == i else v
                    for j, v in enumerate(u))

def bracket_list(w, path='', out=None):
    out = [] if out is None else out
    for i, x in enumerate(w):
        if isinstance(x, tuple) and len(x) == 2 and x[0] in ('R', 'A'):
            q = path + str(i)
            out.append((q, x[0], x[1]))
            bracket_list(x[1], q + '.', out)
    return out

def has_tag(w):
    if TAG in w:
        return True
    return any(isinstance(x, tuple) and len(x) == 2 and x[0] in ('R','A')
               and has_tag(x[1]) for x in w)

def tag_brackets(t):
    ans=[]
    def go(node,p=''):
        w,u=node
        for q,k,v in bracket_list(w):
            if has_tag(v):
                ans.append((p,q,k))
        if isinstance(u,tuple):
            for i,ch in enumerate(node[1]): go(ch,p+str(i))
    go(t)
    return ans

def tag_counts(t):
    counts = {'R': 0, 'A': 0}
    def go(node):
        w, u = node
        for _, k, v in bracket_list(w):
            if has_tag(v):
                counts[k] += 1
        if isinstance(u, tuple):
            for ch in node[1]:
                go(ch)
    go(t)
    return counts

def token_shape(w, depth=0):
    out=[]
    for x in w:
        if isinstance(x,tuple) and len(x)==2 and x[0] in ('R','A'):
            out.append(x[0] + ('[...]' if depth >= 3 else token_shape(x[1],depth+1)))
        elif x == TAG:
            out.append('TAG')
        else:
            out.append(str(x))
    return '[' + ','.join(out) + ']'

def tagged_words(t):
    out=[]
    def go(node,p=''):
        w,u=node
        if has_tag(w): out.append((p, token_shape(w)))
        if isinstance(u,tuple):
            for i,ch in enumerate(node[1]): go(ch,p+str(i))
    go(t)
    return out

# The old s s line is represented literally and is the only path used to
# supply the selected pair.  The x x in B remains in B's body.
old_line = (bind('s', ('s','s')), B)
t = decorate(old_line)
assert head(bare(t)) == ''
t, paid = advance(t, {''})
assert bare(t) == P
assert paid[''] == (1,)

# Mark the immediate lambda node of the left B of this supplied old-line P.
t = modify(t, '0')
print('old-line supply: bare=P; BB binder word=', sub(t,'0')[0])

expected = ['BB','BM','i','l','d']
for n, name in enumerate(expected, 1):
    h = head(bare(t))
    print('pre', n, name, 'head=', h, 'binder=', token_shape(sub(t,h+'0')[0]))
    t, paid = advance(t, {h})
    print('post', n, name, 'tagged R/A counts=', tag_counts(t),
          'root=', token_shape(t[0]), 'tagged-word count=', len(tagged_words(t)))

assert bare(t) != P
assert has_tag(t[0])
print('endpoint root word=', token_shape(t[0]))
