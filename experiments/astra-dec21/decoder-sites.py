"""Finite check of the address-zero examples. Pure beta with closures. No eta."""
import sys
sys.setrecursionlimit(10000)

# Variable = string. Tuples encode application and binder. Alpha names avoid capture.
def app(x,*args):
    for y in args: x = ('@',x,y)
    return x
def lam(names,x):
    for a in reversed(names.split()): x = ('L',a,x)
    return x
I = lam('u','u')
J = lam('u v',app('u','v'))
K = lam('u v','u')
C = lam('u v z',app('u','z',app('v','z')))
def numeral(j): return lam('h',app('h',*([I]*(j+1))))
def const(n): return lam(' '.join('a'+str(m) for m in range(n)),I)

# Original six- and four-binder heads with separate traps for undemanded prints.
succ = lam('h',app('t','h',I))
def G(t): return app('q','p','q','a',t)
def H(t,wrap,tail): return app('p','p','q','a',t,wrap,tail)
f = lam('p q a t w v',H('t',app('a','TRAP_V'),app(H(succ,'w',G(succ)),'v')))
g = lam('p q a t',app(H(succ,app('a','TRAP_U'),G(succ)),G('t')))
F6 = app('p',const(6),I,I,I,I,I)
G7 = app('q',const(7),I,I,I)

# Independent named-variable SKI synthesis, deliberately no optimisations.
def bracket(a,b):
    if type(b) is str: return 'i' if b==a else ('k',b)
    return (('s',bracket(a,b[0])),bracket(a,b[1]))
def ski(x):
    if type(x) is str: return x
    tag,l,r = x
    return (ski(l),ski(r)) if tag=='@' else bracket(l,ski(r))
def data(x):
    if type(x) is str:
        assert x in ('s','k','i')
        return x
    return app('j',data(x[0]),data(x[1]))
def fold(x,*args):
    for y in args: x = (x,y)
    return x

# Stub numerical controller returns guarded Y = lambda a. a a at all addresses.
# The return value after supplying I has a binder. Its meaning here is irrelevant.
Lnum = lam('num ii aa',app('ii','aa','aa'))
L = lam('p q t',app(F6,app(G7,app('t',I,app(Lnum,'t')))))
prog = ski(L)
code = lam('j s k i',data(fold('s','i','i','i',fold('k','i','i'),prog)))
E = lam('w',app('w',J,I,I,I,app('w',J,C,K,I,'p','q','t')))
W = app(E,code)
def guard(x):
    if type(x) is str: return x
    tag,l,r = x
    if tag=='L':
        assert l!='t'
        return lam(l,guard(r))
    return app('t',I,guard(l),guard(r))
def size(x):
    if type(x) is str: return 1
    return 1+(size(x[1]) if x[0]=='@' else 0)+size(x[2])

# Array of syntax positions, no pointer reuse even for equal syntax.
# A site belongs to the test set iff a tag is attached at this position.
def indexed(x,nodes,where=None):
    n=len(nodes)
    nodes.append(None)
    if type(x) is str: node=('v',x,None,where)
    elif x[0]=='L': node=('L',x[1],indexed(x[2],nodes,where),where)
    else:
        left=indexed(x[1],nodes,where)
        right=indexed(x[2],nodes,where)
        assert not where or nodes[left][0]!='L', 'literal redex in T'
        node=('@',left,right,where)
    nodes[n]=node
    return n

def instance(extra):
    nodes=[]
    root=indexed(app('t',I),nodes)
    raw=app(lam('unused',W),I) if extra else W
    for term,label in ((lam('p q t',guard(raw)),'T'),('p','p'),('q','q'),('t','t'),(I,None)):
        x=indexed(term,nodes,label)
        nodes.append(('@',root,x,None))
        root=len(nodes)-1
    fi,gi=indexed(f,nodes),indexed(g,nodes)
    return nodes,root,fi,gi

# Krivine machine. A cut is stuck on encounter, like an Omega spine.
# The returning binder may reuse a combinator. Do not count this last visit.
def trace(nodes,root,fi,gi,ti,stop=frozenset(),cap=12_000_000):
    env={'p':(fi,{}),'q':(gi,{}),'t':(ti,{})}
    stack=[]
    seen=bytearray(len(nodes))
    k=root
    for step in range(cap):
        if k in stop: return ('cut',k,step,seen)
        tag,a,b,_=nodes[k]
        if tag=='L' and not stack: return ('binder',k,step,seen)
        seen[k]=1
        if tag=='@':
            stack.append((b,env))
            k=a
        elif tag=='L':
            env={**env,a:stack.pop()}
            k=b
        else:
            assert a in env, (k,a,step)
            k,env=env[a]
    raise RuntimeError('UNKNOWN at step bound')

print(sys.version)
print('size(code)=',size(code),'size(guard(W))=',size(guard(W)),flush=True)
for extra in (False,True):
    nodes,root,fi,gi=instance(extra)
    eligible=[j for j,x in enumerate(nodes) if x[3] is not None]
    print('slack=',extra,'eligible=',len(eligible),flush=True)
    for j in (0,1,3):
        ti=indexed(numeral(j),nodes)
        status,k,n,seen=trace(nodes,root,fi,gi,ti)
        assert status=='binder'
        missing=[s for s in eligible if not seen[s]]
        print('address=',j,'head steps=',n,'missed=',len(missing),[(s,nodes[s]) for s in missing[:4]],flush=True)
        if extra:
            assert len(missing)==2 and nodes[missing[0]][:3]==('L','u',missing[1])
            assert nodes[missing[1]][:3]==('v','u',None)
            assert trace(nodes,root,fi,gi,ti,{missing[0]})[:3]==(status,k,n)
        else:
            assert not missing
    # Spot checks with actual blocked focus at spread-out locations, plus p,q,t.
    blocked=[]
    ti=indexed(numeral(0),nodes)
    for s in dict.fromkeys(eligible[::max(1,len(eligible)//6)]+eligible[-3:]):
        assert trace(nodes,root,fi,gi,ti,{s})[0]=='cut'
        blocked.append(s)
    print('blocked sites replayed=',blocked,flush=True)
print('PASS')
