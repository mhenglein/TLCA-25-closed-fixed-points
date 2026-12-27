"""Direct checking of the protected wrapper and every possible pending path
at two normal tags in finite five/three templates. Parser and beta engine
from C0's earlier tied-key control. The raw front and back are constant
I controls. This does not test the numerical self-reference.
"""

from functools import cache,reduce
import sys
sys.setrecursionlimit(4000)
nodes=[]
@cache
def mk(tag,*subs):
    nodes.append((tag,)+subs)
    return len(nodes)-1
def v(n):return mk('v',n)
def l(t):return mk('L',t)
def a(t,*u):return reduce(lambda f,x:mk('@',f,x),u,t)
@cache
def close(t,name,d=0):
    k,*s=nodes[t]
    if k=='v':return v(d) if s[0]==name else t
    return mk(k,*(close(x,name,d+(k=='L')) for x in s))
def bind(ns,t):
    for n in ns.split()[::-1]:t=l(close(t,n))
    return t
@cache
def lift(t,j,d=0):
    k,*s=nodes[t]
    if k=='v':
        c=s[0]
        return v(c+j) if type(c)==int and c>=d else t
    return mk(k,*(lift(x,j,d+(k=='L')) for x in s))
@cache
def plug(t,b,d=0):
    k,*s=nodes[t]
    if k=='v':
        i=s[0]
        if i==d:return lift(b,d)
        return v(i-1) if type(i)==int and i>d else t
    return mk(k,*(plug(x,b,d+(k=='L')) for x in s))
def red(t):
    k,*s=nodes[t]
    return k=='@' and nodes[s[0]][0]=='L'
def node(t,p):
    for j in p:t=nodes[t][int(j)+1]
    return t
def occurs(t,m,p=''):
    if t==m:yield p
    if nodes[t][0]!='v':
        for j,u in enumerate(nodes[t][1:]):
            yield from occurs(u,m,p+str(j))
def selects(t,test,p=''):
    k,*s=nodes[t]
    if test(t):yield p
    if k!='v':
        for j,u in enumerate(s):yield from selects(u,test,p+str(j))
def step(t,paths):
    if not paths:return t
    k,*s=nodes[t]
    assert k!='v' and all(not p or int(p[0])<len(s) for p in paths)
    subs=[step(u,{p[1:] for p in paths if p and p[0]==str(j)}) for j,u in enumerate(s)]
    if '' not in paths:return mk(k,*subs)
    assert red(t)
    f,x=subs
    return plug(nodes[f][1],x)
def head(t,path=''):
    u=node(t,path)
    while not red(u):
        assert nodes[u][0]=='@'
        u=nodes[u][1]
        path+='0'
    return path
@cache
def measure(t):
    k,*s=nodes[t]
    if k=='v':
        assert type(s[0])==int and s[0]>=0
        return 1,3+s[0],s[0]+1
    m=[measure(u) for u in s]
    return 1+sum(e[0] for e in m),2+sum(e[1] for e in m),max(0,max(e[2] for e in m)-(k=='L'))

I=l(v(0))
delta=l(a(v(0),v(0)))
omega=a(delta,delta)

def times(x,n,y):
    for _ in range(n):y=a(x,y)
    return y
def normal(t):
    return not any(True for _ in selects(t,red))

def frame(g,p):
    f,h,t,y,z=map(v,'fhtyz')
    s=bind('e b',a(v('b'),t))
    b=times(v('v'),g,I)
    front=bind('f h t y z',a(f,f,h,t,b,a(f,f,h,s,y,a(h,f,h,s),z)))
    back=bind('f h t',a(f,f,h,s,b,a(h,f,h,s),a(h,f,h,t)))
    return a(omega,bind('v',a(front,front,back,I,p,a(back,front,back,I))))
def F(g,x):return frame(g,times(v('v'),g,x))

k,t,h,w=map(v,'ktvw')
S=bind('k t v w',a(h,a(k,w,k,t,h,I)))
H=l(l(l(l(l(I)))))
Q=lambda x:a(x,H,I,I,I)
assert normal(S) and normal(H)
def heads(x,n):
    for _ in range(n):x=step(x,{head(x)})
    return x
dQ=Q(S);hQ=[]
while dQ!=I:
    p=head(dQ)
    hQ.append(p)
    dQ=step(dQ,{p})
assert len(hQ)==10

@cache
def guard(x):
    typ,*s=nodes[x]
    if typ=='v':
        return a(w,k,t,v(0),w) if x==v('old') else x
    if typ=='L':return l(guard(s[0]))
    return a(Q(w),guard(s[0]),guard(s[1]))

def program(g):
    body=guard(frame(g,v('old')))
    cmd=body
    for _ in range(g-1):
        cmd=a(w,bind('w b t v p',cmd),t,h,w)
    K=bind('w k t v p',cmd)
    assert normal(K) and not measure(K)[-1]
    result=[K]
    fresh=body
    for j in range(g-1):
        inst=plug(close(bind('w b t v p',fresh),'k'),K)
        assert normal(inst) and not measure(inst)[-1]
        result.insert(1,inst)
        fresh=a(w,bind('w b t v p',fresh),t,h,w)
    return result,body

def W(c,T):return a(S,c,T,h,S)
def pending(c,T):
    x=W(c,T)
    seen={x}
    todo=[x]
    ready=set()
    early=0
    pendingnorm=set()
    while todo:
        b=todo.pop()
        assert nodes[b][0]=='@' and nodes[b][2]==S
        edits=set(selects(b,red))
        if '' in edits:
            ready.add(b)
            edits.remove('')
            if not edits:pendingnorm.add(b)
        for p in edits:
            assert p.startswith('0')
            if not red(b) and p!=head(b):early+=1
            r=step(b,{p})
            if r not in seen:
                seen.add(r)
                todo.append(r)
    assert len(pendingnorm)==1
    assert early>0
    return ready,seen,early

def decode(t):
    slots=list(occurs(t,Q(S)))
    assert slots
    for hq in hQ:
        t=step(t,{p+hq for p in slots})
    assert all(node(t,p)==I for p in slots)
    # At each translated application Q(S) was the leftmost operator.
    assert all(p.endswith('00') for p in slots)
    return step(t,{p[:-1] for p in slots})

def check(g):
    cmds,guarded=program(g)
    P=F(g,I)
    tags=[delta,bind('a',a(v('a'),v('a'),v('a')))]
    cn=sn=en=rn=0
    for j,c in enumerate(cmds):
        both=[pending(c,u) for u in tags]
        assert not both[0][1].intersection(both[1][1])
        for (ready,seen,early),tag in zip(both,tags):
            cn+=len(ready);sn+=len(seen);en+=early
            for b in ready:
                op=nodes[b][1]
                # identical closing substitution on operator and operand
                assert step(plug(close(op,'v'),l(P)),{'0'})==l(P)
                after=step(b,{''})
                assert nodes[after][:2]==('@',h)
                y=nodes[after][2]
                for n in range(6):
                    if j+1<g and y==W(cmds[j+1],tag):break
                    if j+1==g and occursQ(y):break
                    assert n<5
                    path=head(y)
                    f,arg=nodes[node(y,path)][1:]
                    assert nodes[nodes[f][1]][0]=='L' or arg==I
                    y=step(y,{path})
                if j+1==g:
                    assert decode(y)==frame(g,W(cmds[0],tag))
                rn+=1
    for tag in tags:
        base=frame(g,W(cmds[0],tag))
        assert not measure(base)[-1]
        # Independent literal path by consecutive weak head supplies,
        # without an advance in any of the enclosing list generators.
        wv=W(cmds[0],tag)
        for j,c in enumerate(cmds):
            wv=heads(wv,4)
            assert nodes[wv][:2]==('@',h)
            wv=heads(nodes[wv][2],5)
            if j+1<g:assert wv==W(cmds[j+1],tag)
        assert frame(g,times(h,g,decode(wv)))==F(g,base)
    print(g,measure(cmds[0])[0],sn,en,cn,rn)

@cache
def occursQ(t):
    # A translated outer application is waiting to run.
    return nodes[t][0]=='@' and nodes[nodes[t][1]][0]=='@' and nodes[nodes[t][1]][1]==Q(S)
print("g K_nodes pending non_head_early ready restarted")
for n in (1,2,3,5,8,13,21,34):
    check(n)
print('PASS')
