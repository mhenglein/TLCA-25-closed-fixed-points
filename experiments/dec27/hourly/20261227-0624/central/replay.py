"""Finite call traces with raw representatives. No equivalence oracle.
Retain payloads only for designated events. Use one fixed spelling at r.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'20261227-0524'/'central'))
from tagged import c
from walk_words import subst,lift,kind,redexes
from payments import B,M,D,I,P,app,bind,head,at,round_at
from itertools import product,accumulate

def prepare(t):
    return (), tuple(prepare(x) for x in t) if isinstance(t,tuple) else t

def erase(t):
    w,x=t
    return tuple(map(erase,x)) if isinstance(x,tuple) else x
def put(t,pre):
    return pre+t[0],t[1]
canonical=False
def through(w,f):
    if canonical:return w  # only marked head pairs, all syntactically closed

    return tuple((label,k,f(op),f(arg),through(children,f))
        for label,k,op,arg,children in w)
def shift(t,k,d=0):
    w,u=t
    v=through(w,lambda x:lift(x,k,d))
    if isinstance(u,tuple):
        return v,tuple(shift(z,k,d+(len(u)==1)) for z in u)
    return v, u+k if u>=d else u
def supply(t,arg,d=0):
    w,u=t
    value=erase(arg) if w else None
    v=through(w,lambda term:subst(term,value,d))
    if isinstance(u,tuple):
        return v,tuple(supply(z,arg,d+(len(u)==1)) for z in u)
    if u==d:return put(shift(arg,d),v)
    return v,u-int(u>d)
def step(t,marks,labels):
    def go(t,p):
        w,u=t
        if not isinstance(u,tuple):return t
        parts=tuple(go(z,p+str(i)) for i,z in enumerate(u))
        if p not in marks:return w,parts
        fn,arg=parts
        def event(k):
            if p not in labels:return ()
            return ((labels[p],k,erase(fn),erase(arg),fn[0]),)
        return put(supply(fn[1][0],put(arg,event('A'))),w+event('R'))
    assert set(labels)<=marks<=set(redexes(erase(t)))
    result=go(t,'')
    assert erase(result)==round_at(erase(t),marks)
    return result
def project(t,path):
    for i in path:t=t[1][int(i)]
    return t

def adverse():
    k1=bind('a b','a');k2=bind('a b','b')
    # After firing under x, both the disappearing variable's old prefix
    # and its R and A payloads must be transformed when x is supplied.
    shape=(bind('f',app(('f',k1),('f',k2))),bind('x',app((I,'x'),I,I)))
    src=prepare(shape); addr='1000'
    assert at(shape,addr)==(I,0)
    t=step(src,{addr},{addr:7})
    t=step(t,{''},{})
    t=step(t,{'0','1'},{})
    v=step(src,{''},{})
    v=step(v,{'0','1'},{})
    v=step(v,{'000','100'},{'000':7,'100':7})
    assert t==v
    for picks in ({'00','10'},{'0','1'}):t=step(t,picks,{p:10+len(p) for p in picks})
    assert erase(t)==(I,I)
    for pos,k in zip('01',[k1,k2]):
        w=project(t,pos)[0]
        outer,=[e for e in w if e[:2]==(11,'R')]
        mid,=[e for e in outer[-1] if e[:2]==(12,'R')]
        assert mid[2:4]==(k,I)
        assert mid[-1]==((7,'R',I,k,()),(7,'A',I,k,()))
    print('one open mark, R/R/(R & A), identical I endpoints, different actual arguments',k1,k2)
    raw=prepare((I,(I,I)))
    early=step(step(raw,{''},{'':1}),{''},{'':2})
    late=step(raw,{'','1'},{'':1,'1':2})
    assert erase(early)==erase(late)==I
    assert early[0][0][3]==(I,I) and late[0][0][3]==I
    assert through(early[0],lambda u: I if u==(I,I) else u)==late[0]
    print('literal payload equality fails on commuting operand, one contraction repairs it')
    src=prepare(bind('q',(bind('u z','u'),(I,'q'))))
    out=step(src,{'0','01'},{'01':3})
    assert project(out,'00')[0][0][3]==1
    print('nested binder lifting PASS')

def endings(w,n):
    if n==0:
        yield ();return
    for num,k,op,arg,rest in w:
        if num!=n:continue
        for line in endings(rest,n-1):yield ((k,op,arg),)+line

def closed(u,d=0):
    if isinstance(u,tuple):return all(closed(x,d+(len(u)==1)) for x in u)
    return 0<=u<d
def experiment():
    global canonical
    canonical=True
    t=prepare(P);prefix=''
    shape=c.opening[:8]
    rows=[]
    for j in range(3):
        for i,marks in enumerate(shape):
            loc=prefix+head(erase(project(t,prefix)))
            assert loc in {prefix+p for p in marks}
            if i==0:assert erase(project(t,loc))==P
            binder=project(t,loc+'0')
            if i+j:
                allowed=('A','A','R','R','RA','R','R','A')[(i-1)%8]
                got=[(k,op,arg) for num,k,op,arg,ww in binder[0] if num==8*j+i]
                assert got==[(k,*rows[-1]) for k in allowed]
            after0=round_at(erase(project(t,prefix)),marks-{head(erase(project(t,prefix)))})
            pair=at(after0,loc[len(prefix):])
            assert closed(pair)
            rows.append(pair)
            t=step(t,{prefix+p for p in marks},{loc:8*j+i+1})
        [b]=[p for p,x in c.positions(erase(project(t,prefix))) if x==P and p!='1']
        t=project(t,prefix+b)  # discard exterior after selecting actual old P
    assert rows[:8]*3==rows
    assert rows[:6]==[P,(B,M),(M,M),(((0,),),M),(I,D),(D,I)]
    assert rows[6][1]==(M,M) and rows[7][1]==B
    assert len(set(rows))==8
    word=project(t,prefix+'0')[0]
    paths=list(endings(word,24))
    assert len(paths)==8
    assert all([a[1:] for a in path]==list(reversed(rows)) for path in paths)
    tracks={''.join(a[0] for a in path) for path in paths}
    assert tracks==set(map(''.join,product(('ARRRRRAA','ARRARRAA'),repeat=3)))
    for i in range(8):
        phased={p[i:i+9] for p in tracks}
        assert len(phased)==(4 if i==3 else 2)
    print('three openings in finite model, 24 actual calls, 8 simultaneous tracks at one binder, each 9-letter rotation PASS')
def arithmetic():
    count=0
    for p in (9,10,12,17):
        for vals in product(range(p+1),repeat=4):
            E=list(accumulate(vals,initial=0))
            for s in range(1,E[-1]-8*len(vals)+1):
                d=max(k for k in range(4) if E[k]<8*k+s)+1
                N=8*d+s
                assert E[d-1]+9<=N<=E[d] and all(N+8*(u-d)<=E[u] for u in range(d,5))
                if p==9:
                    assert N==E[d] and (d==4 or vals[d]>=8)
                count+=1
    print('bounded last-crossing and continuation checks',count)
if __name__=='__main__':adverse();experiment();arithmetic()
