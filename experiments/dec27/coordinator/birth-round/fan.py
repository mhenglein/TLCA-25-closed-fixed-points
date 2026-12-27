"""An arbitrary number of full, consecutively staggered projected windows.
All computations on labelled de Bruijn syntax with a finite list filler.
Role: count positions and test cancellation in genuine beta rectangles.
"""
from chain import *
import sys
from time import perf_counter
from hashlib import sha256
assert __debug__
pending=p.P
for rr in ops[:8]:pending=p.round_at(pending,rr)
slot,=[r for r,z in p.positions(pending)
       if z==p.P and len(r)>1 and r[0]=='0']
cycle=ops[:8]+[{slot}]

def C(x):
    return p.app(x,p.M,x,p.D,p.I,(x,x))
def T(m):
    ns=['x'+str(i) for i in range(m)]
    v=p.app('z',*(C(x) for x in ns))
    for j in reversed(range(m)):
        v=(p.bind(ns[j],v),ns[j-1] if j else p.B)
    return p.bind('z',v)
def sel(m,i):
    xs=['u'+str(j) for j in range(m)]
    return p.bind(' '.join(xs),xs[i])
def group(m):
    return p.app(p.bind('h a',p.app('a',*[('h',sel(m,i)) for i in range(m)])),T(m))
def pick(m,i):
    return '0'*(m-1-i)+'1'
def script(m,t):
    # The selectors z are all formal parameters in the written path.
    cuts={'0'} if t<m else set()
    for i in range(max(t-8,0),min(t,m)):
        addr='0'+'00'*max(0,m-t)+pick(m,i)
        cuts.update(addr+r for r in cycle[t-i])
    return cuts
def root(t,r):
    return step(t,r)[0]
def top(w):
    return [u for k,u in nodes[w] if k=='R']
def projection(t,m,i):
    # h supply from the group. Work only in copy i, under the group lambda.
    whole=root(t,'')
    k='0'+pick(m,i)
    val=root(at(whole,k),'')      # supply z
    for _ in range(m-1-i):
        val=root(val,'00')         # eliminate the pending inner binders
    for j in reversed(range(m)):
        val=root(val,'00'+'0'*j)
    return val
def selectEnd(t,m,i):
    whole=root(t,'')
    k='0'+pick(m,i)
    val=root(at(whole,k),'')
    for j in reversed(range(m)):val=root(val,'0'*j)
    return val
def check(m):
    start=perf_counter()
    a=number(group(m))
    assert closed(a)
    plan=[script(m,t) for t in range(m+8)]
    pre=[a]
    ids=[]
    for t,rr in enumerate(plan):
        z=at(pre[-1],'1')
        if t<m:
            ids.append(at(z,'00')[0])
        assert rr <= set(p.redexes(bare(z)))
        new,_=advance(z,rr)
        assert bare(new)==p.round_at(bare(z),rr)
        pre.append(put(pre[-1],'1',new))
    end=pre[-1]
    hosts=[j for j,w in enumerate(table(end)) if set(top(w)).intersection(ids)]
    assert len(set(ids))==m
    assert len(hosts)==1
    assert [b for b in top(at(end,'10')[0]) if b in ids]==ids
    state=bare(at(end,'10'))
    checks=[]
    for i in range(m):
        v=projection(pre[i],m,i)
        assert bare(v)==p.P
        assert at(v,'0')[0]==ids[i]
        # Exactly nine projected rounds on that literal P.
        w=v; seq=[]
        for rr in cycle:
            nxt,opsI=advance(w,rr)
            assert bare(nxt)==p.round_at(bare(w),rr)
            seq.append(opsI)
            w=nxt
        assert len(seq)==9
        assert w==selectEnd(end,m,i)
        assert [b for b in top(w[0]) if b in ids]==ids
        assert bare(at(at(end,'10'),pick(m,i)))==bare(w)
        assert seq[0]==(ids[i],)
        assert top(at(w,slot)[0])[-1]==seq[-1][0]
        checks.append((i,seq[0][0],seq[-1][0],sum(map(len,seq))))
    # Direct, independent projection order: specialize z before dropping
    # the pending binders, on the last and first choices.
    for i in sorted({m-1,0}):
        k='0'+pick(m,i)
        val=root(at(root(pre[i],''),k),'')
        for h in reversed(range(m)):
            val=root(val,'00'*(m-i)+'0'*h)
        for _ in range(m-1-i):val=root(val,'00')
        assert val==projection(pre[i],m,i)
    print(m,'cuts',m,'initial',sum(1 for _ in p.positions(group(m))),
          'written roots containing first R',len(hosts),'distinct second labels',
          len(set(v[2] for v in checks)),'ops',checks[0][-1],flush=True)

if __name__=='__main__':
    for m in list(map(int,sys.argv[1:])) or [1,2,3,9]:
        check(m)
