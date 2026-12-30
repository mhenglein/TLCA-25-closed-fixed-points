"""Eight cuts. Exact interned ordered words from de Bruijn contractions.
The first experiment uses arbitrary artificial initial words (including
deliberately misleading long ones). These are tests of the parser and
its bounds; the artificial words are not asserted reachable.
The second generates eight staggered schedules and records real dates.
"""
from costTest import *
from random import Random

def first(w,k,h):
    return next((i,u) for i,(tag,u) in enumerate(nodes[w]) if tag==k and depth(u)>=h)
def last(w,k,h):
    return next(u for tag,u in reversed(nodes[w]) if tag==k and depth(u)>=h)
def previous(w):
    s=first(w,'A',15)[1]
    r=last(s,'R',14)
    j=first(r,'R',13)[1]
    d=first(j,'R',12)[1]
    l=first(d,'R',11)[1]
    i=first(l,'R',10)[1]
    n,o=first(i,'A',9)
    assert nodes[i][:n]==nodes[o][:n]
    tag,b=nodes[o][n]
    assert tag=='A'
    return b
def backward(root):
    w=last(root,'R',16)
    out=[w]
    while depth(w)>=16:
        w=previous(w)
        out.append(w)
    return list(reversed(out))

def cycle_old(u):
    initial=bare(u)
    assert initial==p.P
    for rr in cycle[:8]:
        v,_=advance(u,rr)
        assert bare(v)==p.round_at(bare(u),rr)
        u=v
    assert bare(at(u,slot))==p.P
    return at(u,slot)
def receive(b):
    v,_=step(b,'')
    assert bare(v)==p.contract(bare(b),'')
    return v[0]

def noisy(cut,seed):
    g=Random(seed)
    t=number(p.P)
    # First exact cycle permit only the indicated heights. Adversarial
    # right s, right M interior, and second x have no upper cutoff.
    limits={
        '0':0,'0000000':1,'1':1,'0000001':2,'00000010':3,
        '000000100':4,'0000001000':5,'000001':8,'000000':7,
        '1000000':2,'100000':3,'10000':4,'1000':5,'100':6,'10':7,
        '10001':5,'100010':6,'1000100':7,'1000100000100111010':8}
    tall=['100001','1000001','10000010','100000100','1000001000',
          '100010000010011101','1000100000100111011']
    def mark(u,path,h):
        w,f=at(u,path)
        q=w
        for n in range(h):
            # alternate the kinds. Force a deep A or a deep R.
            kind=g.choice('AR')
            q=join(w,q,w,kind)
        return put(u,path,(q,f))
    for pth,m in limits.items():
        t=mark(t,pth,cut+m if seed%2 else g.randrange(cut+m+1))
    for pth in tall:
        t=mark(t,pth,g.randrange(27,85))
    return t

def adversary():
    count=0
    for a in range(8):
        for seed in range(1,5):
            u=noisy(a,1000*a+seed)
            charges=[]
            for n in range(1,8):
                if n>1:
                    charges.append(at(u,'0')[0])
                    if n==2:assert 8<=depth(charges[-1])<=15
                if n>=3:
                    assert 8*(n-1)<=depth(charges[-1])
                    assert backward(receive(u))==charges
                    count+=1
                u=cycle_old(u)
    print("synthetic high labels: 32 literal P terms, independent de Bruijn check,",count,"decodings")
def calendar():
    # Independently marked components. Put the mark on the *existing*
    # first source letter of the selected operator just before it fires.
    for a in range(8):
        b=number(p.P)
        clocks=[]
        for n in range(1,10):
            label,core=at(b,'0')
            before=nodes[label]
            assert before[0][0]=='s'
            t=a+1+8*(n-1)
            label=word((('s',-t),)+before[1:])
            b=put(b,'0',(label,core))
            if n>1:clocks.append(t)
            if n>=3:
                decode=backward(receive(b))
                assert [-nodes[u][0][1] for u in decode]==clocks
            b=cycle_old(b)
    print("literal dates: eight independent offsets through nine starts, all backward readings agree")
if __name__=='__main__':
    adversary()
    calendar()
