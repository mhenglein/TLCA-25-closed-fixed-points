from pathlib import Path
"""One marked activation under t,u that can run now or wait.
The independent comparison uses fresh de Bruijn syntax and address arithmetic.
"""
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from padded_minimum import decorate, advance, bare, positions, kind
from payments import P, B, I, M, D, head, field, at, round_at
from walk_words import redexes

def pending(x):
    # Reached by eight head steps after parallel guard restoration.
    return (((((field(0,x)[0],),),D),I),P)

def sites(x):
    return {'00'+'00'+'0'+p[1:]+head(x) for p,v in positions(field(0,'u')) if v=='u'}

def next_old(x):
    marks={head(x)}
    return round_at(x,marks)

def rels(T,tags):
    # Residual of tagged source APPLICATION, located by its surviving last letter.
    z={}
    def rec(t,p):
        lab,u=t
        if lab[-1] in tags:
            assert lab[-1] not in z
            z[lab[-1]]=p
        if isinstance(u,tuple):
            for i,v in enumerate(u):rec(v,p+str(i))
    rec(T,'')
    return set(z.values())

def last(t,p):
    for c in p:t=t[1][int(c)]
    return t[0][-1]

def join(T,mask,other):
    Q,_=advance(T,mask)
    proj=rels(Q,{last(T,p) for p in (other-mask)})
    C,_=advance(Q,proj)
    return C,proj,Q

def check():
    x=P
    for i in range(8):
        marked={head(x)}
        if i==6:
            # Remove all guards present after j, except unrelated original identities.
            a=head(x)+'0'
            marked.update(a+p for p,v in positions(at(x,a)) if kind(v)=='a' and v[0]==I)
        x=round_at(x,marked)
    assert x==pending(P)
    old=P
    count=0
    for stage in range(8):
        x=pending(old)
        [a]=list(sites(old))
        assert at(x,a)==at(old,head(old))
        T=decorate(x)
        outer=head(x)
        # Work below j and in the discarded M M before r as independent positions.
        unrelated={outer,'1'}
        if stage in [2,3,4,5,6]:
            unrelated.update(p for p,v in positions(x) if v==(M,M) and p!=a)
        if stage>=6:
            unrelated.update(p for p,v in positions(x) if kind(v)=='a' and v[0]==I and p!=a)
        assert a not in unrelated
        for fire in (False,True):
            for respond in (False,True):
                p=({a} if fire else set())|{'1'}
                q=({a} if respond else set())|(unrelated-{'1'})
                C,pq,Q=join(T,q,p)
                E,qp,R=join(T,p,q)
                assert E==C
                assert bare(C)==round_at(x,p|q)
                # After t discards D the root prefix 00000 loses the application and lambda.
                moved= '000' + a[5:]
                if not respond: assert at(bare(Q),moved)[0] and moved in redexes(bare(Q))
                assert (moved in pq)==(fire and not respond)
                assert (a in qp)==(respond and not fire)
                count+=1
        old=next_old(old)
    print('PASS',count,'marked two-round rectangles across eight successive phases under pending t,u.')
check()
