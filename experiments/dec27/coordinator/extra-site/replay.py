"""Defer the old child, including phases with missing t,u and identity guards."""
from chain import *
import random
HOLE="closed-child"
def run_plain(v,paths):
    for r in paths:
        v=p.contract(v,r)
    return v
def addr(v):
    r,=[r for r,u in p.positions(v) if u==HOLE]
    return r
def getbar(v):
    return [r for r,u in p.positions(v) if u==p.P and r!='1']
def head_prefix(t,n):
    for _ in range(n):
        t=p.contract(t,p.head(t))
    return t
def raw_at_start():
    x=head_prefix(p.P,8)
    [r]=getbar(x)
    assert p.at(x,'1')==p.P
    return put(number(x),r,(word([("s",-7)]),HOLE))
def guards(v):
    return [r for r,u in p.positions(v) if p.kind(u)=='a' and u[0]==p.I]
def program(seed,closers):
    x=raw_at_start()
    v=bare(x)
    loc=addr(v)
    # Choose only original guards. After consuming one, its child moves up by 1.
    rr=sorted(guards(v))
    assert len(rr)==250
    rng=random.Random(seed)
    pending=2
    tail=0
    events=[]
    while rr or pending:
        if pending and (not rr or len(rr)<=closers[pending-1]):
            r=p.head(v)
            assert r in ('00','0')
            assert all(t.startswith(r+'00') for t in rr)
            rr=[r+t[len(r)+2:] for t in rr]
            pending-=1
        else:
            i=rng.randrange(len(rr))
            r=rr.pop(i)
            assert p.at(v,r+'0')==p.I
            rr=[r+t[len(r)+1:] if t.startswith(r+'1') else t for t in rr]
        events.append(r)
        v=p.contract(v,r)
        # Work also on the distinct right terminal.
        if len(events)%45==5:
            events.append('1'+p.head(p.at(v,'1')))
            v=p.contract(v,events[-1])
            tail+=1
    assert v==p.attach(p.KEY,HOLE,head_prefix(p.P,tail))
    # Now the old pair is in a true list with a front and an independent back.
    for pref,nn in [("010",5),("01011",3)]:
        for _ in range(nn):
            r=pref+p.head(p.at(v,pref))
            events.append(r)
            v=p.contract(v,r)
    finish=addr(v)
    assert loc!=finish
    return x,events,v,finish
def run(seed,closers):
    x,path,v,final=program(seed,closers)
    start=addr(bare(x))
    filled=put(x,start,number(p.P))
    bare_end=run_plain(bare(filled),path)
    assert p.at(bare_end,final)==p.P
    early=filled
    for r in path:
        early,_=step(early,r)
    assert bare(early)==bare_end
    early_words=[]
    for rr in ops[:8]:
        early,charged=advance(early,{final+r for r in rr})
        early_words+=charged
    # Interleave the same interior steps at their current addresses.
    rng=random.Random(seed^354)
    moves=[0]+sorted(rng.choices(range(len(path)+1),k=7))
    if seed%10==0:moves=[0]*8
    if seed%10==1:moves=[0]*3+[len(path)]*5
    now=filled
    cur=start
    late_words=[]
    inner=0
    for t in range(len(path)+1):
        while inner<len(moves) and t==moves[inner]:
            now,charged=advance(now,{cur+r for r in ops[inner]})
            late_words+=charged
            inner+=1
        if t==len(path):
            break
        r=path[t]
        assert not r.startswith(cur)
        traced=put(now,cur,(word([("s",-7)]),HOLE))
        if cur.startswith(r):
            new,_=step(traced,r)
            cur=addr(bare(new))
        now,_=step(now,r)
    assert inner==8 and cur==final
    assert early_words==late_words and early==now
    print(seed,closers,len(path),start,final,moves,len(late_words))
def traps():
    # Duplicating the hole demands TWO delayed interior contractions.
    d=(p.bind("z",("z","z")),p.P)
    a=run_plain(d,["1",""])
    b=run_plain(d,["","0"])
    c=run_plain(b,["1"])
    assert a!=b and a==c
    # At a lambda filling there can be a new crossing step.
    assert "" not in p.redexes((HOLE,p.I)) and "" in p.redexes((p.I,p.I))
if __name__=="__main__":
    traps()
    for i,closers in enumerate(([250,250],[0,0],[1,249],[90,175],[125,125],[3,181])):
        run(2700+i,closers)
    rng=random.Random(27777)
    for i in range(60):
        run(2710+i,sorted(rng.sample(range(251),2)))
