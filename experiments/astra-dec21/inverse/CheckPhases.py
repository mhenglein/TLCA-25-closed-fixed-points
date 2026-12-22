"""Finite check of the permutation, prevalence of protected initial segments,
and balanced rational weights in graphs.py. Runs in the body of that finite test."""
from fractions import Fraction
from pathlib import Path
src=Path(__file__).with_name('graphs.py').read_text()
pos=src.index('        if early:')
extra="""
        for i in collapsed:
            assert b[i] >= i+2
            assert H[i]-b[i] <= len(set(range(i))-collapsed)
        def pred(v):
            i,p=v
            if p>b[i]: return (i,p-1)
            k=exits[i][0]
            return (k,H[k])
        def saving(v):
            i,p=v
            return 0 if p>b[i] else 20*H[exits[i][0]]+20
        phases={(i,p) for i in collapsed for p in range(b[i],H[i]+1)}
        assert {pred(v) for v in phases}==phases
        while phases:
            start=min(phases)
            v=start
            order=[]
            while v not in order:
                order.append(v)
                phases.remove(v)
                v=pred(v)
            assert v==start
            if len(order)<2: continue
            stats['moving_cycles']+=1
            mu=Fraction(sum(saving(w) for w in order),len(order))
            assert mu>40
            phi={start:Fraction(0)}
            for w in order:
                phi[pred(w)]=phi[w]+saving(w)-mu
            assert phi[start]==0
            offset=min(phi.values())
            phi={w:t-offset for w,t in phi.items()}
            for w in order:
                assert phi[w]-phi[pred(w)]+saving(w)==mu
            if assignment==(1,0):
                assert mu==50 and phi=={(1,3):0,(1,4):50}
"""
exec(compile(src[:pos]+extra+src[pos:],'graphs.py','exec'))
