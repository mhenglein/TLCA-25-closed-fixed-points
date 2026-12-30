"""Run birth.py using the same pure reference charge with identity memoization.
All label words immutable. Cache entry keeps the original object alive.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4] / 'resolution'))
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import padded_minimum as p
slow=p.charge
seen={}
def charge(w):
    if id(w) not in seen:
        seen[id(w)]=(w,slow(w))
    old,cost=seen[id(w)]
    assert old is w
    return cost
p.charge=charge
import birth
