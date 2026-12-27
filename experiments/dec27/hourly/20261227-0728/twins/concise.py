import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import P,B,M,D,I,head,at,redexes
from padded_minimum import decorate, advance, bare

def sub(t,p):
 for b in p:t=t[1][int(b)]
 return t

def sh(w,lim=3):
 def rec(x,d):
  if d>=lim:return '…'
  out=[]
  for z in x:
   if isinstance(z,tuple) and len(z)==2 and z[0] in ('R','A'):
    out.append(z[0]+rec(z[1],d+1))
   else:out.append(str(z))
  return '['+','.join(out)+']'
 return rec(w,0)

def flat(w,p=''):
 for i,z in enumerate(w):
  if isinstance(z,tuple) and len(z)==2 and z[0] in ('R','A'):
   yield p+str(i),z[0],z[1]
   yield from flat(z[1],p+str(i)+'.')

def print_selected(t,label):
 h=head(bare(t)); print(label,'head',h,'rootword',sh(t[0]))
 for q in ['',h,h+'0',h+'1']:
  n=sub(t,q); print(' ',q,'word',sh(n[0]),'brackets',[(p,k,sh(v,2)) for p,k,v in flat(n[0])])
 return h

t=decorate(P)
for i in range(3):
 h=print_selected(t,'pre'+str(i)); t,paid=advance(t,{h}); print(' selected paid',sh(paid[h])); print_selected(t,'post'+str(i))
