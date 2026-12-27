import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import P,B,M,D,I,head,round_at,at,redexes,kind,positions
from padded_minimum import decorate, advance, bare, charge, maximum

def sub(t,p):
 for b in p:t=t[1][int(b)]
 return t

def pretty(w, depth=0):
 ind=' '*depth
 out=[]
 for x in w:
  if isinstance(x,tuple) and len(x)==2 and isinstance(x[0],str):
   out.append(ind+repr((x[0], pretty(x[1],0))))
  else: out.append(ind+repr(x))
 return '['+', '.join(out)+']'

def paths_with(t, target, p=''):
 w,u=t
 if u==target: yield p,w
 if isinstance(u,tuple):
  for i,v in enumerate(t[1]): yield from paths_with(v,target,p+str(i))

# P = B B
print('P',B, P, 'redexes',redexes(P))
t=decorate(P)
print('initial root word',t[0], 'left',sub(t,'0')[0], 'right',sub(t,'1')[0])
for i in range(8):
 h=head(bare(t)); print('\nround',i+1,'head',h,'term head',at(bare(t),h))
 print('pre selected root word',sub(t,h)[0]); print('pre binder',sub(t,h+'0')[0]);print('pre operand',sub(t,h+'1')[0])
 t,paid=advance(t,{h})
 print('paid',paid[h]); print('post root word',t[0]);
 # show all tuples in root word recursively first few
 print('post root',pretty(t[0]))
 # locate next head and print its binder word
 h2=head(bare(t)); print('next',h2, 'next term',at(bare(t),h2),'next binder word',sub(t,h2+'0')[0], 'next op tree word', sub(t,h2+'0')[0])
print('\nfinal bare',bare(t));print('final max',maximum(t))
