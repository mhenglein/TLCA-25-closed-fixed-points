import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import P,B,M,D,I,head,round_at,at,redexes,kind,positions
from padded_minimum import decorate, advance, bare, charge, maximum

def sub(t,p):
 for b in p:t=t[1][int(b)]
 return t

def tok_summary(w,depth=0,maxdepth=3):
 out=[]
 for z in w:
  if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],str):
   if depth>=maxdepth: out.append(f'{z[0]}[...]')
   else: out.append(f'{z[0]}{tok_summary(z[1],depth+1,maxdepth)}')
  else: out.append(str(z))
 return '['+','.join(out)+']'

def iterwords(t,p=''):
 yield p,t[0],t[1]
 if isinstance(t[1],tuple):
  for i,v in enumerate(t[1]): yield from iterwords(v,p+str(i))

def contains_kind(w,k,binder=None):
 for z in w:
  if isinstance(z,tuple) and len(z)==2 and z[0]==k:
   if binder is None or z[1]==binder: yield z
   yield from contains_kind(z[1],k,binder)

def all_brackets(w,prefix=''):
 for idx,z in enumerate(w):
  if isinstance(z,tuple) and len(z)==2 and z[0] in ('R','A'):
   yield prefix+str(idx),z[0],z[1]
   yield from all_brackets(z[1],prefix+str(idx)+'.')

def print_state(t,label):
 print('\n==',label,'root=',tok_summary(t[0]))
 h=head(bare(t)); print('head=',h,'bare=',at(bare(t),h))
 # path ancestors and selected op/arg
 for q in ['',h,h+'0',h+'1']:
  try:
   node=sub(t,q); print('node',q,'bare',bare(node),'word',tok_summary(node[0],maxdepth=2))
  except: pass
 print('all brackets at/near selected')
 for p,w,u in iterwords(t):
  if p.startswith(h[:2]) or p in ('',h,h+'0',h+'1'):
   bs=list(all_brackets(w))
   if bs: print(p,'bare',u if not isinstance(u,tuple) else 'tree','word',tok_summary(w),'brackets',[(x,k,tok_summary(v,maxdepth=1)) for x,k,v in bs[:20]])

t=decorate(P);print_state(t,'initial')
for i in range(3):
 h=head(bare(t)); print('\nSTEP',i+1,'select',h,'term',at(bare(t),h),'paid',sub(t,h)[0])
 # inspect all before select
 t,paid=advance(t,{h})
 print_state(t,f'post {i+1}')
