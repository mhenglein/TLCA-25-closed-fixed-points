import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
from payments import P,B,M,D,I,head,at,redexes,kind,round_at
from padded_minimum import decorate, advance, bare

def sub(t,p):
 for b in p:t=t[1][int(b)]
 return t

def cls(u):
 for name,v in [('B',B),('M',M),('D',D),('I',I),('P',P)]:
  if u==v:return name
 if isinstance(u,tuple):
  if len(u)==1:return 'λ('+cls(u[0])+')'
  return '('+cls(u[0])+' '+cls(u[1])+')'
 return str(u)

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

t=decorate(P)
for i in range(4):
 h=head(bare(t)); print('\nROUND',i,'head',h,'term',cls(at(bare(t),h)))
 for q in ['',h,h+'0',h+'1',h+'00',h+'01']:
  try:
   n=sub(t,q); print(q,'term',cls(n[1]),'word',sh(n[0],4))
  except:pass
 print('all redexes brief',[(q,cls(u)) for q,u in __import__('payments').positions(bare(t)) if kind(u)=='a' and kind(u[0])=='l'][:20])
 t,paid=advance(t,{h})
