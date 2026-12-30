import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[4].parent / 'experiments/resolution'))
import heights as h
from walk_words import redexes, positions
from padded_minimum import decorate, advance, bare
from payments import B as PB, M as PM, D as PD, I as PI, P as PP

M=h.bind('i l d','d')
field=h.list_body(h.K,'old')
old=h.fill(h.protect(field),'old',('s','s'))
# Build a parallel shape with opaque leaves to recover the exact old-line
# address after the surrounding binders have converted s to de Bruijn 0.
marked_old=h.fill(h.protect(field),'old',('OLDMARK','OLDMARK'))
marked_decoder=h.bind('j r s t u', h.app('j',h.D,h.D,h.protect(h.K),marked_old))
decoder=h.bind('j r s t u', h.app('j',h.D,h.D,h.protect(h.K),old))
half=h.bind('x',h.app('x',M, 'x', decoder, h.I, ('x','x')))
marked_half=h.bind('x',h.app('x',M, 'x', marked_decoder, h.I, ('x','x')))
term=(half,half)
marked_term=(marked_half,marked_half)

# show P-like terms by structural canonical payments.P
def isP(u): return u==PP

def mod(t,p,tag):
 w,u=t
 if not p:return (w+(tag,),u)
 i=int(p[0]); return (w,tuple(mod(v,p[1:],tag) if j==i else v for j,v in enumerate(u)))

def has_tag_word(w,tag):
 if tag in w:return True
 return any(isinstance(x,tuple) and len(x)==2 and x[0] in ('R','A') and has_tag_word(x[1],tag) for x in w)

def walks(t,p=''):
 yield p,t
 if isinstance(t[1],tuple):
  for i,v in enumerate(t[1]): yield from walks(v,p+str(i))

def roots(t, pred):
 return [(p,w) for p,(w,u) in walks(t) if pred(u)]

def short(w,d=0):
 out=[]
 for x in w:
  if isinstance(x,tuple) and len(x)==2 and x[0] in ('R','A'):
   out.append(x[0]+short(x[1],d+1) if d<3 else x[0]+'[...]')
  else:out.append(str(x))
 return '['+','.join(out)+']'

# mark actual old s s occurrences in source, not x x terminal. Find exact free tuple.
source=decorate(term)
paths=[]
for p,u in positions(marked_term):
 if u==('OLDMARK','OLDMARK'): paths.append(p)
print('source old ss count',len(paths),paths[:20])
for j,p in enumerate(paths): source=mod(source,p,900000+j)

for round in range(13):
 bs=[]
 for p,(w,u) in walks(source):
  if isP(u):
   tags=[j for j in range(len(paths)) if has_tag_word(w,900000+j)]
   if tags: bs.append((p,tags,w))
 print('round',round,'redexes',len(redexes(bare(source))),'P old-tag roots',[(p,ts,short(w)) for p,ts,w in bs[:20]],'count',len(bs))
 if round in (0,1,2,3,4,5,6,7,8,9,10,11,12):
  # all at once, as heights.develop
  source,_=advance(source,set(redexes(bare(source))))
