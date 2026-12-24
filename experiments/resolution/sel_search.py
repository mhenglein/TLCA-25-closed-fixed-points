from itertools import product
for n in (2,3):
 X=range(n)
 for a in product(X,repeat=n*n):
  t=[a[i*n:i*n+n] for i in X]
  if len(set(t))!=n:continue
  def op(i,j):return t[i][j]
  diag=tuple(op(i,i) for i in X)
  if diag not in t:continue
  d=t.index(diag); g=op(d,d)
  if sum(op(g,i)==i for i in X)<2:continue
  row=tuple(op(g,x) for x in diag)
  if row not in t:continue
  r=t.index(row); base=op(r,r)
  p=[p for p in X if all(op(op(p,x),y)==op(g,op(op(x,x),y)) for x in X for y in X)]
  for z in p:
   for label in [d,g,r,z]:
    tag=op(op(z,z),label)
    if base!=tag:
     print(n,t,'d g r base z label tag',d,g,r,base,z,label,tag);raise SystemExit
 print('done',n)
