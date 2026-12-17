from functools import cache
from itertools import product
from math import inf
init=((0,0,0,inf),(0,0,0,inf,inf))
@cache
def step(s,a):
 out=[];inc=6-3*(a%2)
 for k,v in zip([2,3],s):
  z=min([b+v[b-1] for b in [1,2,3] if a>>(b-1)&1]+[inf])
  def skip(i):
   if i==1:return inf
   g=min(i-1,k-1 if a>>(k-1)&1 else k)
   return v[2+g]if g<k else v[0]
  t=[min(z,skip(k+1)),v[0],v[1]]+[min(z,skip(i))for i in range(1,k)]
  x=t[0]
  if x==inf:raise ValueError((s,a,t))
  inc-=(2 if k==2 else 6)*x
  out.append(tuple(q-x for q in t))
 return tuple(out),inc
def dom(x,y):
 s,d=x;t,e=y
 return d-e>=sum(w*max(a-b for a,b in zip(v,u)if b!=inf) for w,v,u in zip([2,6],s,t))
def build():
 S=[]
 for a,b in product(range(2),range(4)):
  s,d=step(init,a);t,w=step(s,b);S.append((t,d+w))
 act=set(range(len(S)))
 for i,(s,d) in enumerate(S):
  if i not in act:continue
  for a in range(8):
   t,w=step(s,a)
   u=(t,w+d)
   if w+d<0:raise ValueError((i,a,u))
   if any(dom(u,S[j])for j in act):continue
   act={j for j in act if not dom(S[j],u)}
   act.add(len(S));S.append(u)
 T=[S[i]for i in sorted(act)]
 return T
def finish():
 T=build()
 def dest(s,d,a):
  t,r=step(s,a)
  return next(j for j,h in enumerate(T)if dom((t,d+r),h))
 rows=[]
 for i,(s,d) in enumerate(T):
  assert d>=0
  rows.append((s,d,[dest(s,d,a)for a in range(8)]))
 assert len(T)==31
 for b in range(4):
  for a in range(2):
   s,d=step(init,a)
   assert dest(s,d,b)==[[0,2],[2,3],[1,4],[3,5]][b][a]
 return rows
words=['1','31','400','420','711','721','5601','7131','60431','713531','7135601','71353431','7135603531','71353633531','713560353633531','7135603536335603531']
pairweights=['','1','','2','1','11','2','11','21','111','112','1111','11211','1111011','112111011','11211101211']
tripleweights=['','','3','2','1','1','11','1','21','11','111','111','1111','1111','111111','11111111']
def layouts():
 from pathlib import Path
 t={}
 for word,p,r in zip(words,pairweights,tripleweights):
  allowed=[[(i,b)for i,c in enumerate(word) if int(c)&(1<<(b-1))]for b in (1,2,3)]
  weights=['1'*len(allowed[0]),p,r]
  for group,w in zip(allowed,weights):
   assert len(group)==len(w)
   for i,b in sum(allowed,[]):
    assert i+b<=len(word)
    assert sum(int(v)for (j,k),v in zip(group,w)if i<j+k and j<i+b)<=b
  t[word]=tuple(sum(map(int,q)) for q in weights)
 rows=[l.split()[1:] for l in Path(__file__).with_name('previous').joinpath('layouts.txt').read_text().splitlines()]
 for m,r in enumerate(rows,1):
  v=[sum(t[w][i]for w in r) for i in range(3)];H=sum(map(len,r))
  if m==23:
   assert v==[18]*3 and H==33
  else:
   assert all(x>=m-i for i,x in enumerate(v))
   assert H=={1:1,4:6}.get(m,(11*m-14+5)//6)
 return t,rows
if __name__=='__main__':
 if not __debug__:raise SystemExit("enable assertions")
 print(len(finish()),'fixed-start rows verified')
 print(len(layouts()[1]),'layout combinations verified')
