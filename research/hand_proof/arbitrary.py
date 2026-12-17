from verify_masks import *
op={z:"UPT"[k-1]+str(i)for i,k,z in slots}
cost={z:k for i,k,z in slots}
def name(s):
 return ' '.join(op[z]for z in op if z&s)
def bits(m):
 while m:
  z=m&-m;m-=z;yield z
O={z:sum(v for j,h,v in slots if i<j+h and j<i+k)for i,k,z in slots}
F={z:[f-z for f in forbidden if f&z]for z in op}
def vol(s):return sum(cost[z]for z in bits(s))
def legal(s):
 v=s
 for z in bits(s):
  v^=z
  if v&O[z]:return False
 return True
from functools import cache
@cache
def covers(s):
 m=0
 for z in bits(s): m|=O[z]
 return m
def base(k,d):
 target=sum(z for i,n,z in slots if n==k)
 cand=[(f-z,z,i)for i,f in enumerate(forbidden,1)for z in bits(f&target)if vol(f-z)<d]
 states=[(0,0,())]
 for r,z,i in cand:
  states += [(s|r,b|z,v+(i,))for s,b,v in states if not z&b and vol(s|r)<d and legal(s|r) and good(s|r) and not covers(s|r)&(z|b)]
 return target,states
def lb(t):
 a=set(i for i,k,z in slots if k==2 and t&z)
 v=2*(1 in a)+2*(14 in a)+(3 in a)+(4 in a)
 j=6
 while j<=12:
  if j in a:v+=1;j+=2
  else:j+=1
 return v
from itertools import combinations
from functools import reduce
from operator import or_
groups={'P3':[1,9],'P6':[2],'P4':[4,14,15],'T6':[7],'T5':[12,18],
        'T3':[19,20,21],'T13':[5],'T1':[13],'P1':[22,23,24,25,26,27],
        'P14':[3,6,8,10,11,16,17]}
def unit():
 assert sorted(sum(groups.values(),[]))==list(range(1,28))
 mask=sum(z for i,k,z in slots if k==1)
 for block,indices in groups.items():
  z=next(z for z in op if op[z]==block)
  cap=cost[z]-(mask&O[z]).bit_count()
  assert all(forbidden[i-1]&z for i in indices)
  for sub in combinations(indices,cap+1):
   fs=[forbidden[i-1] for i in sub]
   s=reduce(or_,fs)
   if not legal(s&~mask)or covers(s&~mask)&s&mask:continue
   assert any(not f&mask&~reduce(or_,[h for h in fs if h!=f]) for f in fs)
def completions(s,b,t,B):
 if not t:
  yield s;return
 for a in bits(O[t&-t]&~covers(s|b)):
  if cost[a]<=B:
   yield from completions(s|a,b,t&~O[a],B-cost[a])
def pair():
 target,states=base(2,10)
 # All charged subfamilies have total intersection weight at most each block's length.
 for m in range(1<<target.bit_count()):
  t=sum(z for j,z in enumerate(bits(target)) if m>>j&1)
  for z in op:assert lb(t&O[z])<=cost[z]
 r={}
 for s,b,v in states:
  t=target&~covers(s)&~b
  r.setdefault(name(b),[]).append((vol(s)+lb(t),v))
  if vol(s)+lb(t)<10:
   assert v==(11,) and name(b) in ('P1','P14')
   assert all(not good(u)for u in completions(s,b,t,9-vol(s)))
 return r
@cache
def co(t):
 if not t:return 0
 return min(cost[z]+co(t&~O[z]) for z in bits(O[t&-t]))
def tri():
 target,states=base(3,9)
 rows={}
 def walk(t,B):
  if not t:return [0]
  row=rows[t,B]=[]
  out=[]
  for z in bits(O[t&-t]):
   u=t&~O[z];c=B-cost[z]
   if co(u)>c:continue
   row.append(z)
   out.extend(z|s for s in walk(u,c))
  return out
 ends=walk(target,8)
 assert all(not good(s)for s in ends)
 report=[]
 for s,b,v in states[1:]:
  t=target&~covers(s)&~b
  allsets=list(completions(s,b,t,8-vol(s)))
  assert all(not good(a)for a in allsets)
  report.append((v,name(b),name(t),8-vol(s),sorted({next(i for i,f in enumerate(forbidden,1)if f&a==f)for a in allsets})))
 return rows,report
if __name__=='__main__':
 if not __debug__:raise SystemExit('enable assertions')
 unit();print('unit groups verified')
 for a,row in pair().items():print(a,len(row),min(t for t,v in row))
 rows,report=tri()
 for (t,B),r in sorted(rows.items()):print(name(t&-t),B,name(sum(r)))
 print(*report,sep='\n')
