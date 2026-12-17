"""Unrestricted allocator. Integers are addresses, free() takes a live start address."""
from pathlib import Path
from functools import cache
from fixed_data import words, pairweights, tripleweights
ROOT=Path(__file__).resolve().parent
special={'L':(21,6,12,14),'A':(14,9,8,7),'C':(17,12,10,8),'D':(17,10,10,9),'E':(18,11,11,9),
         'F':(18,13,11,8),'T':(21,14,13,10),'J':(23,13,12,13)}
tails={int(m):r for m,*r in (s.split() for s in (ROOT/'tails').read_text().splitlines())}
types=special|{s:(len(s),sum(int(i)&1 for i in s),sum(map(int,p)),sum(map(int,t)))
               for s,p,t in zip(words,pairweights,tripleweights)}
group30=['400','D','D','D']
group25=['60431','J','D']
group164=['D']*8+['J']*6+['L']
def old_regions(m):
    assert m>=1
    if m>=33 and m%5==3:
        for i in range(6):
            h=m-33-25*i
            if h>=0 and h%30==0:return ['J','D','D']+i*group25+(h//30)*group30
    q=max(0,(m-20)//30)
    return tails[m-30*q]+q*group30
def regions(m):
    if m==1:return ['1']
    q,r=divmod(m-2,164)
    primary=q*group164+old_regions(r+2)
    return min(primary,old_regions(m),key=lambda h:sum(types[w][0]for w in h))
def bound(m):
    return sum(types[k][0]for k in regions(m))
@cache
def dag(name):
    with open(ROOT/(name+'.dag'))as f:
        root,l=map(int,f.readline().split())
        A=[tuple(map(int,r.split()))for r in f]
        assert len(A)==l
        return root,A
def accepts(name,x):
    root,A=dag(name)
    i=0
    while i<len(x):
        b=x[i];root=A[root][b];i+=max(1,b)
    return root==1
class Allocator:
    def __init__(self,m):
        self.m=m
        self.names=regions(m)
        self.H=self.live=0
        self.loads=[];self.base=[];self.cells=[]
        self.ready=[{}for _ in range(4)]
        self.owners={}
        for j,name in enumerate(self.names):
            w=types[name][0]
            self.loads.append(0);self.base.append(self.H);self.cells.append([0]*w)
            self.H+=w;self.update(j,0)
    def update(self,j,d):
        self.live+=d;self.loads[j]+=d
        for k in range(1,4):
            if self.loads[j]<types[self.names[j]][k]:self.ready[k][j]=None
            else:self.ready[k].pop(j,None)
    def alloc(self,k):
        if k not in (1,2,3) or self.live+k>self.m:raise ValueError("outside budget")
        j=next(reversed(self.ready[k]))
        name=self.names[j];x=self.cells[j]
        for i in range(len(x)-k+1):
            if any(x[i:i+k]):continue
            if name not in special and not (int(name[i])>>(k-1)&1):continue
            x[i:i+k]=[k]+[-1]*(k-1)
            if name not in special or accepts(name,x):
                self.update(j,k)
                a=self.base[j]+i;self.owners[a]=(j,i,k)
                return a
            x[i:i+k]=[0]*k
        raise AssertionError("no safe start")
    def free(self,address):
        j,i,k=self.owners.pop(address)
        self.cells[j][i:i+k]=[0]*k
        self.update(j,-k)
if __name__=='__main__':
    import random
    rng=random.Random(17)
    for m in [*range(1,51),58,63,128,129,153,250,929]:
        a=Allocator(m);x={}
        for _ in range(2000):
            if x and (a.live==m or rng.random()<0.44):
                i=rng.choice(list(x));a.free(i);x.pop(i)
            else:
                b=rng.randint(1,min(3,m-a.live));i=a.alloc(b)
                assert 0<=i and i+b<=a.H and all(i>=j+c or i+b<=j for j,c in x.items())
                x[i]=b
            assert sum(x.values())==a.live<=m
    print("Allocator smoke tests passed")
