"""Independent checker for the proof certificate. Python 3 + NumPy. No search."""
import sys, gzip
from pathlib import Path
import numpy as np

from machine import columns

def verify(path):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    arcs, pending = columns()
    n, m = len(arcs), len(pending)
    with (gzip.open if str(path).endswith('.gz') else open)(path, 'rt') as f:
        t,p,h,bonus,R,D,N = map(int, f.readline().split())
        assert (t,p,h,bonus)==(33,119,-11,0)
        assert N==n+m
        A = np.array([list(map(int, f.readline().split())) for _ in range(D)], dtype=np.int64)
        assert A.shape==(D,N) and abs(A.min())<=10**7 and abs(A.max())<=10**7
        fam = [list(map(int,f.readline().split())) for _ in range(R)]
        assert not f.read().strip()
    # An item [j,b] denotes the lower-bound vector A[j,:] + b.
    # All numbers are finite. Even a large bound in a pending column
    # is interpreted literally, so no special arithmetic is needed.
    items = []
    for row in fam:
        z,l = row[:2]
        assert z==0 and l>=1
        x = np.array(row[2:2+2*l],dtype=np.int64).reshape(l,2)
        assert 0<=x[:,0].min() and x[:,0].max()<D
        assert x[:,1].min()>=-10**7 and x[:,1].max()<=10**7
        assert (A[x[:,0],0]+x[:,1]).max()>=0
        items.append(x)
    # Empty suffix. Pending pairs cannot finish.
    seed = items[0]
    assert (A[seed[:,0],:n]+seed[:,1,None]).max()<=0
    a,wa,b,wb,c,wc = np.array(arcs,dtype=np.int64).T
    drop = np.empty_like(A)
    drop[:,:n] = np.minimum(A[:,a]+t*wa, A[:,c]+t*wc)
    drop[:,n:] = A[:,pending]
    keep = A[:,b]+t*wb
    z0=[];z1=[];z2=[];z3=[];checks = 0
    coords = 0
    # Each edge contains a list of (source item, action) witnesses, one
    # for every target item. Check them in batches to bound peak memory.
    for start in range(0,R,500):
        work = [[],[]];sets=[[],[]]
        for i in range(start,min(start+500,R)):
            row = fam[i]
            off = 2+2*len(items[i])
            for u in (0,1):
                j = row[off]
                assert 0<=j<R
                z2.append(j);off += 1
                for target, shift in items[j]:
                    code = row[off]
                    off+=1
                    idx,action = divmod(code,u+1)
                    assert 0<=idx<len(items[i])
                    source,base = items[i][idx]
                    # source expression - charge >= target expression
                    sets[action].append(2*i+u);work[action].append((source,target,shift-base+h+p*u))
            assert off==len(row)
        for action,L in enumerate(work):
            mat = keep if action else drop
            k = mat.shape[1]
            for pos in range(0,len(L),2048):
                x,y,v = np.asarray(L[pos:pos+2048],dtype=np.int64).T
                assert np.all(mat[x]-A[y,:k]>=v[:,None])
                checks+=len(x)
                coords+=len(x)*k
                z0.extend(sets[action][pos:pos+2048]);z1.extend(np.min(mat[x]-A[y,:k],axis=1)-v)
    print('families',R,'items',sum(map(len,items)),'row types',D)
    print('verified',checks,'row updates and',coords,'scalar inequalities')
    print(f'{t} G(U) >= {p} |U| + ({h}) H')
    print(f'{8*t-h} H >= {11*t+p} M - {19*t}')
    z=np.full(2*R,10**9);np.minimum.at(z,z0,z1)

    assert min(z)>=0
    co=np.loadtxt('colors',dtype=np.int64)
    pot=np.loadtxt('potential',dtype=np.int64)
    assert pot.shape==co.shape==(R,) and pot[0]==0 and pot.min()>=0 and pot.max()<=10051
    data=list(map(int,Path('graph').read_text().split()))
    assert 1<=data[0]<100000 and len(data)==2*data[0]+1
    assert all(-1<=x<data[0] for x in data[1:]) and co.min()>=-1 and co.max()<data[0]
    count=0
    for e,j in enumerate(z2):
        i,u=divmod(e,2)
        # Accepted runs are paths in the five-batch certificate.
        active=co[i]>=0 and co[j]>=0 and data[1+2*co[i]+u]==co[j]
        count+=int(active)
        charge=0 if active else 35-33*u+4092*int(co[i]>=0)
        assert charge<=10000*int(z[e])+int(pot[j])-int(pot[i])
    print(count,'accepted arcs. All switching charges verified.')
    # Use the very same transducer and graph in the other independent check.
    with open("input.dat","w")as f:
        print(n,m,file=f)
        for a in arcs: print(*a,file=f)
        print(*pending,file=f)
        print(*data,file=f)
if __name__=='__main__':verify('g.gz')
if __name__=='__main__':
    graph=[tuple(map(int,r.split()))for r in Path('graph').read_text().splitlines()[1:]]
    for i,seq in [(108,[2,5,4]),(228,[3,4,5,5,5])]:
        j=i
        for b in ''.join('000'+'1'*x for x in seq)[::-1]:
            j=graph[j][int(b)]
            assert j>=0
        assert i==j
    print("Both periodic test layouts are cycles.")
