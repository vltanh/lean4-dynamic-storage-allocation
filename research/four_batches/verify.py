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
        assert 1<=t<=1000 and 1<=p<=10000 and -10000<h<=0 and bonus==0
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
    checks = 0
    coords = 0
    # Each edge contains a list of (source item, action) witnesses, one
    # for every target item. Check them in batches to bound peak memory.
    for start in range(0,R,500):
        work = [[],[]]
        for i in range(start,min(start+500,R)):
            row = fam[i]
            off = 2+2*len(items[i])
            for u in (0,1):
                j = row[off]
                assert 0<=j<R
                off += 1
                for target, shift in items[j]:
                    code = row[off]
                    off+=1
                    idx,action = divmod(code,u+1)
                    assert 0<=idx<len(items[i])
                    source,base = items[i][idx]
                    # source expression - charge >= target expression
                    work[action].append((source,target,shift-base+h+p*u))
            assert off==len(row)
        for action,L in enumerate(work):
            mat = keep if action else drop
            k = mat.shape[1]
            for pos in range(0,len(L),2048):
                x,y,v = np.asarray(L[pos:pos+2048],dtype=np.int64).T
                assert np.all(mat[x]-A[y,:k]>=v[:,None])
                checks+=len(x)
                coords+=len(x)*k
    print('families',R,'items',sum(map(len,items)),'row types',D)
    print('verified',checks,'row updates and',coords,'scalar inequalities')
    print(f'{t} G(U) >= {p} |U| + ({h}) H')
    print(f'{8*t-h} H >= {11*t+p} M - {19*t}')
    return t,p,h

if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.txt.gz'))
