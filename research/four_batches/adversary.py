"""Extract all three deletion sets. Boards use size 0 for a hole, sizes 1 and 2
for live blocks. A 2 consumes two addresses but occupies one list entry.
Returned boards retain all holes explicitly. Use with an allocator that can
report placements and free individual blocks at the returned addresses.
"""
from pathlib import Path
from functools import lru_cache
from machine import waste, optimize, machine
import gzip

@lru_cache(None)
def transducer():
    path=Path(__file__).with_name('certificate.txt.gz')
    with gzip.open(path,'rt') as f:
        t,p,h,b,R,D,N=map(int,f.readline().split())
        assert (t,p,h,b)==(33,119,-11,0)
        offsets=[int(f.readline().split()[0]) for _ in range(D)]
        data=[list(map(int,f.readline().split())) for _ in range(R)]
    start=[]
    edges=[]
    for a in data:
        k=a[1]
        start.append(max(range(k), key=lambda j:offsets[a[2+2*j]]+a[3+2*j]))
        assert offsets[a[2+2*start[-1]]]+a[3+2*start[-1]]>=0
        pos=2+2*k
        row=[]
        for u in (0,1):
            j=a[pos]
            length=data[j][1]
            row.append((j,a[pos+1:pos+1+length]))
            pos+=length+1
        assert pos==len(a)
        edges.append(row)
    return start,edges

def first(board):
    """U -> first survivors. The allocator can now put pairs anywhere."""
    start,edges=transducer()
    state=0
    path=[]
    for u in reversed(board):
        assert u in (0,1)
        state,ids=edges[state][u]
        path.append(ids)
    r=start[state]
    keep=[]
    for u,ids in zip(board,reversed(path)):
        r,b=divmod(ids[r],u+1)
        keep.append(b)
    return keep

def value(A,board):
    i=w=0
    for k in board:
        i,x=A[i][k]
        w+=x
    return w

def maximize_deletions(A,board):
    """Maximize score from a deterministic machine by deleting whole blocks."""
    choices=[]
    for row in A:
        j,w=row[0]
        k,u=A[j][0]
        choices.append([(j,w),(j,w),(k,w+u)])
    scores=[0]*len(A)
    trace=[]
    for b in reversed(board):
        assert 0<=b<=2
        back=bytearray()
        nxt=[]
        for i,row in enumerate(A):
            y,r=choices[i][b]
            x,s=row[b]
            q,t=r+scores[y],s+scores[x]
            nxt.append(max(q,t))
            back.append(t>q)
        scores=nxt
        trace.append(back)
    i=0
    out=[]
    for b,back in zip(board,reversed(trace)):
        if back[i]:
            out.append(b)
            i=A[i][b][0]
        else:
            out.extend([0]*max(b,1))
            i=choices[i][b][0]
    assert value(A,out)==scores[0]
    return out

@lru_cache(None)
def machines():
    w=waste()
    p=optimize(w,True)
    raw=[[(j,(z+b)//4) for b,(j,z) in enumerate(row)] for row in w]
    return p,raw

def second(board):
    """Y -> second survivors. Request another batch of pairs."""
    return maximize_deletions(machines()[0],board)

def third(board):
    """Z -> third survivors. Finish with triples."""
    return maximize_deletions(machines()[1],board)

def positions(board):
    addr=0
    for k in board:
        if k:yield addr,k
        addr+=max(1,k)

def freed(before,after):
    survivors=set(positions(after))
    return [p for p in positions(before) if p not in survivors]
