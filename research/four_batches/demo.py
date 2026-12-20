"""Play three deletion rounds against a sample allocator on width 1,626."""
from adversary import first,second,third,freed,positions
import sys
from pathlib import Path
sys.path.append(str(Path(__file__).parent.parent/'hand_proof'))
from staged import layout,plan

def flatten(a):
    return [c for c in a if c!=-1]

def expand(board):
    return [x for k in board for x in [k]+[-1]*(k-1)]

def volume(board):
    return sum(board)

def fill(board,k,budget,starts=None):
    x=expand(board)
    l=volume(board)
    if starts is None:
        starts=range(len(x)-k+1)
    for i in starts:
        if l+k>budget:break
        assert 0<=i<=len(x)-k
        if all(x[j]==0 for j in range(i,i+k)):
            x[i:i+k]=[k]+[-1]*(k-1)
            l+=k
    return flatten(x)

def play(M=929):
    H=7*M//4+1
    mask=layout(M)
    assert len(mask)<=H
    x=list(map(int,mask.ljust(H,'0')))
    assert volume(x)==M
    print('width',H,'budget',M)
    for number,(select,k) in enumerate([(first,2),(second,2),(third,3)],1):
        s=select(x)
        pos=set(positions(s))
        assert pos<=set(positions(x)) and len(expand(s))==H
        starts=sorted(plan(M,{i for i,b in pos})) if number==1 else None
        y=fill(s,k,M,starts)
        print('round',number,'release',sum(b==1 for _,b in freed(x,s)),'units and',sum(b==2 for _,b in freed(x,s)),'pairs, live',sum(s),
              'then request size',k,'and reach',sum(y))
        if sum(y)+k<=M:
            print('failed request of size',k,'at live volume',sum(y))
            assert number!=1
            return
        x=y
    assert 275*H>=482*M-627

if __name__=='__main__':play()
