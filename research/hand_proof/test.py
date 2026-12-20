from staged import layout,plan
import random
# Last retained block with a given end position mod 3.
def test(m,S,mask):
    H=len(mask)
    assert H<=7*m//4+1
    P=plan(m,S)
    assert len(P)==(m-len(S))//2
    blocks=sorted([(i,1)for i in S]+[(i,2)for i in P])
    a=[0,-100,-100]
    end=0
    for i,b in blocks:
        assert i>=end
        end=i+b
        a[end%3]=max(a[end%3],max(t+(i-j)%3 for j,t in enumerate(a)))
    assert end<=H
    W=max(t+(H-j)%3 for j,t in enumerate(a))
    assert W<=H-m+2,(m,S,P,W,H-m+2)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    n=0
    for m in range(1,17):
        mask=layout(m)
        U=[i for i,b in enumerate(mask)if b=='1'][:m]
        assert len(U)==m
        for z in range(2**m):
            test(m,[i for j,i in enumerate(U)if z>>j&1],mask)
            n+=1
    print(n,'exhaustive unit subsets through 16',flush=True)
    gen=random.Random(1971)
    for m in list(range(17,240))+[400,1234,10001,36000]:
        mask=layout(m)
        U=[i for i,b in enumerate(mask)if b=='1']
        for p in range(11):
            test(m,[i for i in U if gen.randrange(10)<p],mask)
            n+=1
        for a in range(2,10):
            for b in range(a):
                test(m,U[b::a],mask)
                n+=1
    print(n,'total plans verified')
