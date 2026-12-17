"""Small direct checks independent of weighted machine optimization."""
from itertools import product
from functools import lru_cache
from adversary import first,second,third,value,machine,freed
def subsets(x):
    if not x:yield ();return
    for z in subsets(x[1:]):
        yield (x[0],)+z
        if x[0]:yield (0,)*x[0]+z
def fills(x):
    if not x:yield ();return
    for z in fills(x[1:]):yield (x[0],)+z
    if x[:2]==(0,0):
        for z in fills(x[2:]):yield (2,)+z
def waste(x):
    s=r=0
    for b in x:
        if b:s+=r%3;r=0
        else:r+=1
    return s+r%3
@lru_cache(None)
def W(x):return max(waste(y) for y in subsets(x))
@lru_cache(None)
def P(x):return min(4*W(y)-sum(y) for y in fills(x))
@lru_cache(None)
def F(x):return max(P(y) for y in subsets(x))
@lru_cache(None)
def J(x):return min(2*F(y)-sum(y) for y in fills(x))
def test():
    assert __debug__
    A=machine()
    n=m=0
    for h in range(10):
        for u in product((0,1),repeat=h):
            s=tuple(first(u))
            assert s in set(subsets(u))
            assert 33*J(s)>=119*sum(u)-11*h
            n+=1
            for x in fills(u):
                assert F(x)==value(A,x)
                y,z=tuple(second(x)),tuple(third(x))
                keep=set(subsets(x))
                assert y in keep and z in keep
                assert P(y)==F(x) and waste(z)==W(x)
                m+=1
    print('direct checks passed for',n,'initial boards and',m,'mixed boards')
if __name__=='__main__':test()
