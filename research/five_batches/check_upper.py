"""Exact language inclusion checks for the adaptive regions and weight checks for fixed ones."""
from allocator import *
def check_dag(name):
    w,*caps=special[name]
    root,A=dag(name)
    N=len(A)
    assert 0<root<N and A[0]==A[1]==(0,0,0,0)
    length=[-1,0];count=[0,1]
    for i,row in enumerate(A[2:],2):
        assert len(row)==4 and all(0<=j<i for j in row)
        lens={length[j]+max(1,b) for b,j in enumerate(row)if j}
        assert len(lens)==1
        length.append(lens.pop());count.append(sum(count[j]for j in row))
    assert length[root]==w and accepts(name,[0]*w)
    @cache
    def sub(i,j):
        if not i or i==j:return True
        if not j or i==1 or j==1:return False
        return all(sub(a,b) for a,b in zip(A[i],A[j]))
    for row in A[2:]:
        z=row[0]
        for kid in row[1:]:
            assert sub(kid,z)
            z=A[z][0]
    sub.cache_clear()
    # A layered language contains words with a fixed physical length.
    A=A.copy();tab={x:i for i,x in enumerate(A[2:],2)}
    def make(x):
        if not any(x):return 0
        if x not in tab:tab[x]=len(A);A.append(x)
        return tab[x]
    @cache
    def union(i,j):
        if not i:return j
        if not j or i==j:return i
        assert i!=1 and j!=1
        return make(tuple(union(a,b)for a,b in zip(A[i],A[j])))
    @cache
    def pre(i,k):
        if i<2:return 0
        r=[pre(j,k)for j in A[i]]
        z=A[i][k]
        for _ in range(1,k):z=make((z,0,0,0))
        r[0]=union(r[0],z)
        return make(tuple(r))
    @cache
    def minus(i,j):
        # Minimum live volume in L(i) minus L(j).
        if not i or i==j:return 10**6
        if i==1:return 0
        assert j!=1
        return min(k+minus(a,A[j][k])for k,a in enumerate(A[i])if a)
    vals=[minus(root,pre(root,k))for k in (1,2,3)]
    assert all(x>=y for x,y in zip(vals,caps))
    print(name,N,'nodes,',count[root],'layouts, first unavailable volumes',vals,flush=True)
    for f in (minus,pre,union):f.cache_clear()
def check_fixed():
    for s,p,t in zip(words,pairweights,tripleweights):
        starts=[[(i,k)for i,b in enumerate(s)if int(b)&(1<<(k-1))]for k in (1,2,3)]
        for group,weights in zip(starts,['1'*len(starts[0]),p,t]):
            assert len(group)==len(weights)
            for i,k in sum(starts,[]):
                assert i+k<=len(s)
                assert sum(int(x)for (j,h),x in zip(group,weights)if i<j+h and j<i+k)<=k
def total(l):
    return [sum(types[x][i]for x in l)for i in range(4)]
if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    check_fixed()
    for name in special:check_dag(name)
    assert total(group25)==[45,25,25,25] and total(group30)==[54,30,30,30]
    assert total(['J','D','D'])==[57,33,32,31]
    out=[]
    for m in range(1,159):
        h,a,b,c=total(old_regions(m))
        assert a>=m and b>=m-1 and c>=m-2
        delta=h-((9*m-12+4)//5)
        assert delta in (0,1) and (m==1 or 5*h<=9*m-6)
        if delta:out.append(m)
    print('One position extra only at',out)
    assert max(out)<=128
    assert total(group164)==[295,164,164,164]
    v=[]
    for m in range(2,166):
        h,a,b,c=total(old_regions(m))
        assert a>=m and b>=m-1 and c>=m-2
        v.append(295*m-164*h)
    assert min(v)==193
    print("Uniform additive saving",min(v),"in units of 1/164")
    for m in (33,164,197,929,1000,10000,100000):
        print("Budget",m,"width",bound(m))
