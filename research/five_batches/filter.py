from machine import graph, waste, optimize
def residues(mod):
    def step(a,b):
        if b:
            v=[max(a[(b+j)%mod],j)for j in range(mod)]
        else:v=a[1:]+a[:1]
        return tuple(x-v[0]for x in v),v[0]
    return graph(tuple(range(mod)),4,step,lambda s:0)
W=residues(3)
assert [tuple((j,4*w-k)for k,(j,w)in enumerate(row))for row in W]==waste()
with open('residue.dat','w')as f:
    for r in W+residues(2):print(*(z for e in r for z in e),file=f)
def machine(t):
    U=[[(j,t*w-k)for k,(j,w)in enumerate(row)]for row in W]
    F=optimize(optimize(U,True),False)
    # Keep only states reached from unit-only words.
    return graph(0,2,lambda i,k:F[i][k],lambda i:0)
for a in (W,machine(4),machine(3),machine(2),residues(2)):
    print(len(a))
    for r in a:print(*(z for e in r[:2]for z in e))
