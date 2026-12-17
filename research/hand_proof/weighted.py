"""Optional weighted extension. A certificate is a list of lower bounds for suffix games.
Run python3 weighted.py to check the provided certificate. Run with --build to regenerate."""
from functools import cache
import gzip
import json, sys
from pathlib import Path

def game(scale):
    # Original units have scaled cost c in 0,1,2,4,...,scale. Marker -1 is empty.
    costs = [-1,0]+[1<<i for i in range(scale.bit_length())]
    assert costs[-1]==scale
    # An action has a physical length b and a volume c in scaled units.
    hole,pair=(0,0),(2,2*scale)
    @cache
    def update(a,b,c):
        v=tuple(max(a[(j+b)%3], scale*(j+b)-c) if b else a[(j+1)%3] for j in range(3))
        return tuple(y-v[0] for y in v),4*v[0]-c
    shapes=[(0,scale,2*scale)]
    index={shapes[0]:0}
    for a in shapes:
        for b,c in [hole,pair]+[(1,c) for c in costs if c>=0]:
            u,w=update(a,b,c)
            if u not in index:
                index[u]=len(shapes)
                shapes.append(u)
    pending=sorted({update(a,*pair)[0] for a in shapes})
    n=len(shapes)
    print('scale',scale,'clear',n,'pending',len(pending),flush=True)
    def row(a,move):
        b,c=move
        nxt,inc=update(a,b,c)
        return (n+pending.index(nxt) if b==2 else index[nxt]),inc
    tables={c:[row(a,(1,c)) for a in shapes]for c in costs if c>=0}
    regular=[(row(a,hole),row(a,pair))for a in shapes]
    past=[index[a]for a in pending]
    # At an impossible continuation any finite lower bound is valid.
    top=100*scale
    end=((0,)*n+(top,)*len(pending),)
    def move(v,c,keep):
        charge=0 if c<0 else 4*scale-2*c
        if keep:
            assert c>=0
            return tuple(v[i]+w-charge for i,w in tables[c])+(top-charge,)*len(pending)
        return (tuple(min(v[i]+u,v[j]+w)-charge for (i,u),(j,w) in regular)
                +tuple(v[i]-charge for i in past))
    return costs,end,move

def ge(a,b):
    return all(x>=y for x,y in zip(a,b))

def build(scale):
    costs,end,move=game(scale)
    @cache
    def step(v,c):
        return [move(v,c,keep) for keep in range(1+int(c>=0))]
    def extend(t,c):
        family=[]
        for v in t:
            for u in step(v,c):
                if any(ge(a,u) for a in family):continue
                family=[a for a in family if not ge(u,a)]
                family.append(u)
        return tuple(sorted(family))
    # These projections are only a fast rejection filter during search.
    probe=[0,2,3,4,5,6,7,8,10,12,13,15,20,23,45,59,70,100,-1,-2,-4] if scale==16 else [0]
    memo={}
    def maxima(t):
        if id(t) not in memo:
            memo[id(t)]=(t,tuple(max(x[i] for x in t)for i in probe))
        return memo[id(t)][1]
    def covers(t,q):
        for a,b in zip(maxima(t),maxima(q)):
            if a<b:return False
        return all(any(ge(x,y)for x in t)for y in q)
    # A finite antichain suffices. Only the final closure is used for verification.
    states=[end]
    active={0}
    for i,t in enumerate(states):
        if i%500==0:print(i,len(active),flush=True)
        if i not in active:continue
        for c in costs:
            r=extend(t,c)
            if max(v[0] for v in r)<0:raise ValueError('failed target')
            if any(covers(r,states[j])for j in active):continue
            active={j for j in active if not covers(states[j],r)}
            active.add(len(states))
            states.append(r)
    families=[states[j] for j in sorted(active)]
    def witness(t):
        for h,q in enumerate(families):
            if covers(t,q):
                return [h,[next(i for i,x in enumerate(t)if ge(x,y)) for y in q]]
        raise ValueError('closure failed')
    seed=witness(end)
    edges=[]
    for t in families:
        edges.append([witness([w for v in t for w in step(v,c)])for c in costs])
    return dict(scale=scale,seed=seed,families=families,edges=edges)

def verify(cert):
    D=cert['scale']
    costs,end,move=game(D)
    states,arcs=cert['families'],cert['edges']
    assert type(D)==int and D in (2,16)
    assert len(states)==len(arcs)>0
    for t in states:
        assert t and max(v[0] for v in t)>=0
        for v in t:
            assert len(v)==len(end[0]) and all(type(x)==int for x in v)
    def verify_target(w,values):
        h,ids=w
        assert 0<=h<len(states) and len(ids)==len(states[h])
        for i,row in zip(ids,states[h]):
            assert 0<=i<len(values)
            for a,b in zip(values[i],row):assert a>=b
    verify_target(cert['seed'],end)
    for family,targets in zip(states,arcs):
        assert len(targets)==len(costs)
        for c,target in zip(costs,targets):
            opts=[move(v,c,k)for v in family for k in range(1+int(c>=0))]
            verify_target(target,opts)
    print(len(states),'families,',sum(map(len,states)),'rows,',len(states)*len(costs),'transitions verified')

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    scale=2 if '--small' in sys.argv else 16
    file=Path(__file__).with_name(f'weighted{scale}.json')
    if scale==16:
        file=file.with_suffix('.json.gz')
    if '--build' in sys.argv:
        raw=json.dumps(build(scale),separators=(',',':')).encode()
        file.write_bytes(gzip.compress(raw,mtime=0) if scale==16 else raw)
    cert=json.loads(gzip.decompress(file.read_bytes()) if scale==16 else file.read_bytes())
    assert cert["scale"]==scale
    verify(cert)
