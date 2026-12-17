"""Additional checks. The two deletion quantifiers are tested by direct enumeration.
The weighted check uses a separate recurrence written as component operations."""
from itertools import product, combinations
from functools import lru_cache
import gzip
import json
from pathlib import Path
import lower

def direct(n, kept):
    end=0
    rem=0
    for i,b in kept:
        rem+=(i-end)%3
        end=i+b
    return rem+(n-end)%3

@lru_cache(None)
def worst(n, blocks):
    return max(direct(n, kept) for i in range(len(blocks)+1)
               for kept in combinations(blocks,i))
def packings(n,units,i=0):
    if i>=n:
        yield ()
        return
    yield from packings(n,units,i+1)
    if i+1<n and i not in units and i+1 not in units:
        for more in packings(n,units,i+2):
            yield ((i,2),)+more
def small():
    cases=0
    for n in range(11):
        for bits in product('01',repeat=n):
            units=lower.retain(''.join(bits))
            assert all(bits[i]=='1'for i in units)
            for pairs in packings(n,units):
                pattern=tuple(sorted(pairs+tuple((i,1)for i in units)))
                assert 4*worst(n,pattern)>=len(units)+2*len(pairs)+2*bits.count('1')
                cases+=1
    print(cases,'lower-bound placements tested by explicit deletion')

def weighted(s):
    filename=Path('weighted%d.json'%s)
    data=json.loads(gzip.decompress(filename.with_suffix('.json.gz').read_bytes()) if s==16 else filename.read_bytes())
    assert data['scale']==s
    letters=[None,0]+[1<<i for i in range(s.bit_length())]
    assert letters[-1]==s
    # Shapes omit the leading zero. Cache each type of clear-coordinate step.
    Q=[(s,2*s)]
    def options(x,y):
        yield (x,y,0),0
        yield (max(0,y),s,max(x,s*2)),2*s
        for c in letters[1:]:
            yield (max(x,s-c),max(y,2*s-c),3*s-c),c
    actions=[]
    for x,y in Q:
        r=[]
        for (a,b,c),cost in options(x,y):
            pair=b-a,c-a
            if pair not in Q:Q.append(pair)
            r.append((Q.index(pair),4*a-cost))
        actions.append(r)
    pending=sorted({Q[t[1][0]] for t in actions})
    dest=[Q.index(a)for a in pending]
    pair_index=[len(Q)+dest.index(t[1][0]) for t in actions]
    assert (len(Q),len(dest))=={2:(21,5),16:(414,33)}[s]
    states=data['families']
    assert len(states)==len(data['edges'])
    seed,source=data['seed']
    assert len(states[seed])==len(source) and all(i==0 for i in source)
    assert all(max(v[:len(Q)])<=0 for v in states[seed])
    checks=0
    for rows,edges in zip(states,data['edges']):
        assert len(edges)==len(letters)
        assert all(len(v)==len(Q)+len(dest)for v in rows)
        assert max(v[0] for v in rows)>=0
        for i, (c,(j,src)) in enumerate(zip(letters,edges)):
            assert 0<=j<len(states) and len(src)==len(states[j])
            for k,t in zip(src,states[j]):
                h,keep=divmod(k,1+(c is not None))
                assert 0<=h<len(rows)
                v=rows[h]
                fee=4*s-2*c if c is not None else 0
                if keep:
                    for a,act in enumerate(actions):
                        z,w=act[i+1]
                        assert v[z]+w>=t[a]+fee
                else:
                    for a,act in enumerate(actions):
                        z,w=act[0]
                        assert v[z]+w>=t[a]+fee
                        assert v[pair_index[a]]+act[1][1]>=t[a]+fee
                    for r,z in enumerate(dest):
                        assert v[z]>=t[len(Q)+r]+fee
                checks+=1
    print('scale',s,'independent target rows checked',checks)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    small()
    weighted(2)
    weighted(16)
