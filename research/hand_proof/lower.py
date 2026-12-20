"""Small printed lower-bound witness. No search, no third-party modules."""
from staged import scan
shapes=[(0,1,2),(0,1,-1),(0,-1,0),(0,1,1),(0,-2,-1),(0,0,1),(0,0,-1),(0,1,0),(0,-1,-1)]
pend=[0,2,5]
rows={
 'A1':(0,0,-4,0,-6,-2,-2,0,-4,2,-2,0),
 'B1':(4,-2,-4,2,-8,0,-4,0,-6,0,-4,-2),
 'C1':(2,-4,-2,0,-4,0,-4,-2,-4,4,-4,0),
 'D1':(1,-1,-5,-1,-7,-3,-3,-1,-5,1,-3,-1),
 'D2':(2,-4,-6,0,-10,-2,-6,-2,-8,-2,-6,-4),
 'E1':(0,-6,-4,-2,-6,-2,-6,-4,-6,2,-6,-2),
 'E2':(3,-3,-5,1,-7,-1,-5,-1,-7,1,-5,-3),
 'F1':(-2,-2,-6,-2,-8,-4,-4,-2,-6,0,-4,-2),
 'F2':(1,-3,-3,-1,-5,-1,-5,-3,-5,3,-5,-1)}
rules={
 'A':('B 1-','D 1+ 1-'),
 'B':('C 1-','A 1+'),
 'C':('A 1-','A 1+'),
 'D':('E 2- 1-','F 1+ 2+'),
 'E':('F 1- 2-','A 2+'),
 'F':('D 2- 1-','A 2+')}
def update(v,u,keep):
    out=[]
    for a in shapes:
        vals=[]
        for b in ([1]if keep else [0,2]):
            z,w=scan(a,b)
            j=shapes.index(z)
            col=j if b!=2 else 9+pend.index(j)
            vals.append(v[col]+4*w-b-2*u)
        out.append(min(vals))
    out.extend(float('inf') if keep else v[i]-2*u for i in pend)
    return out

def retain(word):
    # word is a string of zeros and ones. Return addresses of the surviving units.
    group='A'
    stack=[]
    for u in reversed(word):
        target,*options=rules[group][int(u)].split()
        stack.append(options)
        group=target
    idx=1 if group=='F' else 0
    result=[]
    for i,options in enumerate(reversed(stack)):
        prev,sign=options[idx]
        if sign=='+':result.append(i)
        idx=int(prev)-1
    return result

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    assert max(rows['A1'][:9])==0
    for group in rules:
        assert rows[group+('2'if group=='F'else'1')][0]>=0
        for u in (0,1):
            target,*options=rules[group][u].split()
            assert len(options)==sum(key[0]==target for key in rows)
            for k,(idx,sign) in enumerate(options,1):
                assert u or sign=='-'
                v=update(rows[group+idx],u,sign=='+')
                out=rows[target+str(k)]
                diff=[a-b for a,b in zip(v,out)]
                assert min(diff)>=0
                print(group,u,idx+sign,target+str(k),'slack',' '.join(str(x)for x in diff))
    print('All lower-bound inequalities hold.')
